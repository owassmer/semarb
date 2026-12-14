#!/bin/sh
# The corpus kept current: every tape in the bucket is copied as its ledgers are sealed; a tape
# still being written is followed (`corpus follow`: one fold per tape, each record decoded once,
# the spool sealed each time the tape is read to its end); a finished tape is spooled once
# (`corpus spool`); and whenever a spool has been sealed since the last build, the shard over every
# spool is rebuilt, checked, and published as `shards/current`. A shard that does not check is not
# published; its build and check output are kept beside it.
#
# usage: follow.sh BIN WORK BLOBS
#   BIN    the corpus binary, built from COMMIT
#   WORK   the corpus's directory: tapes/, staging/, spools/, shards/, run/, log/, and converted/,
#          where a tape of an older format, converted once into today's, is read as a finished tape
#   BLOBS  the content-addressed blob store
# Each setting is required, from the environment:
#   BUCKET        the bucket holding the tapes (gs://...)
#   WAIT_SECONDS  how long a cycle, and a follower at its tape's end, waits before reading on
#   LIVE_SECONDS  a tape whose newest ledger is younger than this is being written
#   WORKERS       threads for a spool and a build
#   BUCKETS       parts of a build
#   SPOOLS        how many finished tapes are spooled at once
#   COMMIT        the commit BIN was built from, in REPO
#   REPO          a git repository holding COMMIT and every commit a spool was decoded at
# A spool states the decoding it was made by: the git trees, at its commit, of every source a
# decode reads (DECODING_SOURCES). A spool whose decoding is not BIN's is let go, once nothing
# writes it, and its tape spooled again: a new decoder makes a new spool, and an unchanged one does
# not.
# Spools and the build run in the background, each with its pid in run/; one build at a time.
set -u
BIN=$1
WORK=$2
BLOBS=$3
: "${BUCKET:?}" "${WAIT_SECONDS:?}" "${LIVE_SECONDS:?}" "${WORKERS:?}" "${BUCKETS:?}" "${SPOOLS:?}" "${COMMIT:?}" "${REPO:?}"
DECODING_SOURCES="rust/codec rust/intake rust/view rust/exact rust/tape rust/wire rust/reading/training/corpus/src/harvest.rs rust/reading/training/corpus/src/spool.rs rows/sources rows/recorders.json rows/evidence"
# The decoding a commit's binary makes: the digest of the trees of every decoding source at it.
decoding() {
  for p in $DECODING_SOURCES; do
    git --git-dir="$REPO" rev-parse "$1:$p" 2>/dev/null || echo "absent $p"
  done | sha256sum | cut -d' ' -f1
}
ulimit -n 65536
mkdir -p "$WORK/tapes" "$WORK/staging" "$WORK/spools" "$WORK/shards" "$WORK/run" "$WORK/log"
LOG="$WORK/log/follow.log"
DECODING=$(decoding "$COMMIT")
say() { echo "$(date -u +%FT%TZ) $*" >> "$LOG"; }
running() { [ -f "$1" ] && kill -0 "$(cat "$1")" 2>/dev/null; }

# Whether a tape's spool states another decoding than BIN's.
stale_spool() {
  id=$1
  [ -f "$WORK/spools/$id/manifest.json" ] || return 1
  [ "$(cat "$WORK/spools/$id/decoding" 2>/dev/null)" != "$DECODING" ]
}

# A spool another decoding made is let go: the published shard holds what it read, whole.
set_aside() {
  id=$1
  running "$WORK/run/$id.follow.pid" && kill "$(cat "$WORK/run/$id.follow.pid")"
  say "spool $id was made by another decoding: spooled again"
  rm -rf "$WORK/spools/$id"
}

# Every tape prefix in the bucket, one per line: the tape's id, then its URL.
tapes() {
  gcloud storage ls "$BUCKET/ashburn/tapes/" 2>/dev/null | while read -r url; do
    echo "$(basename "$url") ${url%/}"
  done
  gcloud storage ls "$BUCKET/" 2>/dev/null | while read -r url; do
    name=$(basename "$url")
    case "$name" in tape_*) echo "$name ${url%/}" ;; esac
  done
}

# Copy a tape's sealed ledgers to staging (seeded once from what the tape's directory holds), and
# link the contiguous run of them from the first into the tape's directory, so a reader never
# meets a gap or a ledger still being copied. A finished tape whose directory already holds every
# ledger the bucket lists is not compared again.
copy_ledgers() {
  id=$1; url=$2; finished=$3
  mkdir -p "$WORK/tapes/$id"
  if [ "$finished" = finished ]; then
    listed=$(gcloud storage ls "$url/ledger_*.zst" 2>/dev/null | grep -c '/ledger_')
    held=$(ls "$WORK/tapes/$id" | grep -c '^ledger_[0-9]*[.]zst$')
    [ "$listed" -gt 0 ] && [ "$held" -eq "$listed" ] && return
  fi
  if [ ! -d "$WORK/staging/$id" ]; then
    mkdir -p "$WORK/staging/$id"
    for f in "$WORK/tapes/$id"/ledger_*.zst; do [ -f "$f" ] && ln "$f" "$WORK/staging/$id/"; done
  fi
  nice -n 19 ionice -c 3 gcloud storage rsync -x '^(?!ledger_[0-9]+\.zst$).*' "$url" "$WORK/staging/$id" >> "$WORK/log/$id.copy" 2>&1
  i=0
  while :; do
    f=$(printf 'ledger_%08d.zst' "$i")
    [ -f "$WORK/staging/$id/$f" ] || break
    [ -f "$WORK/tapes/$id/$f" ] || ln "$WORK/staging/$id/$f" "$WORK/tapes/$id/$f"
    i=$((i + 1))
  done
}

# Copy a tape written before the permanent ledger: its retained rolling segments, once.
copy_segments() {
  id=$1; url=$2
  [ -f "$WORK/tapes/$id/.segments" ] && return
  mkdir -p "$WORK/tapes/$id"
  nice -n 19 ionice -c 3 gcloud storage cp -n "$url/seg_*.zst" "$WORK/tapes/$id/" >> "$WORK/log/$id.copy" 2>&1 \
    && touch "$WORK/tapes/$id/.segments"
}

# Whether a tape's newest ledger in the bucket was written within LIVE_SECONDS.
live() {
  url=$1
  newest=$(gcloud storage ls -l "$url/ledger_*.zst" 2>/dev/null | grep -v '^TOTAL' | sort -k3 | tail -1 | awk '{print $2}')
  [ -n "$newest" ] || return 1
  age=$(( $(date -u +%s) - $(date -u -d "$newest" +%s) ))
  [ "$age" -lt "$LIVE_SECONDS" ]
}

follower() {
  id=$1
  pid="$WORK/run/$id.follow.pid"
  running "$pid" && return
  say "follow $id"
  mkdir -p "$WORK/spools/$id"
  echo "$DECODING" > "$WORK/spools/$id/decoding"
  (setsid nohup nice -n 19 ionice -c 3 "$BIN" follow "$WORK/tapes/$id" "$BLOBS" "$id" "$WORK/spools/$id" "$WAIT_SECONDS" \
      > "$WORK/log/$id.follow.out" 2> "$WORK/log/$id.follow.err" < /dev/null & echo $! > "$pid")
}

# A finished tape (its directory DIR): stop its follower once it has sealed the tape's last ledger;
# or spool it once, while fewer than SPOOLS spools run.
finish() {
  id=$1
  dir=$2
  pid="$WORK/run/$id.follow.pid"
  if running "$pid"; then
    newest=$(ls -t "$dir" | head -1)
    if [ "$WORK/spools/$id/manifest.json" -nt "$dir/$newest" ]; then
      say "stop follower $id: its tape is finished and sealed"
      kill "$(cat "$pid")"
    fi
    return
  fi
  [ -f "$WORK/spools/$id/manifest.json" ] && return
  spooling=0
  for p in "$WORK"/run/*.spool.pid; do running "$p" && spooling=$((spooling + 1)); done
  [ "$spooling" -lt "$SPOOLS" ] || return
  rm -rf "$WORK/spools/$id"
  say "spool $id"
  (setsid nohup sh -c "nice -n 19 ionice -c 3 '$BIN' spool '$dir' '$BLOBS' '$id' '$WORK/spools/$id' '$WORKERS' \
      > '$WORK/log/$id.spool.out' 2> '$WORK/log/$id.spool.err' \
      && echo '$DECODING' > '$WORK/spools/$id/decoding' \
      || mv '$WORK/spools/$id' '$WORK/spools/.failed-$id'" \
      < /dev/null > /dev/null 2>&1 & echo $! > "$WORK/run/$id.spool.pid")
}

# Rebuild when a spool has been sealed since the published shard, while no other build runs, and
# once every tape the published shard reads has a sealed spool again, so what is published never
# covers less; publish only what checks.
rebuild() {
  running "$WORK/run/build.pid" && return
  current="$WORK/shards/current"
  if [ -f "$current/manifest.json" ]; then
    for t in $(python3 -c "import json,sys; print(' '.join(t['tape'] for t in json.load(open(sys.argv[1]))['tapes']))" "$current/manifest.json"); do
      [ -f "$WORK/spools/$t/manifest.json" ] || return
    done
  fi
  stale=0
  for m in "$WORK"/spools/*/manifest.json; do
    [ -f "$m" ] || continue
    if [ ! -e "$current/manifest.json" ] || [ "$m" -nt "$current/manifest.json" ]; then stale=1; fi
  done
  [ "$stale" = 1 ] || return
  next="$WORK/shards/$(date -u +%Y%m%dT%H%M%SZ)"
  spools=$(for m in "$WORK"/spools/*/manifest.json; do [ -f "$m" ] && dirname "$m"; done | tr '\n' ' ')
  say "build $next"
  (setsid nohup sh -c "ulimit -n 65536; nice -n 19 ionice -c 3 '$BIN' build '$BLOBS' '$next' '$WORKERS' '$BUCKETS' $spools \
      > '$next.build.out' 2> '$next.build.err' \
      && nice -n 19 ionice -c 3 '$BIN' check '$next' > '$next.check.out' 2> '$next.check.err' \
      && previous=\$(readlink '$current' || true) \
      && ln -sfn '$next' '$current' \
      && echo \"\$(date -u +%FT%TZ) published $next\" >> '$LOG' \
      && if [ -n \"\$previous\" ] && [ \"\$previous\" != '$next' ]; then rm -rf \"\$previous\"; fi \
      || { echo \"\$(date -u +%FT%TZ) not published $next\" >> '$LOG'; rm -rf '$next'; }" \
      < /dev/null > /dev/null 2>&1 & echo $! > "$WORK/run/build.pid")
}

while :; do
  tapes | while read -r id url; do
    running "$WORK/run/$id.spool.pid" && continue
    stale_spool "$id" && set_aside "$id"
    if gcloud storage ls "$url/ledger_00000000.zst" > /dev/null 2>&1; then
      if [ -f "$WORK/spools/$id/manifest.json" ] && ! running "$WORK/run/$id.follow.pid" && ! live "$url"; then
        continue
      fi
      if live "$url"; then
        copy_ledgers "$id" "$url" live
        follower "$id"
      else
        copy_ledgers "$id" "$url" finished
        finish "$id" "$WORK/tapes/$id"
      fi
    elif gcloud storage ls "$url/seg_*.zst" > /dev/null 2>&1; then
      copy_segments "$id" "$url"
      finish "$id" "$WORK/tapes/$id"
    elif [ ! -d "$WORK/converted/$id" ] && [ ! -f "$WORK/tapes/$id.unread" ]; then
      say "tape $id holds neither ledgers nor segments, and no conversion of it is here, so it is not read"
      touch "$WORK/tapes/$id.unread"
    fi
  done
  for dir in "$WORK"/converted/*; do
    [ -d "$dir" ] || continue
    id=$(basename "$dir")
    running "$WORK/run/$id.spool.pid" && continue
    stale_spool "$id" && set_aside "$id"
    finish "$id" "$dir"
  done
  nice -n 19 ionice -c 3 gcloud storage rsync -r "$BUCKET/ashburn/blobs" "$BLOBS" >> "$WORK/log/blobs.copy" 2>&1
  rebuild
  sleep "$WAIT_SECONDS"
done
