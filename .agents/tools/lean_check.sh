#!/usr/bin/env bash
# Fast, low-RAM Lean 4.36 checker & :olean builder for 8 GB hosts.
# - Caches LEAN_PATH once per lake-manifest.json hash (eliminates 30s 7,347-node lake graph walks).
# - Runs `lean` directly with bounded threads/memory (-j 2 -M 2560) and skips unused C/IR/ilean emission.
# - Usage:
#     lean_check.sh check lean/SemArb/Realization/Numbers.lean
#     lean_check.sh olean SemArb.Realization.Numbers [SemArb.World.Query ...]
#     lean_check.sh audit
set -euo pipefail

ROOT="/Users/owenwassmer/dev/semarb"
LEAN_DIR="$ROOT/lean"
CACHE_FILE="$LEAN_DIR/.lake/.cached_lean_path"
MANIFEST_HASH_FILE="$LEAN_DIR/.lake/.cached_lean_path.sha"
LEAN_BIN="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"

refresh_lean_path() {
  local cur_hash
  cur_hash="$(shasum -a 256 "$LEAN_DIR/lakefile.lean" "$LEAN_DIR/lake-manifest.json" | shasum -a 256 | awk '{print $1}')"
  if [[ -f "$CACHE_FILE" && -f "$MANIFEST_HASH_FILE" && "$(cat "$MANIFEST_HASH_FILE")" == "$cur_hash" ]]; then
    return 0
  fi
  (cd "$LEAN_DIR" && env -u CI PATH="$HOME/.elan/bin:$PATH" lake env printenv LEAN_PATH > "$CACHE_FILE")
  printf '%s\n' "$cur_hash" > "$MANIFEST_HASH_FILE"
}

refresh_lean_path
export LEAN_PATH="$(cat "$CACHE_FILE")"

cmd="${1:-}"
shift || true

case "$cmd" in
  check)
    for f in "$@"; do
      echo "==> lean check $f"
      time "$LEAN_BIN" -j 2 -M 2560 "$f"
    done
    ;;
  olean)
    for mod in "$@"; do
      rel="${mod//./\/}"
      src="$LEAN_DIR/$rel.lean"
      out="$LEAN_DIR/.lake/build/lib/lean/$rel.olean"
      mkdir -p "$(dirname "$out")"
      echo "==> lean olean $mod"
      time "$LEAN_BIN" -j 2 -M 2560 -o "$out" "$src"
    done
    ;;
  audit)
    echo "==> lean audit Audit.lean"
    time "$LEAN_BIN" -j 2 -M 2560 "$LEAN_DIR/Audit.lean"
    ;;
  *)
    echo "usage: $0 {check <file.lean>... | olean <Module.Name>... | audit}" >&2
    exit 2
    ;;
esac
