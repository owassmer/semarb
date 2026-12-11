"""Install, and check, the toolchain of the Rust/Lean seam: Rust, Charon, Aeneas, Lean.

Every version is pinned here, once, with the digest of what is downloaded wherever the
publisher states one. Each part already installed at its pin is checked and left as it
is, so the program can be run again on any host. It ends with a smoke test that takes a
small crate through Charon and Aeneas into Lean, and prints the disk each part takes.

    toolchain.py install   install what is missing, then check
    toolchain.py check     check only
    toolchain.py help      print the options of Aeneas and Charon

The pins, and where each comes from:
- Aeneas: the pinned release's native platform build, which bundles Charon.
- Charon: the commit in that Aeneas commit's `charon-pin`.
- Rust: the channel in that Charon commit's `charon/rust-toolchain`. The release's own
  `rust-toolchain` is checked against it after extraction. Charon runs rustc through
  `rustup run <channel>`, so the desk's crates build on this same channel.
- Lean: that Aeneas commit's `backends/lean/lean-toolchain`.
Mathlib (v4.36.0, from the Aeneas backend's lakefile) is fetched by `lake exe cache get`
in the Lean project that uses it, and is not installed here.
"""
from __future__ import annotations

import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

HOME = Path.home()

RUST_CHANNEL = "nightly-2026-11-25"
RUST_COMPONENTS = ["rustc-dev", "llvm-tools", "rust-src", "miri", "clippy", "rustfmt"]
AENEAS_TAG = "nightly-2026.12.06-7d2dc39"
AENEAS_RELEASES = {
    ("Darwin", "arm64"): ("aeneas-macos-aarch64.tar.gz",
        "46422ac0c5bb2d4c70ab97ec31adb7a60412ce94aaf8446f55d19a68db448612",
        "aarch64-apple-darwin"),
    ("Linux", "x86_64"): ("aeneas-linux-x86_64.tar.gz",
        "c9f6cd72aa7c83dee711df34cea76002f34b03729bc60b7f74166725226c6225",
        "x86_64-unknown-linux-gnu"),
    ("Linux", "aarch64"): ("aeneas-linux-aarch64.tar.gz",
        "94f7589797ac381915c5b4478320ae91948d393463c877cae4c2641a07fcdfec",
        "aarch64-unknown-linux-gnu"),
}
HOST_PLATFORM = (platform.system(), platform.machine())
if HOST_PLATFORM not in AENEAS_RELEASES:
    raise SystemExit(f"The pinned Aeneas release has no supported asset for {HOST_PLATFORM}")
AENEAS_ASSET, AENEAS_SHA256, HOST_TRIPLE = AENEAS_RELEASES[HOST_PLATFORM]
CHARON_COMMIT = "e24d723784bbaf54f33165d3b50ef1fe056de168"
LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"

CARGO_HOME = HOME / ".cargo"
RUSTUP_HOME = HOME / ".rustup"
ELAN_HOME = HOME / ".elan"
AENEAS_HOME = HOME / ".local" / "share" / "aeneas" / AENEAS_TAG

RUSTUP = CARGO_HOME / "bin" / "rustup"
ELAN = ELAN_HOME / "bin" / "elan"
TOOL_PATH = f"{CARGO_HOME / 'bin'}:{ELAN_HOME / 'bin'}:/usr/bin:/bin:/usr/sbin:/sbin"
CURL = "/usr/bin/curl"


def say(*parts: object) -> None:
    print(*parts, flush=True)


def run(argv: list[str | Path], cwd: Path | None = None, capture: bool = False) -> str:
    """Run a program with the toolchain's PATH; stop on failure."""
    say("$", " ".join(str(a) for a in argv))
    env = dict(os.environ, PATH=TOOL_PATH)
    if capture:
        done = subprocess.run([str(a) for a in argv], cwd=cwd, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        say(done.stdout.rstrip())
        if done.returncode != 0:
            raise SystemExit(f"exit status {done.returncode}")
        return done.stdout
    subprocess.run([str(a) for a in argv], cwd=cwd, env=env, check=True)
    return ""


def download(url: str, dest: Path) -> str:
    """Download into `dest` and return the file's SHA-256."""
    subprocess.run([CURL, "-fsSL", "--retry", "3", "-o", str(dest), url], check=True)
    digest = hashlib.sha256()
    with dest.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def fetch_json(url: str) -> object:
    out = subprocess.run([CURL, "-fsSL", "--retry", "3", "-H", "Accept: application/vnd.github+json", url],
                         check=True, stdout=subprocess.PIPE)
    return json.loads(out.stdout)


def size(path: Path) -> int:
    total = 0
    for root, _, files in os.walk(path):
        for name in files:
            try:
                total += os.lstat(os.path.join(root, name)).st_size
            except FileNotFoundError:
                pass
    return total


def gb(n: int) -> str:
    return f"{n / 1e9:.2f} GB"


def free() -> int:
    return shutil.disk_usage(HOME).free


def install_rust() -> None:
    components = ",".join(RUST_COMPONENTS)
    if RUSTUP.exists():
        run([RUSTUP, "toolchain", "install", RUST_CHANNEL, "--profile", "minimal", "--component", components])
        run([RUSTUP, "default", RUST_CHANNEL])
        return
    where = Path(tempfile.mkdtemp(prefix="rustup-init-"))
    try:
        init = where / "rustup-init"
        base = f"https://static.rust-lang.org/rustup/dist/{HOST_TRIPLE}/rustup-init"
        got = download(base, init)
        stated_file = where / "rustup-init.sha256"
        download(base + ".sha256", stated_file)
        stated = stated_file.read_text().split()[0]
        if got != stated:
            raise SystemExit(f"rustup-init: sha256 {got}, the publisher states {stated}")
        say(f"rustup-init sha256 {got} matches the publisher's")
        init.chmod(0o755)
        run([init, "-y", "--no-modify-path", "--profile", "minimal",
             "--default-toolchain", RUST_CHANNEL, "--component", components])
    finally:
        shutil.rmtree(where, ignore_errors=True)


def install_aeneas() -> None:
    if (AENEAS_HOME / "aeneas").exists():
        say(f"Aeneas {AENEAS_TAG} is in {AENEAS_HOME}")
        return
    where = Path(tempfile.mkdtemp(prefix="aeneas-download-"))
    staging = AENEAS_HOME.with_name(AENEAS_HOME.name + ".partial")
    shutil.rmtree(staging, ignore_errors=True)
    try:
        archive = where / AENEAS_ASSET
        got = download(f"https://github.com/AeneasVerif/aeneas/releases/download/{AENEAS_TAG}/{AENEAS_ASSET}", archive)
        if got != AENEAS_SHA256:
            raise SystemExit(f"{AENEAS_ASSET}: sha256 {got}, the release states {AENEAS_SHA256}")
        say(f"{AENEAS_ASSET} sha256 {got} matches the release's")
        staging.mkdir(parents=True)
        with tarfile.open(archive, "r:gz") as tar:
            tar.extractall(staging, filter="data")
        staging.rename(AENEAS_HOME)
    finally:
        shutil.rmtree(where, ignore_errors=True)
        shutil.rmtree(staging, ignore_errors=True)


def install_lean() -> None:
    if ELAN.exists():
        run([ELAN, "toolchain", "install", LEAN_TOOLCHAIN])
        return
    release = fetch_json("https://api.github.com/repos/leanprover/elan/releases/latest")
    assert isinstance(release, dict)
    name = f"elan-{HOST_TRIPLE}.tar.gz"
    asset = next(a for a in release["assets"] if a["name"] == name)
    stated = str(asset.get("digest", "")).removeprefix("sha256:")
    where = Path(tempfile.mkdtemp(prefix="elan-download-"))
    try:
        archive = where / name
        got = download(asset["browser_download_url"], archive)
        if stated and got != stated:
            raise SystemExit(f"{name}: sha256 {got}, the release states {stated}")
        say(f"elan {release['tag_name']}: sha256 {got}" + (" matches the release's" if stated else " (the release states none)"))
        unpacked = where / "unpacked"
        unpacked.mkdir()
        with tarfile.open(archive, "r:gz") as tar:
            tar.extractall(unpacked, filter="data")
        init = unpacked / "elan-init"
        init.chmod(0o755)
        run([init, "-y", "--no-modify-path", "--default-toolchain", LEAN_TOOLCHAIN])
    finally:
        shutil.rmtree(where, ignore_errors=True)


SMOKE_LIB = """\
/// Which way a fill moves a position.
pub enum Side {
    Buy,
    Sell,
    Flat,
}

/// The position after a fill of `quantity` on `side`; none where the sum leaves i128.
pub fn apply(side: Side, position: i128, quantity: i128) -> Option<i128> {
    match side {
        Side::Buy => position.checked_add(quantity),
        Side::Sell => position.checked_sub(quantity),
        Side::Flat => Some(position),
    }
}
"""

# The options of the `aeneas` command declared in .pi/toolchain.json.
AENEAS_OPTIONS = ["-backend", "lean", "-split-files", "-abort-on-error", "-no-progress-bar"]


def check() -> None:
    say("\n== versions")
    run([CARGO_HOME / "bin" / "rustc", "--version"], capture=True)
    run([CARGO_HOME / "bin" / "cargo", "--version"], capture=True)
    run([RUSTUP, "component", "list", "--installed", "--toolchain", RUST_CHANNEL], capture=True)
    shipped = (AENEAS_HOME / "rust-toolchain").read_text()
    if f'"{RUST_CHANNEL}"' not in shipped:
        raise SystemExit(f"the release's rust-toolchain names another channel:\n{shipped}")
    say(f"the release's rust-toolchain names {RUST_CHANNEL}")
    run([AENEAS_HOME / "aeneas", "-version"], capture=True)
    run([ELAN, "show"], capture=True)
    run([ELAN_HOME / "bin" / "lean", "--version"], capture=True)
    run([ELAN_HOME / "bin" / "lake", "--version"], capture=True)

    say("\n== smoke test: a crate through Charon and Aeneas into Lean")
    crate = Path(tempfile.mkdtemp(prefix="semarb-smoke-"))
    try:
        (crate / "src").mkdir()
        (crate / "Cargo.toml").write_text('[package]\nname = "smoke"\nversion = "0.0.0"\nedition = "2021"\n')
        (crate / "rust-toolchain.toml").write_text(f'[toolchain]\nchannel = "{RUST_CHANNEL}"\n')
        (crate / "src" / "lib.rs").write_text(SMOKE_LIB)
        run([AENEAS_HOME / "charon", "cargo", "--preset=aeneas"], cwd=crate, capture=True)
        llbc = sorted(crate.rglob("*.llbc"))
        if not llbc:
            raise SystemExit("Charon wrote no .llbc")
        say("Charon wrote", ", ".join(str(p.relative_to(crate)) for p in llbc))
        out = crate / "lean"
        out.mkdir()
        run([AENEAS_HOME / "aeneas", *AENEAS_OPTIONS, "-dest", out, llbc[0]], cwd=crate, capture=True)
        for lean in sorted(out.rglob("*.lean")):
            say(f"\n-- {lean.relative_to(crate)}\n{lean.read_text()}")
    finally:
        shutil.rmtree(crate, ignore_errors=True)

    say("\n== disk")
    for name, path in [("rustup", RUSTUP_HOME), ("cargo", CARGO_HOME), ("aeneas", AENEAS_HOME), ("elan", ELAN_HOME)]:
        say(f"{name:8s} {gb(size(path)):>10s}  {path}")
    say(f"free     {gb(free()):>10s}")


def main() -> None:
    mode = sys.argv[1] if len(sys.argv) > 1 else "check"
    if mode not in ("install", "check", "help"):
        raise SystemExit(__doc__)
    if mode == "help":
        run([AENEAS_HOME / "aeneas", "-help"], capture=True)
        run([AENEAS_HOME / "charon", "cargo", "--help"], capture=True)
        return
    say(f"free before: {gb(free())}")
    if mode == "install":
        say("\n== Rust", RUST_CHANNEL)
        install_rust()
        say(f"free: {gb(free())}")
        say("\n== Charon and Aeneas", AENEAS_TAG, "(Charon", CHARON_COMMIT[:8] + ")")
        install_aeneas()
        say(f"free: {gb(free())}")
        say("\n== Lean", LEAN_TOOLCHAIN)
        install_lean()
        say(f"free: {gb(free())}")
    check()


if __name__ == "__main__":
    main()
