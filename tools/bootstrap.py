#!/usr/bin/env python3
"""Install a locally built pinned toolchain; no source paths are baked into the repo."""
import argparse
from pathlib import Path
import platform
import shutil
import subprocess
import verify


def copy_directory(source, dest):
    dest.parent.mkdir(parents=True, exist_ok=True)
    if platform.system() == "Darwin":
        subprocess.run(["cp", "-cR", str(source), str(dest)], check=True)
    else:
        shutil.copytree(source, dest, symlinks=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("toolchain", nargs="?", type=Path, help="built Aeneas checkout, including charon/bin/charon")
    parser.add_argument("--lean-cache", type=Path, help="optional .lake/packages cache matching lake-manifest.json")
    parser.add_argument("--check", action="store_true", help="only validate installed prerequisites")
    args = parser.parse_args()
    if args.toolchain and not args.check:
        if verify.TOOL.exists():
            parser.error(".toolchains/aeneas already exists; use --check to validate it")
        copy_directory(args.toolchain.resolve(), verify.TOOL)
    verify.toolchain()
    for key in ["RUNTIME_RUST", "EXTRACTION_RUST"]:
        verify.run(["rustc", "+" + verify.PINS[key], "--version"])
    verify.run(["lake", "--version"])
    if not args.check:
        if args.lean_cache:
            packages = verify.ROOT / ".lake/packages"
            if packages.exists():
                parser.error(".lake/packages already exists; refusing to overwrite the dependency cache")
            copy_directory(args.lean_cache.resolve(), packages)
        else:
            verify.run(["lake", "exe", "cache", "get"])
    print("Pinned prerequisites ready. Run cargo xtask evidence.")


if __name__ == "__main__":
    main()
