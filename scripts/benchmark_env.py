"""Reject unrecorded compiler/profile overrides before collecting benchmark evidence."""
import os
from pathlib import Path
import subprocess
import tomllib


def _compiler_override(name):
    return (name.startswith(("CARGO_PROFILE_RELEASE_", "CARGO_PROFILE_BENCH_"))
            or name in {"RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTUP_TOOLCHAIN", "RUSTC", "RUSTC_WRAPPER",
                        "RUSTC_WORKSPACE_WRAPPER", "CARGO_BUILD_RUSTFLAGS", "CARGO_BUILD_RUSTC",
                        "CARGO_BUILD_RUSTC_WRAPPER", "CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER",
                        "CARGO_BUILD_TARGET", "CARGO_BUILD_TARGET_DIR", "CARGO_TARGET_DIR"}
            or (name.startswith("CARGO_TARGET_") and name.endswith("_RUSTFLAGS")))


def check_benchmark_environment(root, manifest=None, debug_info=0, environ=None):
    """Check env, inherited Cargo config, selected manifest and actual rustc version.

    Cargo merges ancestor/CARGO_HOME configuration, so checking environment names
    alone cannot establish the recorded profile. Values are never printed: Cargo
    configuration and environment can also contain unrelated credentials.

    Configured compiler wrappers (such as sccache) are disabled for this process
    and its children: Cargo treats an empty wrapper variable as no wrapper.
    Returns the verified settings.
    """
    root = Path(root).resolve()
    manifest = Path(manifest) if manifest is not None else root / "Cargo.toml"
    environment = os.environ if environ is None else environ
    for name in sorted(environment):
        if _compiler_override(name) and (environment[name] or name.startswith("CARGO_PROFILE_")):
            raise SystemExit(f"Unset {name} for pinned benchmark settings")

    cargo_home = Path(environment.get("CARGO_HOME", Path.home() / ".cargo"))
    if not cargo_home.is_absolute():
        cargo_home = root / cargo_home
    directories = [directory / ".cargo" for directory in [root, *root.parents]] + [cargo_home]
    seen = set()
    for directory in directories:
        # Cargo prefers the extensionless file when both names exist.
        path = directory / "config"
        if not path.is_file():
            path = directory / "config.toml"
        if not path.is_file() or path.resolve() in seen:
            continue
        seen.add(path.resolve())
        config = tomllib.loads(path.read_text())
        build = config.get("build", {})
        if (config.get("profile") or config.get("include")
                or any(build.get(key) for key in ["rustflags", "rustc", "target", "target-dir"])
                or any(target.get("rustflags") for target in config.get("target", {}).values())
                or any(_compiler_override(name) for name in config.get("env", {}))):
            raise SystemExit(f"Unrecorded compiler/profile override in Cargo config: {path}")

    package = tomllib.loads(manifest.read_text())
    expected = {"opt-level": 3, "overflow-checks": True, "lto": False,
                "debug-assertions": False, "debug": debug_info}
    profiles = package.get("profile", {})
    # Start from Cargo's release defaults, so an omitted key is checked as well.
    effective = {"opt-level": 3, "overflow-checks": False, "lto": False,
                 "debug-assertions": False, "debug": 0}
    for name in ["release", "bench"]:  # bench inherits release
        effective.update(profiles.get(name, {}))
        for key, value in effective.items():
            if key not in expected or value != expected[key]:
                raise SystemExit(f"Unrecorded profile.{name}.{key} in {manifest}")

    toolchain = tomllib.loads((root / "rust-toolchain.toml").read_text())["toolchain"]["channel"]
    rustc = subprocess.check_output(["rustc", "--version"], cwd=root, text=True).strip()
    if rustc.split()[:2] != ["rustc", toolchain]:
        raise SystemExit("Benchmark rustc differs from rust-toolchain.toml")
    environment["RUSTC_WRAPPER"] = environment["RUSTC_WORKSPACE_WRAPPER"] = ""
    return {"profile": expected, "rustc": toolchain, "compiler_wrapper": None}
