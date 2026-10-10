#!/usr/bin/env python3
"""M0 gates. A failed/missing gate always returns a nonzero status."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from datetime import datetime, timezone
from fixtures import render

ROOT = Path(__file__).resolve().parent.parent
PINS = dict(line.split("=", 1) for line in (ROOT / "tools/toolchain.env").read_text().splitlines() if line and not line.startswith("#"))
TOOL = ROOT / ".toolchains/aeneas"
GENERATED = ROOT / "formal/VerifiedDiff/Generated"


def run(args, **kwargs):
    print("+", " ".join(map(str, args)), flush=True)
    return subprocess.run(list(map(str, args)), cwd=ROOT, check=True, **kwargs)


def capture(args):
    return subprocess.check_output(list(map(str, args)), cwd=ROOT, text=True).strip()


def toolchain():
    if (ROOT / "lean-toolchain").read_text().strip() != PINS["LEAN_TOOLCHAIN"]:
        raise RuntimeError("Lean toolchain file does not match the pin")
    runtime_file = (ROOT / "rust-toolchain.toml").read_text()
    if f'channel = "{PINS["RUNTIME_RUST"]}"' not in runtime_file:
        raise RuntimeError("runtime toolchain file does not match the pin")
    for repo, pin in [(TOOL, "AENEAS_REV"), (TOOL / "charon", "CHARON_REV")]:
        if capture(["git", "-C", repo, "rev-parse", "HEAD"]) != PINS[pin]:
            raise RuntimeError(f"wrong {pin}")
        run(["git", "-C", repo, "diff", "--exit-code", "HEAD", "--"], stdout=subprocess.DEVNULL)
    if PINS["AENEAS_REV"][:8] not in capture([TOOL / "bin/aeneas", "-version"]):
        raise RuntimeError("Aeneas binary version mismatch")
    if PINS["CHARON_REV"] not in capture([TOOL / "charon/bin/charon", "version"]):
        raise RuntimeError("Charon binary version mismatch")
    if PINS["EXTRACTION_RUST"] not in capture([TOOL / "charon/bin/charon", "toolchain-version"]):
        raise RuntimeError("Charon compiler version mismatch")


def compiler_env(version):
    env = {k: v for k, v in os.environ.items() if not (k.startswith("CARGO_") or
           k in {"RUSTC", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "RUSTFLAGS", "RUSTUP_TOOLCHAIN"})}
    env.update(RUSTUP_TOOLCHAIN=version, RUSTFLAGS="-C overflow-checks=yes")
    return env


def extract(dest):
    toolchain()
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    llbc = work / "vdiff_check.llbc"
    llbc.unlink(missing_ok=True)
    env = compiler_env(PINS["EXTRACTION_RUST"])
    env["CARGO_TARGET_DIR"] = str(work / "charon-target")
    run([TOOL / "charon/bin/charon", "cargo", "--preset=aeneas", "--error-on-warnings",
         "--include", "vdiff_contracts", "--dest-file", llbc, "--", "--package", "vdiff-check",
         "--lib", "--target", PINS["TARGET"], "--no-default-features", "--locked"], env=env)
    if not llbc.is_file():
        raise RuntimeError("Charon did not emit fresh LLBC")
    dest.mkdir(parents=True, exist_ok=True)
    run([TOOL / "bin/aeneas", "-backend", "lean", "-loops-to-rec", "-abort-on-error",
         "-warnings-as-errors", "-no-progress-bar", "-namespace", "VerifiedDiffRust", "-dest", dest, llbc])
    for path in dest.rglob("*.lean"):
        if re.search(r"\b(axiom|sorry|admit)\b", path.read_text()):
            raise RuntimeError(f"unapproved generated axiom/placeholder in {path}")


def files(path):
    return {str(p.relative_to(path)): p.read_bytes() for p in path.rglob("*") if p.is_file()}


def fresh():
    (ROOT / ".work").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="fresh-", dir=ROOT / ".work") as tmp:
        dest = Path(tmp)
        extract(dest)
        if files(dest) != files(GENERATED):
            raise RuntimeError("generated Lean differs from fresh extraction (content or file membership)")


def coverage():
    entries = json.loads((ROOT / "evidence/proof-map.json").read_text())
    required = {
        "range": "VerifiedDiff.Refinement.fits_spec", "copy": "VerifiedDiff.Refinement.copy_spec",
        "operation": "VerifiedDiff.Refinement.operation_spec", "apply": "VerifiedDiff.Refinement.apply_refines",
        "success": "VerifiedDiff.apply_success", "frame": "VerifiedDiff.apply_sound",
        "termination": "VerifiedDiff.apply_terminates"}
    if required.keys() - {e["obligation"] for e in entries}:
        raise RuntimeError("proof map lacks required M0 obligations")
    if len(entries) != len(required) or any(required.get(e["obligation"]) != e["theorem"] for e in entries):
        raise RuntimeError("proof map does not name the reviewed M0 theorem API")
    audit = ROOT / "formal/VerifiedDiffAudit.lean"
    if not audit.is_file():
        raise RuntimeError("missing theorem/module/axiom audit")
    # Lean resolves each required declaration; spelling a nonexistent theorem fails.
    with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", dir=ROOT / ".work") as f:
        f.write("import VerifiedDiff\nimport VerifiedDiff.Audit\n")
        for e in entries:
            f.write("#audit_theorem " + e["theorem"] + "\n")
        f.flush()
        run(["lake", "env", "lean", f.name])


def verify():
    # M0 has no conditional compilation or features. Refuse new code selection
    # mechanisms until their runtime/extraction correspondence is reviewed.
    for crate in ["vdiff-contracts", "vdiff-check"]:
        directory = ROOT / "crates" / crate
        if (directory / "build.rs").exists() or "[features]" in (directory / "Cargo.toml").read_text():
            raise RuntimeError("new build configuration needs correspondence review")
        for path in (directory / "src").rglob("*.rs"):
            if re.search(r"\b(cfg|cfg_attr)\s*[!(]", path.read_text()):
                raise RuntimeError("conditional covered code needs correspondence review")
    fresh()
    if (ROOT / "formal/VerifiedDiff/Fixtures.lean").read_text() != render(ROOT):
        raise RuntimeError("Lean fixture module is stale")
    # Do not allow a previously built project proof to stand in for rebuilding.
    for path in [ROOT / ".lake/build/lib/lean/VerifiedDiff", ROOT / ".lake/build/ir/VerifiedDiff"]:
        shutil.rmtree(path, ignore_errors=True)
    run(["lake", "build"])
    run(["lake", "env", "lean", "formal/VerifiedDiffAudit.lean"])
    coverage()


def tests():
    run(["cargo", "fmt", "--all", "--", "--check"], env=compiler_env(PINS["RUNTIME_RUST"]))
    run(["cargo", "test", "--workspace", "--locked", "--target", PINS["TARGET"], "--no-default-features"],
        env=compiler_env(PINS["RUNTIME_RUST"]))


def input_hashes():
    paths = [ROOT / name for name in ["Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "lean-toolchain",
             "lakefile.toml", "lake-manifest.json", "evidence/proof-map.json"]]
    for name in ["crates", "formal", "xtask", "tools", "conformance", ".cargo"]:
        paths.extend(p for p in (ROOT / name).rglob("*") if p.is_file() and "__pycache__" not in p.parts)
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(paths)}


def evidence():
    before = input_hashes()
    tests()
    verify()
    from mutations import run_mutations
    records = run_mutations(ROOT)
    if before != input_hashes():
        raise RuntimeError("proof inputs changed while producing evidence")
    cfg = {}
    for name, version in [("runtime", PINS["RUNTIME_RUST"]), ("extraction", PINS["EXTRACTION_RUST"])]:
        cfg[name] = {
            "compiler": capture(["rustc", "+" + version, "--version", "--verbose"]),
            "cfg": capture(["rustc", "+" + version, "--print", "cfg", "--target", PINS["TARGET"],
                            "-C", "overflow-checks=yes"]).splitlines()}
    report = {
        "schema": 1, "generated_utc": datetime.now(timezone.utc).isoformat(),
        "scope": "M0 in-memory byte patch application only",
        "technical_gates": "passed", "independent_review": "pending", "milestone_closed": False,
        "inputs_sha256": before, "pins": PINS, "effective_configuration": cfg,
        "features": [], "profile": "dev/test; explicit overflow checks enabled",
        "code_selection": "No cfg/cfg_attr/cfg! or build.rs or feature declarations in covered crates; both use the same path dependency and target.",
        "lean": capture(["lake", "env", "lean", "--version"]),
        "aeneas_binary_sha256": hashlib.sha256((TOOL / "bin/aeneas").read_bytes()).hexdigest(),
        "charon_binary_sha256": hashlib.sha256((TOOL / "charon/bin/charon").read_bytes()).hexdigest(),
        "llbc_sha256": hashlib.sha256((ROOT / ".work/vdiff_check.llbc").read_bytes()).hexdigest(),
        "standard_models_sha256": {str(p.relative_to(TOOL)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted((TOOL / "backends/lean/Aeneas/Std").rglob("*.lean"))},
        "proof_map": json.loads((ROOT / "evidence/proof-map.json").read_text()),
        "fixtures": {"shared_cases": 20, "rust_tests": 2, "lean_proofs": "outcomes plus valid-case admission/capacity"},
        "mutations": records,
        "assumptions": ["Lean kernel and the allowed axioms propext, Classical.choice, Quot.sound",
            "Pinned Charon, its extraction rustc, and Aeneas faithfully translate the covered safe Rust",
            "Pinned Aeneas scalar, result, and slice models correspond to Rust standard-library behavior",
            "Runtime rustc/code generation and the target execute Rust as specified"],
        "excluded": ["diff generation/optimality", "VDP1 parsing/serialization and wire integer conversion",
            "digests", "filesystem publication", "budgeted/resumable kernel", "other target/build configurations"]}
    (ROOT / "evidence/m0.json").write_text(json.dumps(report, indent=2) + "\n")
    (ROOT / "evidence/mutations.json").write_text(json.dumps(records, indent=2) + "\n")
    print("M0 technical evidence written; independent review remains pending.")


def main():
    command = sys.argv[1] if len(sys.argv) == 2 else "help"
    if command == "extract":
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp)
            extract(dest)
            shutil.rmtree(GENERATED, ignore_errors=True)
            shutil.copytree(dest, GENERATED)
    elif command == "verify":
        verify()
    elif command == "test":
        tests()
    elif command == "mutations":
        verify()
        from mutations import run_mutations
        records = run_mutations(ROOT)
        (ROOT / "evidence/mutations.json").write_text(json.dumps(records, indent=2) + "\n")
    elif command == "evidence":
        evidence()
    else:
        raise RuntimeError("usage: cargo xtask extract|verify|test|mutations|evidence")


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, subprocess.CalledProcessError, OSError, ValueError) as e:
        print(f"gate failed: {e}", file=sys.stderr)
        sys.exit(1)
