"""Exercise proof/gate failures in disposable copies, never the working sources."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


def snapshot(root, dest):
    for name in ["Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "lean-toolchain",
                 "lakefile.toml", "lake-manifest.json", ".cargo", "crates", "xtask",
                 "formal", "tools", "conformance", "evidence"]:
        source = root / name
        if source.is_dir():
            shutil.copytree(source, dest / name, ignore=shutil.ignore_patterns("__pycache__"))
        else:
            shutil.copy2(source, dest / name)
    (dest / ".toolchains").symlink_to(root / ".toolchains", target_is_directory=True)
    (dest / ".lake").mkdir()
    (dest / ".lake/packages").symlink_to(root / ".lake/packages", target_is_directory=True)


def run_mutations(root):
    records = []
    logs = root / "evidence/mutations"
    logs.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="vdiff-mutations-") as tmp:
        dest = Path(tmp)
        snapshot(root, dest)

        def command(name, args, expected, marker=None):
            completed = subprocess.run(args, cwd=dest, stdout=subprocess.PIPE,
                                       stderr=subprocess.STDOUT, text=True)
            text = completed.stdout.replace(str(dest), "$DISPOSABLE").replace(str(root), "$WORKSPACE")
            (logs / f"{name}.log").write_text(text)
            if (completed.returncode == 0) != expected:
                raise RuntimeError(f"unexpected mutation result {name}; see evidence/mutations/{name}.log")
            if marker and marker not in text:
                raise RuntimeError(f"{name} failed for an unexpected reason; expected {marker!r}")
            records.append({"name": name, "command": args, "exit_code": completed.returncode,
                            "expected_success": expected, "log_sha256": hashlib.sha256(text.encode()).hexdigest()})
            print(f"mutation {name}: {'passed' if expected else 'rejected as required'}", flush=True)

        # A clean source snapshot with only pinned dependency caches must pass first.
        command("clean-control-runtime", ["python3", "tools/verify.py", "test"], True)
        command("clean-control", ["python3", "tools/verify.py", "verify"], True)
        rust = dest / "crates/vdiff-check/src/apply.rs"
        original = rust.read_text()
        cases = {
            "keep-copy": ("copy_bytes(source, s, n, out, d);", "copy_bytes(source, s, 0, out, d);"),
            "delete-cursor": ("Ok((s + n, d))", "Ok((s, d))"),
            "final-consumption": ("if s != source.len() {", "if false {"),
            # The impossible success branch preserves the generated result type.
            # The loop invariant guarantees d <= out.len() for every return.
            "always-error": ("    Ok(d)\n}", "    if d <= out.len() { Err(ApplyError::IncompleteSource) } else { Ok(d) }\n}"),
        }
        for name, (old, new) in cases.items():
            if original.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            rust.write_text(original.replace(old, new))
            # Extraction must succeed. A parser/compiler/extractor failure is not a killed proof mutant.
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.Apply"], False,
                    "formal/VerifiedDiff/Refinement/Apply.lean:")
            failure = (logs / f"{name}-proof.log").read_text()
            if "unsolved goals" not in failure and "omega could not prove the goal" not in failure:
                raise RuntimeError(f"{name} did not expose an unproved semantic obligation")
        rust.write_text(original)
        command("restore-extract", ["python3", "tools/verify.py", "extract"], True)
        command("restore-proofs", ["lake", "build"], True)

        generated = dest / "formal/VerifiedDiff/Generated/VdiffCheck.lean"
        old_generated = generated.read_text()
        generated.write_text(old_generated + "\n-- stale mutation\n")
        command("stale-generated", ["python3", "tools/verify.py", "verify"], False,
                "generated Lean differs from fresh extraction")
        generated.write_text(old_generated)
        extra = dest / "formal/VerifiedDiff/Generated/Unexpected.lean"
        extra.write_text("-- file membership mutation\n")
        command("extra-generated-file", ["python3", "tools/verify.py", "verify"], False,
                "generated Lean differs from fresh extraction")
        extra.unlink()

        omitted = dest / "formal/VerifiedDiff/Unimported.lean"
        omitted.write_text("theorem omitted_true : True := True.intro\n")
        command("unimported-module", ["lake", "env", "lean", "formal/VerifiedDiffAudit.lean"], False,
                "unimported project module")
        omitted.unlink()

        # Check a transitive dependency from outside the audited namespace.
        audit = dest / "formal/VerifiedDiffAudit.lean"
        original_audit = audit.read_text()
        audit.write_text(original_audit.replace("#audit_axioms", "axiom Foreign.unsound : False\n"
            "theorem VerifiedDiff.bad_dependency : False := Foreign.unsound\n#audit_axioms"))
        command("forbidden-axiom", ["lake", "env", "lean", "formal/VerifiedDiffAudit.lean"], False,
                "depends on forbidden axiom Foreign.unsound")
        audit.write_text(original_audit)
        proof_map = dest / "evidence/proof-map.json"
        original_map = proof_map.read_text()
        proof_map.write_text("[]\n")
        command("missing-proof-map", ["python3", "-c", "import sys; sys.path.insert(0,'tools'); import verify; verify.coverage()"],
                False, "proof map lacks required M0 obligations")
        proof_map.write_text(original_map)
    return records
