"""Exercise proof/gate failures in disposable copies, never the working sources."""
import hashlib
import json
from pathlib import Path
import re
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

        # Change the executor contract consistently with the always-error Rust,
        # so refinement no longer rejects it; the success theorem must.
        spec = dest / "formal/VerifiedDiff/Spec/Patch.lean"
        semantic = dest / "formal/VerifiedDiff/Proofs/Apply.lean"
        original_spec, original_semantic = spec.read_text(), semantic.read_text()
        old_run = "(if s = source.length then .ok d else .error .incompleteSource, buffer)"
        success_head = "    run source literals ops s d buffer = (.ok (d+target.length), write buffer d target) := by\n"
        sound_head = "      d+target.length = length ∧ result = write buffer d target ∧ length ≤ buffer.length := by\n"
        anchors = [(original_spec, old_run)] + [(original_semantic, a) for a in [success_head, sound_head,
            "theorem run_success", "theorem run_sound", "/-- Every successful bounded run", "end VerifiedDiff.Spec"]]
        if any(text.count(anchor) != 1 for text, anchor in anchors):
            raise RuntimeError("mutation anchor spec-always-error is ambiguous or missing")
        spec.write_text(original_spec.replace(old_run, "(if s = source.length then\n"
            "        (if d ≤ buffer.length then .error .incompleteSource else .ok d)\n"
            "      else .error .incompleteSource, buffer)"))
        rust.write_text(original.replace(*cases["always-error"]))
        command("spec-always-error-extract", ["python3", "tools/verify.py", "extract"], True)
        command("spec-always-error-proof", ["lake", "build", "VerifiedDiff.Proofs.Apply"], False,
                "error: formal/VerifiedDiff/Proofs/Apply.lean:")
        # run_sound remains true for this mutant; run_success must be the rejecting proof.
        first = original_semantic[:original_semantic.index("theorem run_success")].count("\n") + 1
        last = original_semantic[:original_semantic.index("theorem run_sound")].count("\n")
        failure = (logs / "spec-always-error-proof.log").read_text()
        lines = [int(n) for n in re.findall(r"error: formal/VerifiedDiff/Proofs/Apply\.lean:(\d+):", failure)]
        if not any(first <= n <= last for n in lines):
            raise RuntimeError("spec-always-error was not rejected by run_success")
        # With both semantic proofs removed, the refinement of the co-mutated pair must still hold.
        start = original_semantic.index(success_head) + len(success_head)
        middle = original_semantic.index("/-- Every successful bounded run")
        sound = original_semantic.index(sound_head) + len(sound_head)
        end = original_semantic.index("end VerifiedDiff.Spec")
        semantic.write_text(original_semantic[:start] + "  sorry\n\n" + original_semantic[middle:sound]
                            + "  sorry\n\n" + original_semantic[end:])
        command("spec-always-error-refines", ["lake", "build", "VerifiedDiff.Refinement.Apply"], True)
        semantic.write_text(original_semantic)
        spec.write_text(original_spec)
        rust.write_text(original)
        command("restore-extract", ["python3", "tools/verify.py", "extract"], True)
        command("restore-proofs", ["lake", "build"], True)

        public = dest / "formal/VerifiedDiff/Public.lean"
        original_public = public.read_text()
        old_capacity = "    (capacity : target.length ≤ out.length) :\n"
        if original_public.count(old_capacity) != 1:
            raise RuntimeError("mutation anchor weakened-statement is ambiguous or missing")
        # An unsatisfiable hypothesis keeps every proof valid but makes the claim vacuous.
        public.write_text(original_public.replace(old_capacity,
            "    (capacity : target.length ≤ out.length) (vacuous : False) :\n"))
        command("weakened-statement", ["lake", "build"], False, "formal/VerifiedDiff/Contract.lean:")
        public.write_text(original_public)
        # Later audit mutations import the built library.
        command("restore-statement", ["lake", "build"], True)

        # Record a review of the unchanged snapshot, then change one reviewed file.
        command("review-pin-control", ["python3", "tools/verify.py", "review-pin"], True)
        command("review-current-control", ["python3", "tools/verify.py", "review-status"], True,
                '"status": "current"')
        edit = dest / "formal/VerifiedDiff/Spec/Edit.lean"
        original_edit = edit.read_text()
        edit.write_text(original_edit + "\n-- contract drift mutation\n")
        command("contract-drift", ["python3", "tools/verify.py", "review-status"], False,
                '"changed": [\n    "formal/VerifiedDiff/Spec/Edit.lean"\n  ]')
        edit.write_text(original_edit)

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
