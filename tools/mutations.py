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
                 "formal", "tools", "conformance", "evidence", "spec"]:
        source = root / name
        if source.is_dir():
            shutil.copytree(source, dest / name, ignore=shutil.ignore_patterns("__pycache__"))
        else:
            shutil.copy2(source, dest / name)
    (dest / ".toolchains").symlink_to(root / ".toolchains", target_is_directory=True)
    (dest / ".lake").mkdir()
    (dest / ".lake/packages").symlink_to(root / ".lake/packages", target_is_directory=True)


def run_mutations(root, logs, review_record):
    """Run every mutation, writing logs to `logs`, a milestone-specific directory."""
    records = []
    shutil.rmtree(logs, ignore_errors=True)
    logs.mkdir(parents=True)
    label = logs.relative_to(root)
    with tempfile.TemporaryDirectory(prefix="vdiff-mutations-") as tmp:
        dest = Path(tmp)
        snapshot(root, dest)

        def command(name, args, expected, marker=None):
            completed = subprocess.run(args, cwd=dest, stdout=subprocess.PIPE,
                                       stderr=subprocess.STDOUT, text=True)
            text = completed.stdout.replace(str(dest), "$DISPOSABLE").replace(str(root), "$WORKSPACE")
            (logs / f"{name}.log").write_text(text)
            if (completed.returncode == 0) != expected:
                raise RuntimeError(f"unexpected mutation result {name}; see {label}/{name}.log")
            markers = (marker,) if isinstance(marker, str) else marker
            if markers and not any(m in text for m in markers):
                raise RuntimeError(f"{name} failed for an unexpected reason; expected one of {markers!r}")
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

        # M1a normalizer mutants. Each must extract, fail the normalization
        # refinement with a semantic obligation, and visibly violate the
        # contract by failing the Rust tests on the kernel-checked fixtures.
        normalizer = dest / "crates/vdiff-check/src/normalize.rs"
        original_normalizer = normalizer.read_text()
        normalizer_cases = {
            "merge-any-kind": ("Kind::Keep => matches!(b, Kind::Keep),",
                               "Kind::Keep => matches!(b, Kind::Keep | Kind::Delete),"),
            "zero-span": ("    if span.len == 0 {", "    if false {"),
            "overflow-bound": ("if span.len > usize::MAX - next {", "if span.len >= usize::MAX - next {"),
            "merged-length": ("len: span.len + next,", "len: next + next,"),
            "error-kind": ("return Err(NormalizeError::ZeroLength);", "return Err(NormalizeError::LengthOverflow);"),
            # After the loop, so only the success frame is wrong.
            "prefix-clobber": ("    }\n    Ok(head)\n}\n", "    }\n    if head > 0 {\n        spans[0] = Span {\n"
                               "            kind: Kind::Insert,\n            len: 7,\n        };\n    }\n    Ok(head)\n}\n"),
        }
        test_markers = {"prefix-clobber": "frame"}
        semantic_failures = ["unsolved goals", "omega could not prove", "scalar_tac failed"]
        for name, (old, new) in normalizer_cases.items():
            if original_normalizer.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            normalizer.write_text(original_normalizer.replace(old, new))
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.Normalization"], False,
                    "error: formal/VerifiedDiff/Refinement/Normalization.lean:")
            if not any(f in (logs / f"{name}-proof.log").read_text() for f in semantic_failures):
                raise RuntimeError(f"{name} did not expose an unproved semantic obligation")
            command(name + "-tests", ["python3", "tools/verify.py", "test"], False,
                    "panicked at crates/vdiff-check/tests/normalize.rs")
            if test_markers.get(name, "") not in (logs / f"{name}-tests.log").read_text():
                raise RuntimeError(f"{name} did not fail the expected test assertion")
        normalizer.write_text(original_normalizer)

        # An independent normalization that never merges must fail the
        # canonical-output theorem, whose statement a concrete witness refutes.
        normalization = dest / "formal/VerifiedDiff/Spec/Normalization.lean"
        normalization_proofs = dest / "formal/VerifiedDiff/Proofs/Normalization.lean"
        original_normalization = normalization.read_text()
        original_proofs = normalization_proofs.read_text()

        def theorem_span(start, end):
            first = original_proofs[:original_proofs.index(start)].count("\n") + 1
            return first, original_proofs[:original_proofs.index(end)].count("\n")

        def rejected_within(name, span):
            failure = (logs / f"{name}.log").read_text()
            lines = [int(n) for n in re.findall(r"error: formal/VerifiedDiff/Proofs/Normalization\.lean:(\d+):", failure)]
            if not any(span[0] <= n <= span[1] for n in lines):
                raise RuntimeError(f"{name} was not rejected by the expected theorem")

        merging = "  | t :: rest => if s.kind = t.kind then ⟨s.kind, s.count + t.count⟩ :: rest else s :: t :: rest\n"
        anchors = ["theorem cons_canonical", "theorem normalize_canonical", "theorem normalizeBounded_success",
                   "theorem normalizeBounded_zeroLength"]
        if original_normalization.count(merging) != 1 or any(original_proofs.count(a) != 1 for a in anchors):
            raise RuntimeError("mutation anchor spec-no-merge is ambiguous or missing")
        normalization.write_text(original_normalization.replace(merging, "  | t :: rest => s :: t :: rest\n"))
        command("spec-no-merge", ["lake", "build", "VerifiedDiff.Proofs.Normalization"], False,
                "error: formal/VerifiedDiff/Proofs/Normalization.lean:")
        rejected_within("spec-no-merge", theorem_span("theorem cons_canonical", "theorem normalize_canonical"))
        witness = dest / ".work/NoMergeWitness.lean"
        witness.parent.mkdir(exist_ok=True)
        witness.write_text("import VerifiedDiff.Spec.Normalization\nopen VerifiedDiff.Spec\n"
            "-- Refutes cons_canonical for the mutated specification.\n"
            "example : (⟨.keep, 1⟩ : Span).count ≠ 0 ∧ Canonical [⟨.keep, 1⟩] ∧\n"
            "    ¬ Canonical (cons ⟨.keep, 1⟩ [⟨.keep, 1⟩]) := by simp [Canonical, cons]\n")
        command("spec-no-merge-witness", ["lake", "env", "lean", ".work/NoMergeWitness.lean"], True)
        normalization.write_text(original_normalization)

        # Change the bound consistently in Rust and the bounded specification,
        # so refinement still holds; the success theorem must reject it.
        bound = "          if limit < s.count + t.count then .error .lengthOverflow\n"
        if original_normalization.count(bound) != 1:
            raise RuntimeError("mutation anchor spec-overflow-bound is ambiguous or missing")
        normalization.write_text(original_normalization.replace(bound,
            "          if limit ≤ s.count + t.count then .error .lengthOverflow\n"))
        normalizer.write_text(original_normalizer.replace(*normalizer_cases["overflow-bound"]))
        command("spec-overflow-bound-extract", ["python3", "tools/verify.py", "extract"], True)
        command("spec-overflow-bound-proof", ["lake", "build", "VerifiedDiff.Proofs.Normalization"], False,
                "error: formal/VerifiedDiff/Proofs/Normalization.lean:")
        success = theorem_span("theorem normalizeBounded_success", "theorem normalizeBounded_zeroLength")
        rejected_within("spec-overflow-bound-proof", success)
        # With the success lemma removed, the refinement of the co-mutated pair must still hold.
        body = original_proofs.index(":= by\n", original_proofs.index("theorem normalizeBounded_success")) + len(":= by\n")
        end = original_proofs.index("theorem normalizeBounded_zeroLength")
        normalization_proofs.write_text(original_proofs[:body] + "  sorry\n\n" + original_proofs[end:])
        command("spec-overflow-bound-refines", ["lake", "build", "VerifiedDiff.Refinement.Normalization"], True)
        normalization_proofs.write_text(original_proofs)
        normalization.write_text(original_normalization)
        normalizer.write_text(original_normalizer)
        # M1b decoder and applier mutants, under the same three requirements.
        codec = dest / "crates/vdiff-check/src/vdp1.rs"
        original_codec = codec.read_text()
        codec_cases = {
            "fixed-prefix": ("    p >= 16 || b == FIXED[p]", "    p >= 8 || b == FIXED[p]"),
            "adjacent-opcode": ("        None => false,\n", "        None => true,\n"),
            "source-overrun": ("if consumes_source(k) && d.header.source_length - d.source < n {",
                               "if consumes_source(k) && d.header.source_length - d.source <= n {"),
            "literal-countdown": ("    d.phase = if remaining == 1 {", "    d.phase = if remaining <= 2 {"),
            "payload-count": ("    d.payload += 1;\n", "    d.payload += 2;\n"),
            "finish-source": ("    if d.source < d.header.source_length {", "    if d.source > d.header.source_length {"),
            "header-source": ("    if d.header.source_length != source.len() as u64 {",
                              "    if d.header.source_length > source.len() as u64 {"),
            "literal-advance": ("    a.target += len;\n", "    a.target += 1;\n"),
            "literal-length": ("            len: i - start,\n", "            len: i - start - 1,\n"),
            # The reported header disagrees with the admitted one (fields swapped).
            "header-event": ("            Ok(Step::Header(h)) => return Ok((i + 1, Some(Event::Header(h)))),\n",
                             "            Ok(Step::Header(h)) => {\n"
                             "                let swapped = Header {\n"
                             "                    source_length: h.target_length,\n"
                             "                    target_length: h.source_length,\n"
                             "                    ..h\n"
                             "                };\n"
                             "                return Ok((i + 1, Some(Event::Header(swapped))));\n"
                             "            }\n"),
            "limit-admission": ("    h.source_length <= limits.source as u64\n",
                                "    h.source_length < limits.source as u64\n"),
        }
        for name, (old, new) in codec_cases.items():
            if original_codec.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            codec.write_text(original_codec.replace(old, new))
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.Vdp1Apply"], False,
                    "error: formal/VerifiedDiff/Refinement/Vdp1")
            if not any(f in (logs / f"{name}-proof.log").read_text() for f in semantic_failures):
                raise RuntimeError(f"{name} did not expose an unproved semantic obligation")
            # A failed assertion, or a panic in the codec itself, which also refutes
            # the contract (no panic on any input).
            command(name + "-tests", ["python3", "tools/verify.py", "test"], False,
                    ("panicked at crates/vdiff-check/tests/vdp1.rs", "panicked at crates/vdiff-check/src/vdp1.rs"))
        codec.write_text(original_codec)

        # Swap two opcodes consistently in Rust and the specification decoder:
        # the refinement still holds, but decoding no longer inverts encoding.
        opcode_witness = ("import VerifiedDiff.Spec.Vdp1\nopen VerifiedDiff.Spec VerifiedDiff.Spec.Vdp1\n"
            "set_option maxRecDepth 100000\n"
            "def witness : Document := ⟨⟨3, 3, 1, 9, List.replicate 32 0, List.replicate 32 0,\n"
            "  List.replicate 32 0⟩, [⟨.keep, 3⟩], []⟩\n{}")
        vdp1_spec = dest / "formal/VerifiedDiff/Spec/Vdp1.lean"
        vdp1_proofs = dest / "formal/VerifiedDiff/Proofs/Vdp1.lean"
        original_vdp1_spec, original_vdp1_proofs = vdp1_spec.read_text(), vdp1_proofs.read_text()
        spec_kinds = "  | 0 => some .keep\n  | 1 => some .delete\n"
        rust_kinds = "        0 => Some(Kind::Keep),\n        1 => Some(Kind::Delete),\n"
        lemma_start = "theorem kindOf?_eq_some"
        lemma_end = "theorem spansOf_append"
        if (original_vdp1_spec.count(spec_kinds) != 1 or original_codec.count(rust_kinds) != 1
                or any(original_vdp1_proofs.count(a) != 1 for a in [lemma_start, lemma_end,
                    "theorem opcode_kindOf (k : Kind) : kindOf? (opcode k) = some k := by cases k <;> rfl\n"])):
            raise RuntimeError("mutation anchor spec-opcode-swap is ambiguous or missing")
        vdp1_spec.write_text(original_vdp1_spec.replace(spec_kinds, "  | 0 => some .delete\n  | 1 => some .keep\n"))
        codec.write_text(original_codec.replace(rust_kinds,
            "        0 => Some(Kind::Delete),\n        1 => Some(Kind::Keep),\n"))
        command("spec-opcode-swap-extract", ["python3", "tools/verify.py", "extract"], True)
        command("spec-opcode-swap-proof", ["lake", "build", "VerifiedDiff.Proofs.Vdp1"], False,
                "error: formal/VerifiedDiff/Proofs/Vdp1.lean:")
        swap_witness = dest / ".work/OpcodeSwapWitness.lean"
        swap_witness.write_text(opcode_witness.format(
            "-- Refutes opcode_kindOf for the mutated decoder: KEEP's opcode decodes as DELETE,\n"
            "-- and the valid document's encoding no longer decodes to it.\n"
            "example : kindOf? (opcode .keep) ≠ some .keep := by decide\n"
            "example : decode ⟨100, 100, 100, 1000⟩ witness.encode ≠ .ok witness := by decide\n"))
        command("spec-opcode-swap-witness", ["lake", "env", "lean", ".work/OpcodeSwapWitness.lean"], True)
        # With the two opcode lemmas removed, the refinement of the co-mutated pair still holds.
        s0 = original_vdp1_proofs.index(lemma_start)
        s1 = original_vdp1_proofs.index(lemma_end)
        stubbed = (original_vdp1_proofs[:s0] +
            "theorem kindOf?_eq_some {b : Nat} {k : Kind} (h : kindOf? b = some k) : opcode k = b := by\n  sorry\n\n"
            + original_vdp1_proofs[s1:])
        stubbed = stubbed.replace(
            "theorem opcode_kindOf (k : Kind) : kindOf? (opcode k) = some k := by cases k <;> rfl\n",
            "theorem opcode_kindOf (k : Kind) : kindOf? (opcode k) = some k := by\n  sorry\n")
        vdp1_proofs.write_text(stubbed)
        command("spec-opcode-swap-refines", ["lake", "build", "VerifiedDiff.Refinement.Vdp1Apply"], True)
        vdp1_proofs.write_text(original_vdp1_proofs)
        vdp1_spec.write_text(original_vdp1_spec)
        codec.write_text(original_codec)
        command("restore-extract", ["python3", "tools/verify.py", "extract"], True)
        command("restore-proofs", ["lake", "build"], True)
        # Control: unmutated, the same document decodes from its encoding, so it is valid.
        swap_witness.write_text(opcode_witness.format(
            "example : decode ⟨100, 100, 100, 1000⟩ witness.encode = .ok witness := by decide\n"))
        command("spec-opcode-swap-control", ["lake", "env", "lean", ".work/OpcodeSwapWitness.lean"], True)

        public = dest / "formal/VerifiedDiff/Public.lean"
        original_public = public.read_text()
        # An unsatisfiable hypothesis keeps every proof valid but makes the claim vacuous.
        for name, anchor in [("weakened-statement", "    (capacity : target.length ≤ out.length) :\n"),
                             ("weakened-normalize-statement",
                              "    (fits : ∀ s ∈ canonical, s.count ≤ Usize.max) :\n"),
                             ("weakened-patch-statement",
                              "    (capacity : doc.header.targetLength ≤ out.length) :\n")]:
            if original_public.count(anchor) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            public.write_text(original_public.replace(anchor, anchor[:-3] + " (vacuous : False) :\n"))
            command(name, ["lake", "build"], False, "formal/VerifiedDiff/Contract.lean:")
        public.write_text(original_public)
        # Later audit mutations import the built library.
        command("restore-statement", ["lake", "build"], True)

        # Record a review of the unchanged snapshot, then change one reviewed file.
        # Before the independent review exists, pin a placeholder record in the copy.
        record = dest / review_record
        if not record.exists():
            record.write_text("Placeholder for the disposable review-pin control.\n")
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
                False, "proof map lacks required obligations")
        proof_map.write_text(original_map)
    return records
