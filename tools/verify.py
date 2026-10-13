#!/usr/bin/env python3
"""Milestone gates. A failed/missing gate always returns a nonzero status."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from collections import Counter
from datetime import datetime, timezone
from fixtures import coordinator_cases, initialization_cases, sliced_cases, fuel_cases, workspace_cases, admission_cases, finalized_cases, encoding_cases, cases, diff_cases, modules, normalize_cases, plan_cases, vdp1_cases

ROOT = Path(__file__).resolve().parent.parent
PINS = dict(line.split("=", 1) for line in (ROOT / "tools/toolchain.env").read_text().splitlines() if line and not line.startswith("#"))
TOOL = ROOT / ".toolchains/aeneas"
GENERATED = ROOT / "formal/VerifiedDiff/Generated"
# The milestone whose evidence and review this tree produces. Closed
# milestones keep their records under evidence/ and are reproducible from
# their tags (M0: tag m0).
MILESTONE = "M1e"
SCOPE = ("M0 in-memory byte patch application, M1a span normalization, M1b VDP1 decoding and streaming "
         "application, M1c bounded reference diff (dp-delete-first-v1), "
         "M1d strict Rust plan validation and bounded VDP1 encoding with host digest finalization and detached policy metadata; "
         "M1e engine/checker separation, proved cell/byte workspace admission, native reference allocation, cumulative fuel ledger, bounded sliced DP/traceback, provider-backed initialization with native ledger adapters, the job coordinator owning one cumulative ledger and bounded strict checking (remaining kernel work pending)")
# Boundary and admission slices preserve previous claims; they do not close M1e.
PENDING_OBLIGATIONS = [
    "job-wide bounded snapshots, file-backed spooling and native file storage for inputs (ADR 0023)",
    "full M1e mutation evidence and independent review",
]
REVIEW_PIN = ROOT / f"evidence/{MILESTONE.lower()}-review-pin.json"
REVIEW_RECORD = f"evidence/{MILESTONE.lower()}-independent-review.md"
MUTATION_RECORDS = ROOT / f"evidence/{MILESTONE.lower()}-mutations.json"
MUTATION_LOGS = ROOT / f"evidence/{MILESTONE.lower()}-mutations"
# Theorem statements, the definitions they read, and the gates that check them.
# Any change makes the recorded independent review stale.
REVIEWED = [
    "spec/0011-m1e-reference-preparation.md", "conformance/initialization.tsv",
    "crates/vdiff-contracts/src/initialization.rs", "crates/vdiff-kernel/src/initialization.rs",
    "crates/vdiff-kernel/tests/initialization.rs",
    "spec/0013-m1e-bounded-checking.md", "spec/0012-m1e-job-coordinator.md", "conformance/coordinator.tsv",
    "spec/0014-m1e-coordinator-checking.md", "spec/0015-m1e-latched-decoder.md",
    "spec/0016-m1e-bounded-cleanup.md", "spec/0017-m1e-bounded-encoding.md", "spec/0018-m1e-bounded-digest-scan.md",
    "spec/0019-m1e-bounded-finalize.md",
    "spec/0020-m1e-sha256-provider.md", "crates/vdiff-host/src/sha256.rs", "crates/vdiff-host/tests/sha256.rs",
    "spec/0021-m1e-commit-lifecycle.md", "formal/VerifiedDiff/Spec/Lifecycle.lean", "formal/VerifiedDiff/Proofs/Lifecycle.lean",
    "formal/VerifiedDiff/Refinement/Lifecycle.lean", "formal/VerifiedDiff/Refinement/LifecycleAbs.lean",
    "formal/VerifiedDiff/Refinement/CleanupCells.lean", "crates/vdiff-kernel/src/cleanup_cells.rs", "crates/vdiff-kernel/tests/cleanup_cells.rs",
    "crates/vdiff-kernel/src/lifecycle.rs", "crates/vdiff-kernel/tests/lifecycle.rs",
    "spec/0022-m1e-native-publication.md", "crates/vdiff-host/src/publish.rs", "crates/vdiff-host/tests/publish.rs",
    "spec/0023-m1e-byte-workflows.md", "crates/vdiff-host/src/workflow.rs", "crates/vdiff-host/tests/workflow.rs",
    "spec/0024-m1e-reference-cleanup.md", "crates/vdiff-host/src/cleaning.rs",
    "crates/vdiff-cli/src/main.rs", "crates/vdiff-cli/tests/cli.rs", "crates/vdiff-cli/Cargo.toml",
    "crates/vdiff-kernel/src/digest.rs", "crates/vdiff-kernel/tests/digest.rs",
    "formal/VerifiedDiff/Spec/Digest.lean", "formal/VerifiedDiff/Proofs/Digest.lean",
    "formal/VerifiedDiff/Refinement/Digest.lean",
    "crates/vdiff-check/src/encoding.rs", "formal/VerifiedDiff/Proofs/SpoolSession.lean",
    "formal/VerifiedDiff/Refinement/SpoolSession.lean", "crates/vdiff-kernel/src/cleanup.rs",
    "crates/vdiff-kernel/tests/cleanup.rs", "formal/VerifiedDiff/Spec/Cleanup.lean",
    "formal/VerifiedDiff/Proofs/Cleanup.lean", "formal/VerifiedDiff/Refinement/Cleanup.lean",
    "formal/VerifiedDiff/Spec/Checking.lean", "formal/VerifiedDiff/Proofs/Checking.lean",
    "formal/VerifiedDiff/Refinement/Checking.lean", "formal/VerifiedDiff/Refinement/Plan.lean",
    "crates/vdiff-contracts/src/plan.rs", "crates/vdiff-check/src/plan.rs", "crates/vdiff-check/tests/plan.rs",
    "crates/vdiff-contracts/src/coordinator.rs", "crates/vdiff-kernel/src/coordinator.rs",
    "crates/vdiff-kernel/tests/coordinator.rs",
    "formal/VerifiedDiff/Spec/Coordinator.lean", "formal/VerifiedDiff/Proofs/Coordinator.lean",
    "formal/VerifiedDiff/Refinement/Coordinator.lean", "formal/VerifiedDiff/Public.lean",
    "formal/VerifiedDiff/Spec/Initialization.lean", "formal/VerifiedDiff/Proofs/Initialization.lean",
    "formal/VerifiedDiff/Refinement/Initialization.lean", "formal/VerifiedDiff/Refinement/Preparation.lean",
    "spec/0010-m1e-sliced-reference.md", "conformance/sliced.tsv",
    "crates/vdiff-contracts/src/slicing.rs", "crates/vdiff-engine/src/sliced.rs",
    "crates/vdiff-engine/tests/sliced.rs",
    "formal/VerifiedDiff/Spec/Slicing.lean", "formal/VerifiedDiff/Proofs/Slicing.lean",
    "formal/VerifiedDiff/Spec/SlicedDiff.lean", "formal/VerifiedDiff/Proofs/SlicedDiff.lean",
    "formal/VerifiedDiff/Refinement/SlicedDiff.lean",
    "formal/VerifiedDiff/Spec/Edit.lean", "formal/VerifiedDiff/Spec/Cost.lean",
    "formal/VerifiedDiff/Spec/Patch.lean", "formal/VerifiedDiff/Spec/Normalization.lean",
    "formal/VerifiedDiff/Spec/Vdp1.lean", "formal/VerifiedDiff/Spec/Diff.lean",
    "formal/VerifiedDiff/Spec/Fuel.lean", "formal/VerifiedDiff/Proofs/Fuel.lean",
    "formal/VerifiedDiff/Refinement/Fuel.lean", "spec/0009-m1e-fuel-ledger.md",
    "crates/vdiff-contracts/src/fuel.rs", "crates/vdiff-kernel/src/fuel.rs",
    "crates/vdiff-kernel/tests/fuel.rs", "conformance/fuel.tsv",
    "formal/VerifiedDiff/Spec/Workspace.lean", "spec/0008-m1e-reference-storage.md",
    "crates/vdiff-kernel/src/workspace.rs", "crates/vdiff-kernel/tests/workspace.rs",
    "crates/vdiff-host/Cargo.toml", "crates/vdiff-host/src/lib.rs", "conformance/workspace.tsv",
    "formal/VerifiedDiff/Spec/Admission.lean", "spec/0007-m1e-reference-admission.md",
    "crates/vdiff-kernel/Cargo.toml", "crates/vdiff-kernel/src/lib.rs",
    "crates/vdiff-kernel/src/admission.rs",
    "crates/vdiff-contracts/src/workspace.rs", "crates/vdiff-kernel/tests/admission.rs",
    "crates/vdiff-verify/tests/admission.rs", "conformance/admission.tsv",
    "formal/VerifiedDiff/Spec/Plan.lean", "formal/VerifiedDiff/Spec/Encoding.lean",
    "formal/VerifiedDiff/Refinement/Abstraction.lean",
    "formal/VerifiedDiff/Statements.lean", "formal/VerifiedDiff/Contract.lean",
    "spec/0001-m0-representation.md", "spec/0002-m1a-normalization.md", "spec/0003-m1b-vdp1.md",
    "spec/0004-m1c-reference-diff.md",
    "spec/0005-m1d-plan-lowering.md", "spec/0006-m1e-kernel-boundary.md",
    "Cargo.toml", "Cargo.lock", "crates/vdiff-contracts/Cargo.toml", "crates/vdiff-check/Cargo.toml",
    "crates/vdiff-engine/Cargo.toml", "crates/vdiff-verify/Cargo.toml",
    "crates/vdiff-verify/src/lib.rs", "crates/vdiff-engine/src/lib.rs", "crates/vdiff-check/src/lib.rs", "conformance/plan.tsv",
    "crates/vdiff-contracts/src/encoding.rs", "crates/vdiff-check/tests/encoding.rs",
    "conformance/encoding.tsv", "conformance/finalized.tsv", "crates/vdiff-contracts/src/plan.rs", "crates/vdiff-check/tests/plan.rs",
    "crates/vdiff-contracts/src/patch.rs", "crates/vdiff-contracts/src/span.rs",
    "crates/vdiff-contracts/src/vdp1.rs", "crates/vdiff-check/tests/vdp1.rs", "conformance/vdp1.tsv",
    "crates/vdiff-contracts/src/diff.rs", "crates/vdiff-engine/tests/dp.rs", "conformance/diff.tsv",
    "crates/vdiff-check/tests/conformance.rs", "crates/vdiff-check/tests/normalize.rs",
    "conformance/apply.tsv", "conformance/normalize.tsv", "evidence/proof-map.json", REVIEW_RECORD,
    "formal/VerifiedDiff.lean", "formal/VerifiedDiffAudit.lean", "formal/VerifiedDiff/Audit.lean",
    "tools/verify.py", "tools/mutations.py", "tools/fixtures.py", "tools/toolchain.env",
    "xtask/src/main.rs", ".cargo/config.toml", "lakefile.toml", "lake-manifest.json"]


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


# Every crate that contributes code or extraction roots is checked before extraction.
COVERED_CRATES = {
    "vdiff-contracts": (),
    "vdiff-check": ("vdiff-contracts",),
    "vdiff-engine": ("vdiff-contracts",),
    "vdiff-kernel": ("vdiff-contracts",),
    "vdiff-verify": ("vdiff-contracts", "vdiff-check", "vdiff-engine", "vdiff-kernel"),
}


# Host orchestration is tested natively, not included in the extracted model.
NATIVE_CRATES = {"vdiff-host": ("vdiff-contracts", "vdiff-kernel", "vdiff-engine", "vdiff-check")}


def configuration():
    """Keep production dependencies inward and runtime/extraction code selection equal."""
    for crate, dependencies in (COVERED_CRATES | NATIVE_CRATES).items():
        directory = ROOT / "crates" / crate
        manifest = tomllib.loads((directory / "Cargo.toml").read_text())
        if ((directory / "build.rs").exists() or "build" in manifest["package"] or
                any(key in manifest for key in ("features", "build-dependencies", "target"))):
            raise RuntimeError(f"new build configuration needs correspondence review: {crate}")
        expected = {name: {"path": "../" + name} for name in dependencies}
        dev = {"vdiff-check": {"path": "../vdiff-check"}} if crate == "vdiff-engine" else {}
        if manifest.get("dependencies", {}) != expected or manifest.get("dev-dependencies", {}) != dev:
            raise RuntimeError(f"covered crate dependency boundary changed: {crate}")
        if crate == "vdiff-verify" and manifest["package"].get("publish") is not False:
            raise RuntimeError("verification root must remain unpublished")
        if crate in NATIVE_CRATES:
            continue  # Native unit-test cfg is outside the correspondence claim.
        for path in (directory / "src").rglob("*.rs"):
            if re.search(r"\b(cfg|cfg_attr)\s*[!(]", path.read_text()):
                raise RuntimeError(f"conditional covered code needs correspondence review: {path}")


def extracted_model_coverage(dest):
    """An empty/partial successful extraction is not a correspondence result."""
    text = "\n".join(path.read_text() for path in sorted(dest.rglob("*.lean")))
    definitions = Counter(re.findall(r"(?m)^def ([\w.]+)\b", text))
    entries = json.loads((ROOT / "evidence/proof-map.json").read_text())
    for entry in entries:
        model = entry["model"]
        if model == "-":
            continue
        prefix = "VerifiedDiffRust."
        if not model.startswith(prefix):
            raise RuntimeError(f"unexpected extracted model name: {model}")
        name = model[len(prefix):]
        names = ([name[:-1] + field for field in ("source", "target", "spans", "policy")]
                 if name == "vdiff_check.plan.ValidatedPlan.impl.*" else [name])
        for required in names:
            if definitions[required] != 1:
                raise RuntimeError(f"extracted model must define exactly once: {prefix}{required}")
    types = Counter(re.findall(r'rust_type "(vdiff_contracts::[^"\n]+)"', text))
    if not types or any(count != 1 for count in types.values()):
        raise RuntimeError("extracted model must have one shared contract type universe")


def extract(dest):
    configuration()
    toolchain()
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    llbc = work / "vdiff_verify.llbc"
    llbc.unlink(missing_ok=True)
    env = compiler_env(PINS["EXTRACTION_RUST"])
    env["CARGO_TARGET_DIR"] = str(work / "charon-target")
    run([TOOL / "charon/bin/charon", "cargo", "--preset=aeneas", "--error-on-warnings",
         "--include", "vdiff_contracts", "--include", "vdiff_check", "--include", "vdiff_engine", "--include", "vdiff_kernel",
         "--start-from", "vdiff_verify", "--start-from", "vdiff_check", "--start-from", "vdiff_engine", "--start-from", "vdiff_kernel",
         "--dest-file", llbc, "--", "--package", "vdiff-verify",
         "--lib", "--target", PINS["TARGET"], "--no-default-features", "--locked"], env=env)
    if not llbc.is_file():
        raise RuntimeError("Charon did not emit fresh LLBC")
    dest.mkdir(parents=True, exist_ok=True)
    run([TOOL / "bin/aeneas", "-backend", "lean", "-loops-to-rec", "-abort-on-error",
         "-warnings-as-errors", "-no-progress-bar", "-namespace", "VerifiedDiffRust", "-dest", dest, llbc])
    for path in dest.rglob("*.lean"):
        # A bare placeholder word, not a dotted or `::`-separated name such as
        # the extracted `vdiff_kernel.coordinator.admit` definition.
        if re.search(r"(?<![\w.:])(axiom|sorry|admit)\b", path.read_text()):
            raise RuntimeError(f"unapproved generated axiom/placeholder in {path}")

    extracted_model_coverage(dest)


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
        "termination": "VerifiedDiff.apply_terminates",
        "span-kind": "VerifiedDiff.Refinement.same_kind_spec",
        "span-prepend": "VerifiedDiff.Refinement.prepend_spec",
        "normalize": "VerifiedDiff.Refinement.normalize_refines",
        "normalize-success": "VerifiedDiff.normalize_success",
        "normalize-sound": "VerifiedDiff.normalize_sound",
        "normalize-preserves": "VerifiedDiff.normalize_preserves",
        "normalize-fixed": "VerifiedDiff.normalize_fixed",
        "normalize-termination": "VerifiedDiff.normalize_terminates",
        "normalize-rejects": "VerifiedDiff.normalize_rejects",
        "normalize-characterized": "VerifiedDiff.Spec.normalize_eq_some_iff",
        "canonical-unique": "VerifiedDiff.Spec.canonical_unique",
        "normalize-of-valid": "VerifiedDiff.Spec.normalize_of_valid",
        "vdp1-decode": "VerifiedDiff.Spec.Vdp1.decode_eq_ok_iff",
        "vdp1-step": "VerifiedDiff.Refinement.step_spec",
        "vdp1-decoder": "VerifiedDiff.Refinement.decoder_spec",
        "vdp1-next": "VerifiedDiff.Refinement.next_refines",
        "vdp1-finish": "VerifiedDiff.Refinement.finish_refines",
        "vdp1-stream-decoder": "VerifiedDiff.Refinement.stream_decoder_spec",
        "vdp1-stream-latched": "VerifiedDiff.Refinement.stream_latched",
        "vdp1-stream-next": "VerifiedDiff.Refinement.stream_next_refines",
        "vdp1-stream-finish": "VerifiedDiff.Refinement.stream_finish_refines",
        "cleanup-scrub-refines": "VerifiedDiff.Refinement.scrub_refines",
        "cleanup-scrub-loop": "VerifiedDiff.Refinement.scrub_loop_spec",
        "cleanup-drive-complete": "VerifiedDiff.Spec.Cleanup.drive_complete",
        "cleanup-partitions-equivalent": "VerifiedDiff.Spec.Cleanup.drive_partitions",
        "cleanup-drive-bounded": "VerifiedDiff.Spec.Cleanup.drive_bounded",
        "cleanup-cells-loop": "VerifiedDiff.Refinement.scrub_cells_loop_spec",
        "cleanup-cells-refines": "VerifiedDiff.Refinement.scrub_cells_refines",
        "encode-spool-start": "VerifiedDiff.Refinement.spool_start_spec",
        "encode-spool-advance": "VerifiedDiff.Refinement.spool_advance_spec",
        "encode-spool-next-cost": "VerifiedDiff.Refinement.spool_next_cost_spec",
        "encode-spool-done": "VerifiedDiff.Refinement.spool_advance_done_matches",
        "encode-spool-records": "VerifiedDiff.Refinement.stage_records_loop_spec",
        "encode-finalize-header": "VerifiedDiff.Refinement.finalize_header_direct",
        "encode-finalize-short": "VerifiedDiff.Refinement.finalize_short_spec",
        "lifecycle-step": "VerifiedDiff.Refinement.lifecycle_step_refines",
        "lifecycle-admit": "VerifiedDiff.Refinement.lifecycle_admit_refines",
        "lifecycle-issue": "VerifiedDiff.Refinement.lifecycle_issue_refines",
        "lifecycle-commit-authorization": "VerifiedDiff.Spec.Lifecycle.commit_requires_authorization",
        "lifecycle-cancel-before-authorization": "VerifiedDiff.Spec.Lifecycle.cancel_only_before_authorization",
        "lifecycle-authorized-cutoff": "VerifiedDiff.Spec.Lifecycle.authorized_cancel_cutoff",
        "lifecycle-committed-final": "VerifiedDiff.Spec.Lifecycle.committed_is_final",
        "lifecycle-rejected-final": "VerifiedDiff.Spec.Lifecycle.rejected_is_final",
        "lifecycle-cancelled-final": "VerifiedDiff.Spec.Lifecycle.cancelled_is_final",
        "lifecycle-authorize-validation": "VerifiedDiff.Spec.Lifecycle.authorize_requires_validation",
        "lifecycle-validate-seal": "VerifiedDiff.Spec.Lifecycle.validate_requires_seal",
        "lifecycle-seal-tentative": "VerifiedDiff.Spec.Lifecycle.seal_requires_tentative",
        "lifecycle-issue-fresh": "VerifiedDiff.Spec.Lifecycle.issue_fresh",
        "lifecycle-issue-exhausted": "VerifiedDiff.Spec.Lifecycle.issue_exhausted",
        "lifecycle-issued-increase": "VerifiedDiff.Spec.Lifecycle.issued_identities_increase",
        "digest-scan-advance": "VerifiedDiff.Refinement.digest_advance_spec",
        "digest-scan-partition": "VerifiedDiff.Spec.Digest.fed_eq",
        "digest-scan-complete": "VerifiedDiff.Spec.Digest.fed_complete",
        "vdp1-check-header": "VerifiedDiff.Refinement.check_header_spec",
        "vdp1-apply-event": "VerifiedDiff.Refinement.apply_event_spec",
        "vdp1-header-bytes": "VerifiedDiff.Refinement.header_bytes_spec",
        "vdp1-applier": "VerifiedDiff.Refinement.applier_init",
        "vdp1-apply-event-termination": "VerifiedDiff.Refinement.apply_event_terminates",
        "vdp1-written": "VerifiedDiff.Refinement.written_spec",
        "vdp1-run-append": "VerifiedDiff.Spec.Vdp1.run_append",
        "vdp1-apply-events-append": "VerifiedDiff.Spec.Vdp1.applyEvents_append",
        "vdp1-apply-patch": "VerifiedDiff.Refinement.apply_patch_spec",
        "vdp1-apply-success": "VerifiedDiff.apply_patch_success",
        "vdp1-apply-sound": "VerifiedDiff.apply_patch_sound",
        "vdp1-apply-termination": "VerifiedDiff.apply_patch_terminates",
        "vdp1-apply-decode-error": "VerifiedDiff.apply_patch_decode_error",
        "vdp1-apply-document": "VerifiedDiff.Spec.Vdp1.apply_document",
        "vdp1-strict-decode": "VerifiedDiff.Spec.Vdp1.strictDecode_eq_ok_iff",
        "dp-cells": "VerifiedDiff.Refinement.cells_spec",
        "dp-cell": "VerifiedDiff.Refinement.cell_spec",
        "dp-fill": "VerifiedDiff.Refinement.fill_spec",
        "dp-choose": "VerifiedDiff.Refinement.choose_spec",
        "dp-push": "VerifiedDiff.Refinement.push_spec",
        "dp-trace": "VerifiedDiff.Refinement.trace_spec",
        "dp-diff": "VerifiedDiff.Refinement.diff_refines",
        "dp-success": "VerifiedDiff.diff_success",
        "dp-sound": "VerifiedDiff.diff_sound",
        "dp-termination": "VerifiedDiff.diff_terminates",
        "dp-rejects": "VerifiedDiff.diff_rejects",
        "dp-cell-count": "VerifiedDiff.cells_count",
        "dp-reconstruction": "VerifiedDiff.Spec.diff_meaning",
        "dp-optimal": "VerifiedDiff.Spec.diff_optimal",
        "dp-minimal": "VerifiedDiff.Spec.dist_minimal",
        "dp-lcs": "VerifiedDiff.Spec.dist_lcs",
        "dp-policy": "VerifiedDiff.Spec.trace_cons_cons",
        "dp-canonical": "VerifiedDiff.Spec.diff_canonical",
        "dp-covers": "VerifiedDiff.Spec.diff_covers",
        "dp-length": "VerifiedDiff.Spec.diff_length_le",
        "plan-check": "VerifiedDiff.Spec.Plan.check_ok_iff",
        "plan-coverage": "VerifiedDiff.Spec.Plan.Reads.sound",
        "plan-strict-of-coverage": "VerifiedDiff.Spec.Plan.reads_of_coverage_meaning",
        "plan-diff-valid": "VerifiedDiff.Spec.Plan.diff_valid",
        "plan-literal-script": "VerifiedDiff.Spec.Plan.edits_literals",
        "plan-lowering": "VerifiedDiff.Spec.Plan.lower_meaning",
        "plan-payload-length": "VerifiedDiff.Spec.Plan.lower_payload_length",
        "plan-lower-valid": "VerifiedDiff.Spec.Plan.lower_valid",
        "plan-lower-roundtrip": "VerifiedDiff.Spec.Plan.lower_strict_roundtrip",
        "plan-lower-apply": "VerifiedDiff.Spec.Plan.lower_apply",
        "plan-validate-refines": "VerifiedDiff.Refinement.validate_refines",
        "plan-validate-termination": "VerifiedDiff.validate_plan_terminates",
        "plan-validate-success": "VerifiedDiff.validate_plan_success",
        "plan-validate-sound": "VerifiedDiff.validate_plan_sound",
        "plan-validate-rejects": "VerifiedDiff.validate_plan_rejects",
        "plan-validated-accessors": "VerifiedDiff.Refinement.validated_plan_accessors",
        "encoding-size-loop": "VerifiedDiff.Refinement.framed_size_loop_spec",
        "encoding-size": "VerifiedDiff.Refinement.framed_size_eq",
        "encoding-storage": "VerifiedDiff.Refinement.storage_refines",
        "encoding-preflight": "VerifiedDiff.Refinement.preflight_refines",
        "encoding-storage-termination": "VerifiedDiff.storage_terminates",
        "encoding-preflight-termination": "VerifiedDiff.preflight_terminates",
        "encoding-preflight-success": "VerifiedDiff.preflight_success",
        "encoding-preflight-sound": "VerifiedDiff.preflight_sound",
        "encoding-storage-characterized": "VerifiedDiff.Spec.Encoding.storage_ok_iff",
        "encoding-preflight-characterized": "VerifiedDiff.Spec.Encoding.preflight_ok_iff",
        "encoding-document-length": "VerifiedDiff.Spec.Encoding.lower_encode_length",
        "encoding-u64-loop": "VerifiedDiff.Refinement.write_u64_loop_spec",
        "encoding-u64": "VerifiedDiff.Refinement.write_u64_spec",
        "encoding-opcode": "VerifiedDiff.Refinement.opcode_spec",
        "encoding-write-span": "VerifiedDiff.Refinement.write_span_spec",
        "encoding-payload-loop": "VerifiedDiff.Refinement.write_payload_loop_spec",
        "encoding-payload": "VerifiedDiff.Refinement.write_payload_spec",
        "encoding-spool": "VerifiedDiff.Refinement.spool_refines",
        "encoding-spool-termination": "VerifiedDiff.spool_terminates",
        "encoding-spool-success": "VerifiedDiff.spool_success",
        "encoding-spool-rejects": "VerifiedDiff.spool_rejects",
        "encoding-payload-lowering": "VerifiedDiff.Spec.Encoding.payloadFrom_eq",
        "encoding-staging-magic": "VerifiedDiff.Spec.Encoding.staged_invalid_magic",
        "encoding-header": "VerifiedDiff.Refinement.write_header_spec",
        "encoding-finalized": "VerifiedDiff.Refinement.encode_refines",
        "encoding-finalized-termination": "VerifiedDiff.encode_terminates",
        "encoding-finalized-success": "VerifiedDiff.encode_success",
        "encoding-finalized-rejects": "VerifiedDiff.encode_rejects",
        "encoding-digest-range": "VerifiedDiff.Spec.Encoding.staged_payload",
        "encoding-header-replacement": "VerifiedDiff.Spec.Encoding.finalize_staged",
        'reference-cells-characterized': 'VerifiedDiff.Spec.Admission.referenceCells_ok_iff',
        'reference-cells-errors': 'VerifiedDiff.Spec.Admission.referenceCells_error_iff',
        'reference-cells-refines': 'VerifiedDiff.Refinement.reference_cells_refines',
        'reference-cells-terminates': 'VerifiedDiff.reference_cells_terminates',
        'reference-cells-success': 'VerifiedDiff.reference_cells_success',
        'reference-cells-sound': 'VerifiedDiff.reference_cells_sound',
        'reference-cells-rejects': 'VerifiedDiff.reference_cells_rejects',
        'reference-cells-engine': 'VerifiedDiff.reference_cells_engine',
        "workspace-storage-characterized": "VerifiedDiff.Spec.Workspace.referenceStorage_ok_iff",
        "buffer-bytes-refines": "VerifiedDiff.Refinement.buffer_bytes_refines",
        "reference-storage-refines": "VerifiedDiff.Refinement.reference_storage_refines",
        "reference-storage-terminates": "VerifiedDiff.reference_storage_terminates",
        "reference-storage-success": "VerifiedDiff.reference_storage_success",
        "reference-storage-sound": "VerifiedDiff.reference_storage_sound",
        "reference-storage-rejects": "VerifiedDiff.reference_storage_rejects"}
    required.update({
        'fuel-spec-create-ok-iff': 'VerifiedDiff.Spec.Fuel.create_ok_iff',
        'fuel-spec-create-valid': 'VerifiedDiff.Spec.Fuel.create_valid',
        'fuel-spec-reserve-valid': 'VerifiedDiff.Spec.Fuel.reserve_valid',
        'fuel-spec-reserve-success': 'VerifiedDiff.Spec.Fuel.reserve_success',
        'fuel-spec-reserve-exhausted': 'VerifiedDiff.Spec.Fuel.reserve_exhausted',
        'fuel-spec-reserve-progress': 'VerifiedDiff.Spec.Fuel.reserve_progress',
        'fuel-spec-reserve-error': 'VerifiedDiff.Spec.Fuel.reserve_error',
        'fuel-spec-settle-valid': 'VerifiedDiff.Spec.Fuel.settle_valid',
        'fuel-spec-settle-charges': 'VerifiedDiff.Spec.Fuel.settle_charges',
        'fuel-spec-cleanup-valid': 'VerifiedDiff.Spec.Fuel.cleanup_valid',
        'fuel-spec-settle-error': 'VerifiedDiff.Spec.Fuel.settle_error',
        'fuel-spec-cleanup-error': 'VerifiedDiff.Spec.Fuel.cleanup_error',
        'fuel-spec-cleanup-irreversible': 'VerifiedDiff.Spec.Fuel.cleanup_irreversible',
        'fuel-spec-run-bounded': 'VerifiedDiff.Spec.Fuel.run_bounded',
        'fuel-spec-run-cleanup': 'VerifiedDiff.Spec.Fuel.run_cleanup',
        'fuel-new-refines': 'VerifiedDiff.Refinement.fuel_new_refines',
        'fuel-balance-refines': 'VerifiedDiff.Refinement.fuel_balance_refines',
        'fuel-reserve-refines': 'VerifiedDiff.Refinement.fuel_reserve_refines',
        'fuel-settle-refines': 'VerifiedDiff.Refinement.fuel_settle_refines',
        'fuel-cleanup-refines': 'VerifiedDiff.Refinement.fuel_cleanup_refines',
        'fuel-snapshot-refines': 'VerifiedDiff.Refinement.fuel_snapshot_refines',
        'fuel-new-success': 'VerifiedDiff.fuel_new_success',
        'fuel-new-rejects': 'VerifiedDiff.fuel_new_rejects',
        'fuel-reserve-success': 'VerifiedDiff.fuel_reserve_success',
        'fuel-reserve-bounds': 'VerifiedDiff.fuel_reserve_bounds',
        'fuel-settle-charges': 'VerifiedDiff.fuel_settle_charges',
        'fuel-errors-atomic': 'VerifiedDiff.fuel_errors_atomic'
    })
    required.update({
        'sliced-spec-partitions': 'VerifiedDiff.Spec.SlicedDiff.partitions_eq',
        'sliced-spec-complete': 'VerifiedDiff.Spec.SlicedDiff.advance_complete',
        'sliced-spec-initial': 'VerifiedDiff.Spec.SlicedDiff.initial_complete',
        'initialization-start-refines': 'VerifiedDiff.Refinement.initialization_start_refines',
        'initialization-terminal-refines': 'VerifiedDiff.Refinement.initialization_terminal_refines',
        'initialization-outcome-refines': 'VerifiedDiff.Refinement.initialization_outcome_refines',
        'initialization-step-refines': 'VerifiedDiff.Refinement.initialization_step_refines',
        'initialization-loop-refines': 'VerifiedDiff.Refinement.initialization_loop_refines',
        'initialization-advance-refines': 'VerifiedDiff.Refinement.initialization_advance_refines',
        'initialization-run-refines': 'VerifiedDiff.Refinement.initialization_run_refines',
        'initialization-observe-refines': 'VerifiedDiff.Refinement.initialization_observe_refines',
        'initialization-advance-zero': 'VerifiedDiff.Refinement.initialization_advance_zero',
        'initialization-advance-terminal': 'VerifiedDiff.Refinement.initialization_advance_terminal',
        'initialization-advance-progress': 'VerifiedDiff.initialization_advance_progress',
        'initialization-partitions-equivalent': 'VerifiedDiff.initialization_partitions_equivalent',
        'initialization-run-complete': 'VerifiedDiff.initialization_run_complete',
        'initialization-start-success': 'VerifiedDiff.initialization_start_success',
        'fuel-settle-report': 'VerifiedDiff.Refinement.fuel_settle_report',
        'sliced-settlement-bridge': 'VerifiedDiff.Refinement.sliced_settlement_bridge',
        'initialization-settlement-bridge': 'VerifiedDiff.Refinement.initialization_settlement_bridge',
        'initialization-spec-rank-decreases': 'VerifiedDiff.Spec.Initialization.rank_decreases',
        'initialization-spec-advance-bounded': 'VerifiedDiff.Spec.Initialization.advance_bounded',
        'initialization-spec-advance-progress': 'VerifiedDiff.Spec.Initialization.advance_progress',
        'initialization-spec-partitions-eq': 'VerifiedDiff.Spec.Initialization.partitions_eq',
        'initialization-spec-advance-complete': 'VerifiedDiff.Spec.Initialization.advance_complete',
        'initialization-spec-accepts-success': 'VerifiedDiff.Spec.Initialization.accepts_success',
        'sliced-start-refines': 'VerifiedDiff.Refinement.sliced_start_refines',
        'sliced-terminal-refines': 'VerifiedDiff.Refinement.sliced_terminal_refines',
        'sliced-outcome-refines': 'VerifiedDiff.Refinement.sliced_outcome_refines',
        'sliced-step-refines': 'VerifiedDiff.Refinement.sliced_step_refines',
        'sliced-advance-loop-refines': 'VerifiedDiff.Refinement.sliced_advance_loop_refines',
        'sliced-advance-refines': 'VerifiedDiff.Refinement.sliced_advance_refines',
        'sliced-output-refines': 'VerifiedDiff.Refinement.sliced_output_refines',
        'sliced-run-refines': 'VerifiedDiff.Refinement.sliced_run_refines',
        'sliced-observe-refines': 'VerifiedDiff.Refinement.sliced_observe_refines',
        'sliced-advance-zero': 'VerifiedDiff.Refinement.sliced_advance_zero',
        'sliced-advance-terminal': 'VerifiedDiff.Refinement.sliced_advance_terminal',
        'sliced-start-success': 'VerifiedDiff.sliced_start_success',
        'sliced-start-rejects': 'VerifiedDiff.sliced_start_rejects',
        'sliced-advance-progress': 'VerifiedDiff.sliced_advance_progress',
        'sliced-partitions-equivalent': 'VerifiedDiff.sliced_partitions_equivalent',
        'sliced-run-complete': 'VerifiedDiff.sliced_run_complete',
        'sliced-start-observe': 'VerifiedDiff.sliced_start_observe',
        'checking-spec-run': 'VerifiedDiff.Spec.Checking.run_check',
        'checking-spec-ok-iff': 'VerifiedDiff.Spec.Checking.run_check_ok_iff',
        'checking-spec-partitions': 'VerifiedDiff.Spec.Checking.partitions_eq',
        'checking-spec-completes': 'VerifiedDiff.Spec.Checking.partition_run',
        'checking-spec-bounded': 'VerifiedDiff.Spec.Checking.drive_bounded',
        'checking-spec-step': 'VerifiedDiff.Spec.Checking.step_props',
        'checking-terminal-spec': 'VerifiedDiff.Refinement.checking_terminal_spec',
        'checking-start-spec': 'VerifiedDiff.Refinement.checking_start_spec',
        'checking-finish-spec': 'VerifiedDiff.Refinement.checking_finish_spec',
        'checking-compare-spec': 'VerifiedDiff.Refinement.checking_compare_spec',
        'checking-inspect-spec': 'VerifiedDiff.Refinement.checking_inspect_spec',
        'checking-unit-spec': 'VerifiedDiff.Refinement.checking_unit_spec',
        'checking-outcome-spec': 'VerifiedDiff.Refinement.checking_outcome_spec',
        'checking-conclude-spec': 'VerifiedDiff.Refinement.checking_conclude_spec',
        'checking-validate-loop-aux': 'VerifiedDiff.Refinement.checking_validate_loop_aux',
        'checking-advance-loop-aux': 'VerifiedDiff.Refinement.checking_advance_loop_aux',
        'checking-advance-spec': 'VerifiedDiff.Refinement.checking_advance_spec',
        'checking-into-plan-spec': 'VerifiedDiff.Refinement.checking_into_plan_spec',
        'checking-advance-bounded': 'VerifiedDiff.checking_advance_bounded',
        'checking-partitions-equivalent': 'VerifiedDiff.checking_partitions_equivalent',
        'coordinator-spec-admit-ok-iff': 'VerifiedDiff.Spec.Coordinator.admit_ok_iff',
        'coordinator-spec-admit-valid': 'VerifiedDiff.Spec.Coordinator.admit_valid',
        'coordinator-spec-reserve-valid': 'VerifiedDiff.Spec.Coordinator.reserve_valid',
        'coordinator-spec-reserve-success': 'VerifiedDiff.Spec.Coordinator.reserve_success',
        'coordinator-spec-reserve-terminal': 'VerifiedDiff.Spec.Coordinator.reserve_terminal',
        'coordinator-spec-reserve-correlation': 'VerifiedDiff.Spec.Coordinator.reserve_correlation',
        'coordinator-spec-reserve-error': 'VerifiedDiff.Spec.Coordinator.reserve_error',
        'coordinator-spec-settle-valid': 'VerifiedDiff.Spec.Coordinator.settle_valid',
        'coordinator-spec-settle-charges': 'VerifiedDiff.Spec.Coordinator.settle_charges',
        'coordinator-spec-settle-error': 'VerifiedDiff.Spec.Coordinator.settle_error',
        'coordinator-spec-enter-success': 'VerifiedDiff.Spec.Coordinator.enter_success',
        'coordinator-spec-enter-wrong-phase': 'VerifiedDiff.Spec.Coordinator.enter_wrong_phase',
        'coordinator-spec-enter-blocked': 'VerifiedDiff.Spec.Coordinator.enter_blocked',
        'coordinator-spec-enter-correlation': 'VerifiedDiff.Spec.Coordinator.enter_correlation',
        'coordinator-spec-enter-error': 'VerifiedDiff.Spec.Coordinator.enter_error',
        'coordinator-spec-enter-valid': 'VerifiedDiff.Spec.Coordinator.enter_valid',
        'coordinator-spec-cleanup-success': 'VerifiedDiff.Spec.Coordinator.cleanup_success',
        'coordinator-spec-cleanup-idempotent': 'VerifiedDiff.Spec.Coordinator.cleanup_idempotent',
        'coordinator-spec-cleanup-terminal': 'VerifiedDiff.Spec.Coordinator.cleanup_terminal',
        'coordinator-spec-cleanup-error': 'VerifiedDiff.Spec.Coordinator.cleanup_error',
        'coordinator-spec-cleanup-valid': 'VerifiedDiff.Spec.Coordinator.cleanup_valid',
        'coordinator-spec-fail-latches': 'VerifiedDiff.Spec.Coordinator.fail_latches',
        'coordinator-spec-fail-idempotent': 'VerifiedDiff.Spec.Coordinator.fail_idempotent',
        'coordinator-spec-fail-rejects': 'VerifiedDiff.Spec.Coordinator.fail_rejects',
        'coordinator-spec-fail-blocked': 'VerifiedDiff.Spec.Coordinator.fail_blocked',
        'coordinator-spec-fail-blocks-reserve': 'VerifiedDiff.Spec.Coordinator.fail_blocks_reserve',
        'coordinator-spec-fail-error': 'VerifiedDiff.Spec.Coordinator.fail_error',
        'coordinator-spec-fail-valid': 'VerifiedDiff.Spec.Coordinator.fail_valid',
        'coordinator-spec-finish-success': 'VerifiedDiff.Spec.Coordinator.finish_success',
        'coordinator-spec-finish-error': 'VerifiedDiff.Spec.Coordinator.finish_error',
        'coordinator-spec-finish-valid': 'VerifiedDiff.Spec.Coordinator.finish_valid',
        'coordinator-spec-terminal-identity': 'VerifiedDiff.Spec.Coordinator.terminal_identity',
        'coordinator-spec-reserve-phase': 'VerifiedDiff.Spec.Coordinator.reserve_phase',
        'coordinator-spec-settle-phase': 'VerifiedDiff.Spec.Coordinator.settle_phase',
        'coordinator-spec-next-valid': 'VerifiedDiff.Spec.Coordinator.next_valid',
        'coordinator-spec-run-bounded': 'VerifiedDiff.Spec.Coordinator.run_bounded',
        'coordinator-spec-next-cleaning': 'VerifiedDiff.Spec.Coordinator.next_cleaning',
        'coordinator-spec-run-cleanup': 'VerifiedDiff.Spec.Coordinator.run_cleanup',
        'coordinator-spec-next-done': 'VerifiedDiff.Spec.Coordinator.next_done',
        'coordinator-spec-run-done': 'VerifiedDiff.Spec.Coordinator.run_done',
        'coordinator-spec-next-failed': 'VerifiedDiff.Spec.Coordinator.next_failed',
        'coordinator-spec-next-cleaning-phase': 'VerifiedDiff.Spec.Coordinator.next_cleaning_phase',
        'coordinator-spec-run-cleaning-phase': 'VerifiedDiff.Spec.Coordinator.run_cleaning_phase',
        'coordinator-spec-run-failed': 'VerifiedDiff.Spec.Coordinator.run_failed',
        'coordinator-phase-eq-spec': 'VerifiedDiff.Refinement.coordinator_phase_eq_spec',
        'coordinator-computation-phase-spec': 'VerifiedDiff.Refinement.coordinator_computation_phase_spec',
        'coordinator-correlated-spec': 'VerifiedDiff.Refinement.coordinator_correlated_spec',
        'coordinator-active-spec': 'VerifiedDiff.Refinement.coordinator_active_spec',
        'coordinator-admit-refines': 'VerifiedDiff.Refinement.coordinator_admit_refines',
        'coordinator-reserve-refines': 'VerifiedDiff.Refinement.coordinator_reserve_refines',
        'coordinator-settle-refines': 'VerifiedDiff.Refinement.coordinator_settle_refines',
        'coordinator-enter-refines': 'VerifiedDiff.Refinement.coordinator_enter_refines',
        'coordinator-enter-diffing-refines': 'VerifiedDiff.Refinement.coordinator_enter_diffing_refines',
        'coordinator-enter-checking-refines': 'VerifiedDiff.Refinement.coordinator_enter_checking_refines',
        'coordinator-enter-encoding-refines': 'VerifiedDiff.Refinement.coordinator_enter_encoding_refines',
        'coordinator-start-cleanup-refines': 'VerifiedDiff.Refinement.coordinator_start_cleanup_refines',
        'coordinator-fail-refines': 'VerifiedDiff.Refinement.coordinator_fail_refines',
        'coordinator-finish-refines': 'VerifiedDiff.Refinement.coordinator_finish_refines',
        'coordinator-snapshot-refines': 'VerifiedDiff.Refinement.coordinator_snapshot_refines',
        'coordinator-admit-success': 'VerifiedDiff.coordinator_admit_success',
        'coordinator-admit-rejects': 'VerifiedDiff.coordinator_admit_rejects',
        'coordinator-reserve-success': 'VerifiedDiff.coordinator_reserve_success',
        'coordinator-reserve-bounds': 'VerifiedDiff.coordinator_reserve_bounds',
        'coordinator-settle-charges': 'VerifiedDiff.coordinator_settle_charges',
        'coordinator-errors-atomic': 'VerifiedDiff.coordinator_errors_atomic',
    })
    if required.keys() - {e["obligation"] for e in entries}:
        raise RuntimeError("proof map lacks required obligations")
    if len(entries) != len(required) or any(required.get(e["obligation"]) != e["theorem"] for e in entries):
        raise RuntimeError("proof map does not name the reviewed theorem API")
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
    configuration()
    fresh()
    for path, text in modules(ROOT).items():
        if (ROOT / path).read_text() != text:
            raise RuntimeError(f"Lean fixture module is stale: {path}")
    # Do not allow a previously built project proof to stand in for rebuilding.
    for path in [ROOT / ".lake/build/lib/lean/VerifiedDiff", ROOT / ".lake/build/ir/VerifiedDiff"]:
        shutil.rmtree(path, ignore_errors=True)
    run(["lake", "build"])
    run(["lake", "env", "lean", "formal/VerifiedDiffAudit.lean"])
    coverage()


def tests():
    run(["cargo", "fmt", "--all", "--", "--check"], env=compiler_env(PINS["RUNTIME_RUST"]))
    # Run every test target, so a mutant's failures are all visible even when an
    # earlier target fails (the solver shares `same_kind` with the normalizer).
    run(["cargo", "test", "--workspace", "--locked", "--no-fail-fast", "--target", PINS["TARGET"],
         "--no-default-features"], env=compiler_env(PINS["RUNTIME_RUST"]))


def input_hashes():
    paths = [ROOT / name for name in ["Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "lean-toolchain",
             "lakefile.toml", "lake-manifest.json", "evidence/proof-map.json"]]
    for name in ["crates", "formal", "xtask", "tools", "conformance", ".cargo", "spec"]:
        paths.extend(p for p in (ROOT / name).rglob("*") if p.is_file() and "__pycache__" not in p.parts)
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(paths)}


def reviewed_hashes():
    return {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in REVIEWED}


def review_status():
    """Compare reviewed statements, definitions and gates with the recorded review."""
    if not REVIEW_PIN.is_file():
        return {"status": "pending", "record": None, "changed": sorted(REVIEWED)}
    pin = json.loads(REVIEW_PIN.read_text())
    try:
        milestone, record, pinned = pin["milestone"], pin["record"], dict(pin["files_sha256"])
    except (KeyError, TypeError) as e:
        raise RuntimeError(f"malformed review pin: {e}")
    if milestone != MILESTONE or record != REVIEW_RECORD:
        raise RuntimeError(f"review pin is for {milestone} ({record}), not {MILESTONE}")
    current = reviewed_hashes()
    changed = sorted(name for name in current.keys() | pinned.keys() if current.get(name) != pinned.get(name))
    return {"status": "stale" if changed else "current", "record": record, "changed": changed}


def evidence():
    before = input_hashes()
    review_status()  # Fail early on a malformed pin or a missing reviewed file.
    tests()
    verify()
    from mutations import run_mutations
    MUTATION_RECORDS.unlink(missing_ok=True)
    records = run_mutations(ROOT, MUTATION_LOGS, REVIEW_RECORD)
    if before != input_hashes():
        raise RuntimeError("proof inputs changed while producing evidence")
    review = review_status()
    fixtures = list(cases(ROOT))
    normalize_fixtures = list(normalize_cases(ROOT))
    vdp1_fixtures = list(vdp1_cases(ROOT))
    diff_fixtures = list(diff_cases(ROOT))
    rust_tests = sum(path.read_text().count("#[test]") for path in sorted((ROOT / "crates").rglob("*.rs")))
    cfg = {}
    for name, version in [("runtime", PINS["RUNTIME_RUST"]), ("extraction", PINS["EXTRACTION_RUST"])]:
        cfg[name] = {
            "compiler": capture(["rustc", "+" + version, "--version", "--verbose"]),
            "cfg": capture(["rustc", "+" + version, "--print", "cfg", "--target", PINS["TARGET"],
                            "-C", "overflow-checks=yes"]).splitlines()}
    report = {
        "schema": 3, "milestone": MILESTONE, "generated_utc": datetime.now(timezone.utc).isoformat(),
        "scope": SCOPE,
        "technical_gates": "passed", "independent_review": review,
        "milestone_closed": review["status"] == "current" and not PENDING_OBLIGATIONS,
        "pending_obligations": PENDING_OBLIGATIONS,
        "inputs_sha256": before, "pins": PINS, "effective_configuration": cfg,
        "features": [], "profile": "dev/test; explicit overflow checks enabled",
        "code_selection": "No cfg/cfg_attr/cfg! or build.rs or feature declarations in all five covered crates; reviewed inward path dependencies and one target. Verification-only root reaches actual dependency bodies in one model; dependency MIR is optimized. Native host dependencies are pinned separately; host allocation/orchestration and its unit-test cfg are not extracted.",
        "lean": capture(["lake", "env", "lean", "--version"]),
        "aeneas_binary_sha256": hashlib.sha256((TOOL / "bin/aeneas").read_bytes()).hexdigest(),
        "charon_binary_sha256": hashlib.sha256((TOOL / "charon/bin/charon").read_bytes()).hexdigest(),
        "llbc_sha256": hashlib.sha256((ROOT / ".work/vdiff_verify.llbc").read_bytes()).hexdigest(),
        "standard_models_sha256": {str(p.relative_to(TOOL)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted((TOOL / "backends/lean/Aeneas/Std").rglob("*.lean"))},
        "proof_map": json.loads((ROOT / "evidence/proof-map.json").read_text()),
        "fixtures": {"initialization_traces": len(list(initialization_cases(ROOT))),
                     "initialization_rust_instances": modules(ROOT)["formal/VerifiedDiff/InitializationFixtures.lean"].count("theorem rust_observes"),
                     "initialization_exhaustive_traces": 20412,
                     "sliced_traces": len(list(sliced_cases(ROOT))),
                     "sliced_rust_instances": modules(ROOT)["formal/VerifiedDiff/SlicedFixtures.lean"].count("theorem rust_"),
                     "sliced_exhaustive_binary_pairs": 65025,
                     "coordinator_traces": len(list(coordinator_cases(ROOT))),
                     "coordinator_rust_instances": modules(ROOT)["formal/VerifiedDiff/CoordinatorFixtures.lean"].count("_rust_admit"),
                     "fuel_traces": len(list(fuel_cases(ROOT))),
                     "fuel_rust_transition_instances": modules(ROOT)["formal/VerifiedDiff/FuelFixtures.lean"].count("_rust"),
                     "fuel_native_oracle_traces": 87846,
                     "shared_cases": len(fixtures), "rust_tests": rust_tests,
                     "lean_proofs": "outcomes plus valid-case admission/capacity",
                     "public_success_instances": sum(case[5] == "ok" for case in fixtures),
                     "normalize_cases": len(normalize_fixtures),
                     "normalize_public_success_instances": sum(
                         expected == "ok" and not any(big for _, _, big in spans)
                         for _, spans, expected, _ in normalize_fixtures),
                     "normalize_exhaustive_programs": "every span list of length at most 5 over three kinds and lengths 0..2 (66430 programs), against a run-length oracle and the M0 applier",
                     "vdp1_cases": len(vdp1_fixtures),
                     "vdp1_public_success_instances": modules(ROOT)["formal/VerifiedDiff/Vdp1PublicFixtures.lean"].count("theorem success"),
                     "vdp1_rust_partitions": "every fixture under chunk sizes 1, 2, 3, 7, 64 and whole, and every two-way split; application through apply_patch and chunked streaming compared with the M0 applier",
                     "diff_golden_scripts": len(diff_fixtures),
                     "diff_public_success_instances": modules(ROOT)["formal/VerifiedDiff/DiffPublicFixtures.lean"].count("theorem success"),
                     "plan_specification_cases": len(list(plan_cases(ROOT))),
                     "admission_cases": len(list(admission_cases(ROOT))),
                     "admission_rust_instances": modules(ROOT)["formal/VerifiedDiff/AdmissionFixtures.lean"].count("_rust :"),
                     "admission_native_arithmetic_cases": 17536,
                     "workspace_cases": len(list(workspace_cases(ROOT))),
                     "workspace_rust_instances": modules(ROOT)["formal/VerifiedDiff/WorkspaceFixtures.lean"].count("_rust :"),
                     "workspace_native_arithmetic_cases": 28992,
                     "native_workspace_checks": "admission before both reservations; each reservation fails independently; exact ABI byte budget; input-length binding; no buffer growth on reuse",
                     "encoding_storage_cases": len(list(encoding_cases(ROOT))),
                     "encoding_native_arithmetic_cases": 2700,
                     "encoding_spool_cases": len(list(encoding_cases(ROOT))),
                     "encoding_finalized_cases": len(list(finalized_cases(ROOT))),
                     "encoding_finalized_instances": modules(ROOT)["formal/VerifiedDiff/FinalizedFixtures.lean"].count("theorem finalized"),
                     "encoding_provider_boundaries": "exact source/target/payload call arguments and order; no calls on admission errors; panic at each digest call leaves zero header; both detached policy labels",
                     "encoding_spool_instances": modules(ROOT)["formal/VerifiedDiff/EncodingFixtures.lean"].count("theorem rust_staging"),
                     "encoding_wire_boundaries": "24 u64 byte/range cases; multiple INSERTs separated by KEEP, counts 256/257, header reuse and suffix preservation",
                     "plan_public_success_instances": modules(ROOT)["formal/VerifiedDiff/PlanPublicFixtures.lean"].count("theorem success"),
                     "plan_public_error_instances": modules(ROOT)["formal/VerifiedDiff/PlanPublicFixtures.lean"].count("theorem rejection"),
                     "plan_exhaustive_candidates": "184500 candidate/input triples against an independent one-symbol iterator oracle; all 65025 binary reference-diff pairs also pass validation",
                     "diff_exhaustive_pairs": "all 65025 pairs of binary sequences of length at most 7: canonical output, reconstruction through the M0 applier, and cost n + m - 2 * LCS against an exhaustive-subsequence oracle"},
        "mutations": records,
        "assumptions": ["Lean kernel and the allowed axioms propext, Classical.choice, Quot.sound",
            "Pinned Charon, its extraction rustc, and Aeneas faithfully translate the covered safe Rust",
            "Pinned Aeneas scalar, result, and slice models correspond to Rust standard-library behavior",
            "Runtime rustc/code generation and the target execute Rust as specified",
            "The supplied DigestProvider terminates normally and computes the chosen digest of exactly its input; VDP1 production use requires SHA-256"],
        "excluded": ["Myers and other diff engines (M2)", "codec/digest/cleanup scans and their coordinator-driven phases (M1e)",
            "native ABI/layout and allocator behavior (tested host boundary); job-wide snapshot/staging quotas",
            "SHA-256 provider and digest checks (host)",
            "filesystem publication", "budgeted/resumable kernel", "other target/build configurations"]}
    (ROOT / f"evidence/{MILESTONE.lower()}.json").write_text(json.dumps(report, indent=2) + "\n")
    MUTATION_RECORDS.write_text(json.dumps(records, indent=2) + "\n")
    print(f"{MILESTONE} technical evidence written; independent review {review['status']}.")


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
        MUTATION_RECORDS.unlink(missing_ok=True)
        records = run_mutations(ROOT, MUTATION_LOGS, REVIEW_RECORD)
        MUTATION_RECORDS.write_text(json.dumps(records, indent=2) + "\n")
    elif command == "evidence":
        evidence()
    elif command == "review-status":
        review = review_status()
        print(json.dumps(review, indent=2))
        if review["status"] != "current":
            raise RuntimeError(f"independent review is {review['status']}")
    elif command == "review-pin":
        # Run by the independent reviewer after reviewing the REVIEWED files.
        if not (ROOT / REVIEW_RECORD).is_file():
            raise RuntimeError(f"missing review record {REVIEW_RECORD}")
        REVIEW_PIN.write_text(json.dumps({"milestone": MILESTONE, "record": REVIEW_RECORD,
                                          "files_sha256": reviewed_hashes()}, indent=2) + "\n")
    else:
        raise RuntimeError("usage: cargo xtask extract|verify|test|mutations|evidence|review-status|review-pin")


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, subprocess.CalledProcessError, OSError, ValueError) as e:
        print(f"gate failed: {e}", file=sys.stderr)
        sys.exit(1)
