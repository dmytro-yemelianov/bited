"""Exercise proof/gate failures in disposable copies, never the working sources."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


# The pinned target, read from the same file verify.py reads.
TARGET = next(line.split("=", 1)[1] for line in (Path(__file__).resolve().parent / "toolchain.env").read_text().splitlines() if line.startswith("TARGET="))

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


def extraction_boundary_mutations(dest, command):
    """M1e architecture checks, independent of the later kernel implementation."""
    check = ["python3", "-c", "import sys; sys.path.insert(0,'tools'); import verify; verify.configuration()"]
    command("boundary-control", check, True)
    cases = [
        ("boundary-checker-engine", "crates/vdiff-check/Cargo.toml",
         '\nvdiff-engine = { path = "../vdiff-engine" }\n', "covered crate dependency boundary changed"),
        ("boundary-kernel-engine", "crates/vdiff-kernel/Cargo.toml",
         '\nvdiff-engine = { path = "../vdiff-engine" }\n', "covered crate dependency boundary changed"),
        ("boundary-kernel-host", "crates/vdiff-kernel/Cargo.toml",
         '\nvdiff-host = { path = "../vdiff-host" }\n', "covered crate dependency boundary changed"),
        ("boundary-host-features", "crates/vdiff-host/Cargo.toml",
         '\n[features]\nalternate = []\n', "new build configuration"),
        ("boundary-engine-cfg", "crates/vdiff-engine/src/lib.rs",
         '\n#[cfg(target_pointer_width = "64")]\npub fn selected() {}\n', "conditional covered code"),
        ("boundary-root-features", "crates/vdiff-verify/Cargo.toml",
         '\n[features]\nalternate = []\n', "new build configuration"),
    ]
    for name, relative, addition, marker in cases:
        path = dest / relative
        original = path.read_text()
        path.write_text(original + addition)
        command(name, check, False, marker)
        path.write_text(original)
    build = dest / "crates/vdiff-verify/build.rs"
    if build.exists():
        raise RuntimeError("verification root unexpectedly has a build script")
    build.write_text("fn main() {}\n")
    command("boundary-root-build", check, False, "new build configuration")
    build.unlink()
    root = dest / "crates/vdiff-verify/src/lib.rs"
    original = root.read_text()
    anchor = "        vdiff_check::vdp1::written(a)"
    if original.count(anchor) != 1:
        raise RuntimeError("mutation anchor boundary-missing-root is ambiguous or missing")
    root.write_text(original.replace(anchor, "        let _ = a;\n        0"))
    # Both extractors succeed, but Aeneas drops the unreferenced dependency leaf.
    command("boundary-missing-root", ["python3", "tools/verify.py", "extract"], False,
            "extracted model must define exactly once: VerifiedDiffRust.vdiff_check.vdp1.written")
    root.write_text(original)
    command("boundary-restore-extract", ["python3", "tools/verify.py", "extract"], True)
    command("boundary-restored-control", check, True)


def admission_mutations(dest, command):
    """Cell admission: inclusive quota, exact error/count, nonvacuous success."""
    rust = dest / "crates/vdiff-kernel/src/admission.rs"
    original = rust.read_text()
    command("admission-control-proof", ["lake", "build", "VerifiedDiff.Contract",
                                        "VerifiedDiff.AdmissionFixtures"], True)
    command("admission-control-tests", ["python3", "tools/verify.py", "test"], True)
    cases = [
        ("admission-quota-equality", "if count > max_cells {", "if count >= max_cells {"),
        ("admission-quota-error", "return Err(WorkspaceError::CellLimit);",
         "return Err(WorkspaceError::SizeOverflow);"),
        ("admission-reported-count", "    Ok(count)", "    Ok(rows)"),
    ]
    try:
        for name, old, new in cases:
            if original.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            rust.write_text(original.replace(old, new))
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.Admission"], False,
                    ("unsolved goals", "omega could not prove", "scalar_tac failed"))
            command(name + "-tests", ["python3", "tools/verify.py", "test"], False,
                    "panicked at crates/vdiff-kernel/tests/admission.rs")
    finally:
        rust.write_text(original)
    command("admission-restore-extract", ["python3", "tools/verify.py", "extract"], True)
    command("admission-restore-proof", ["lake", "build", "VerifiedDiff.Contract",
                                        "VerifiedDiff.AdmissionFixtures"], True)
    command("admission-restore-tests", ["python3", "tools/verify.py", "test"], True)
    public = dest / "formal/VerifiedDiff/Public.lean"
    original_public = public.read_text()
    anchor = "theorem reference_cells_success (n m limit : Usize)"
    if original_public.count(anchor) != 1:
        raise RuntimeError("mutation anchor admission-weakened-statement is ambiguous or missing")
    try:
        public.write_text(original_public.replace(anchor, anchor + " (vacuous : False)"))
        command("admission-weakened-statement", ["lake", "build", "VerifiedDiff.Contract"], False,
                "error: formal/VerifiedDiff/Contract.lean:")
    finally:
        public.write_text(original_public)
    command("admission-restore-statement", ["lake", "build", "VerifiedDiff.Contract"], True)


def workspace_mutations(dest, command):
    """Proved storage arithmetic and separately tested native orchestration."""
    rust = dest / "crates/vdiff-kernel/src/workspace.rs"
    original = rust.read_text()
    command("workspace-control-proof", ["lake", "build", "VerifiedDiff.Contract",
                                        "VerifiedDiff.WorkspaceFixtures"], True)
    command("workspace-control-tests", ["python3", "tools/verify.py", "test"], True)
    cases = [
        ("workspace-byte-multiply", "let bytes = count * size;", "let bytes = count + size;"),
        ("workspace-allocation-equality", "if bytes > allocation_max {", "if bytes >= allocation_max {"),
        ("workspace-byte-quota", "if bytes > limits.bytes {", "if bytes >= limits.bytes {"),
        ("workspace-reported-total", "        bytes,", "        bytes: table_bytes,"),
    ]
    try:
        for name, old, new in cases:
            if original.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            rust.write_text(original.replace(old, new))
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.Workspace"], False,
                    ("unsolved goals", "omega could not prove", "scalar_tac failed"))
            command(name + "-tests", ["python3", "tools/verify.py", "test"], False,
                    "panicked at crates/vdiff-kernel/tests/workspace.rs")
    finally:
        rust.write_text(original)
    command("workspace-restore-extract", ["python3", "tools/verify.py", "extract"], True)
    command("workspace-restore-proof", ["lake", "build", "VerifiedDiff.Contract",
                                        "VerifiedDiff.WorkspaceFixtures"], True)
    command("workspace-restore-tests", ["python3", "tools/verify.py", "test"], True)
    public = dest / "formal/VerifiedDiff/Public.lean"
    original_public = public.read_text()
    anchor = "theorem reference_storage_success (n m : Usize)"
    if original_public.count(anchor) != 1:
        raise RuntimeError("mutation anchor workspace-weakened-statement is ambiguous or missing")
    try:
        public.write_text(original_public.replace(anchor, anchor + " (vacuous : False)"))
        command("workspace-weakened-statement", ["lake", "build", "VerifiedDiff.Contract"], False,
                "error: formal/VerifiedDiff/Contract.lean:")
    finally:
        public.write_text(original_public)
    command("workspace-restore-statement", ["lake", "build", "VerifiedDiff.Contract"], True)

    host = dest / "crates/vdiff-host/src/lib.rs"
    original_host = host.read_text()
    native_cases = [("workspace-host-admission", "reference_storage(n, m, native_layout(), limits)",
                     "reference_storage(n, m, native_layout(), WorkspaceLimits { cells: usize::MAX, spans: usize::MAX, bytes: usize::MAX })")]
    for buffer, field in [("table", "cells"), ("spans", "spans")]:
        old = f".reserve(&mut {buffer}, storage.{field})\n            .map_err(|_| WorkspaceFailure::Allocation)?;"
        new = f".reserve(&mut {buffer}, storage.{field})\n            .unwrap_or(());"
        native_cases.append(("workspace-host-" + buffer + "-failure", old, new))
    try:
        for name, old, new in native_cases:
            if original_host.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            host.write_text(original_host.replace(old, new))
            command(name + "-format", ["cargo", "fmt", "--all"], True)
            command(name + "-tests", ["python3", "tools/verify.py", "test"], False,
                    "panicked at crates/vdiff-host/src/lib.rs")
    finally:
        host.write_text(original_host)
    command("workspace-host-restored-tests", ["python3", "tools/verify.py", "test"], True)


def sliced_mutations(dest, command):
    """Cell/trace units, exact charging, binding, terminal state and output visibility."""
    rust = dest / "crates/vdiff-engine/src/sliced.rs"
    original = rust.read_text()
    command("sliced-control-proof", ["lake", "build", "VerifiedDiff.Contract", "VerifiedDiff.SlicedFixtures"], True)
    command("sliced-control-tests", ["python3", "tools/verify.py", "test"], True)
    cases = [
        ("sliced-workspace-equality", "if table.len() < size {", "if table.len() <= size {"),
        ("sliced-input-binding", "        source,\n        target,\n        table,", "        source: target,\n        target: source,\n        table,"),
        ("sliced-column-boundary", "if cursor.j > 0 {", "if cursor.j > 1 {"),
        ("sliced-phase-transition", "cursor.filling = false;", "cursor.filling = true;"),
        ("sliced-error-latch", "Err(_) => cursor.failed = true,", "Err(_) => cursor.failed = false,"),
        ("sliced-work-charge", "let mut used = 0;", "let mut used = 1;"),
        ("sliced-grant-equality", "while used < grant {", "while used <= grant {"),
        ("sliced-terminal", "cursor.failed || (!cursor.filling", "cursor.failed && (!cursor.filling"),
        ("sliced-failed-output", "if !cursor.failed && terminal", "if cursor.failed || terminal"),
    ]
    try:
        for name, old, new in cases:
            # The binding anchor also occurs in destructuring/reconstruction;
            # deliberately alter only construction, before the first helper.
            if name == "sliced-input-binding":
                changed = original.replace(old, new, 1)
                if changed == original:
                    raise RuntimeError(f"mutation anchor {name} is missing")
            else:
                if original.count(old) != 1:
                    raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
                changed = original.replace(old, new)
            rust.write_text(changed)
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.SlicedDiff"], False,
                    ("unsolved goals", "omega could not prove", "scalar_tac failed"))
            command(name + "-tests", ["cargo", "test", "--locked", "--target", TARGET,
                    "-p", "vdiff-engine", "--test", "sliced", "shared_sliced_traces"], False,
                    "panicked at crates/vdiff-engine/")
    finally:
        rust.write_text(original)
    command("sliced-restore-extract", ["python3", "tools/verify.py", "extract"], True)
    command("sliced-restore-proof", ["lake", "build", "VerifiedDiff.Contract", "VerifiedDiff.SlicedFixtures"], True)
    command("sliced-restore-tests", ["python3", "tools/verify.py", "test"], True)
    public = dest / "formal/VerifiedDiff/Public.lean"
    original_public = public.read_text()
    anchor = "theorem sliced_run_complete (s : sliced.Session)"
    if original_public.count(anchor) != 1:
        raise RuntimeError("mutation anchor sliced-weakened-statement is ambiguous or missing")
    try:
        public.write_text(original_public.replace(anchor, anchor + " (vacuous : False)"))
        command("sliced-weakened-statement", ["lake", "build", "VerifiedDiff.Contract"], False,
                "error: formal/VerifiedDiff/Contract.lean:")
    finally:
        public.write_text(original_public)
    command("sliced-restore-statement", ["lake", "build", "VerifiedDiff.Contract"], True)


def initialization_host_cases():
    """Native buffer/admission/readiness/cleanup/settlement guards."""
    return [
        ("initialization-host-admission", "reference_storage(n, m, native_layout(), limits)",
         "reference_storage(n, m, native_layout(), WorkspaceLimits { cells: usize::MAX, spans: usize::MAX, bytes: usize::MAX })"),
        ("initialization-host-cell-capacity",
         "if self.table.len() >= self.cells_limit || self.table.len() >= self.table.capacity() {",
         "if self.table.len() >= self.cells_limit {"),
        ("initialization-host-span-capacity",
         "if self.spans.len() >= self.spans_limit || self.spans.len() >= self.spans.capacity() {",
         "if self.spans.len() >= self.spans_limit {"),
        ("initialization-host-readiness",
         "            || self.table.len() != self.storage.cells\n            || self.spans.len() != self.storage.spans",
         "            || self.table.len() > self.storage.cells\n            || self.spans.len() > self.storage.spans"),
        ("initialization-host-cleanup",
         "    if fuel::snapshot(ledger).cleaning {\n        return Err(WorkspaceFailure::CleanupPhase);\n    }\n",
         ""),
        ("initialization-host-settlement", "fuel::settle(ledger, report.work_used)",
         "fuel::settle(ledger, 0)"),
    ]


def initialization_kernel_cases():
    """One-element preparation units: constructor counts, cell/span boundary,
    both failure latches, outcome, charging, grant bounds and terminal state."""
    return [
        ("initialization-constructor",
         "    Initialization {\n        cells,\n        spans,\n        failed: false,\n    }",
         "    Initialization {\n        cells: spans,\n        spans: cells,\n        failed: false,\n    }"),
        # The cell/span boundary moves one slot early: with exactly one cell
        # left the mutated driver pushes a span. Only the condition value
        # changes, so the refinement fails a semantic goal instead of the
        # extracted call shape.
        ("initialization-phase-order", "    if state.cells > 0 {",
         "    if state.cells > 1 {"),
        ("initialization-cell-latch",
         "        } else {\n            state.failed = true;\n        }\n    } else if sink.push_span() {",
         "        } else {\n            state.failed = false;\n        }\n    } else if sink.push_span() {"),
        ("initialization-span-latch",
         "    } else {\n        state.failed = true;\n    }\n}",
         "    } else {\n        state.failed = false;\n    }\n}"),
        ("initialization-outcome", "    if state.failed {\n        InitOutcome::Failed",
         "    if false {\n        InitOutcome::Failed"),
        ("initialization-work-charge", "    let mut used = 0;", "    let mut used = 1;"),
        ("initialization-grant-equality", "    while used < grant {", "    while used <= grant {"),
        # Terminal detection moves one span early: the extracted branch
        # structure is unchanged, so the refinement fails a semantic goal
        # (scalar_tac) instead of the proof script's shape.
        ("initialization-terminal",
         "    state.failed || (state.cells == 0 && state.spans == 0)",
         "    state.failed || (state.cells == 0 && state.spans == 1)"),
    ]


def initialization_mutations(dest, command):
    """One-element preparation units, exact charging, failure latching, terminal
    state, and native buffer/admission/readiness/cleanup/settlement guards."""
    rust = dest / "crates/vdiff-kernel/src/initialization.rs"
    original = rust.read_text()
    command("initialization-control-proof", ["lake", "build", "VerifiedDiff.Contract",
                                             "VerifiedDiff.InitializationFixtures"], True)
    command("initialization-control-tests", ["python3", "tools/verify.py", "test"], True)
    cases = initialization_kernel_cases()
    try:
        for name, old, new in cases:
            if original.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            rust.write_text(original.replace(old, new))
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.Initialization"], False,
                    ("unsolved goals", "omega could not prove", "scalar_tac failed"))
            # Filtered to the shared traces: a latch mutant must not run the
            # MAX terminal stress test, which could loop for usize::MAX work.
            # A mutant may panic in the shared test file (relative path) or
            # inside the kernel source (absolute path, shown as $DISPOSABLE by
            # the runners); accept either native rejection.
            command(name + "-tests", ["cargo", "test", "--locked", "--target", TARGET,
                    "-p", "vdiff-kernel", "--test", "initialization", "shared_initialization_traces"], False,
                    ("panicked at crates/vdiff-kernel/", "panicked at $DISPOSABLE/crates/vdiff-kernel/"))
    finally:
        rust.write_text(original)
    command("initialization-restore-extract", ["python3", "tools/verify.py", "extract"], True)
    command("initialization-restore-proof", ["lake", "build", "VerifiedDiff.Contract",
                                             "VerifiedDiff.InitializationFixtures"], True)
    command("initialization-restore-tests", ["python3", "tools/verify.py", "test"], True)
    public = dest / "formal/VerifiedDiff/Public.lean"
    original_public = public.read_text()
    anchor = "theorem initialization_start_success {S Storage : Type}"
    if original_public.count(anchor) != 1:
        raise RuntimeError("mutation anchor initialization-weakened-statement is ambiguous or missing")
    try:
        public.write_text(original_public.replace(anchor, anchor + " (vacuous : False)"))
        command("initialization-weakened-statement", ["lake", "build", "VerifiedDiff.Contract"], False,
                "error: formal/VerifiedDiff/Contract.lean:")
    finally:
        public.write_text(original_public)
    command("initialization-restore-statement", ["lake", "build", "VerifiedDiff.Contract"], True)

    host = dest / "crates/vdiff-host/src/lib.rs"
    original_host = host.read_text()
    native_cases = initialization_host_cases()
    try:
        for name, old, new in native_cases:
            if original_host.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            host.write_text(original_host.replace(old, new))
            command(name + "-format", ["cargo", "fmt", "--all"], True)
            command(name + "-tests", ["python3", "tools/verify.py", "test"], False,
                    "panicked at crates/vdiff-host/src/lib.rs")
    finally:
        host.write_text(original_host)
    command("initialization-host-restored-tests", ["python3", "tools/verify.py", "test"], True)


def coordinator_kernel_cases():
    """Job correlation, phase order, reservation blocking, terminal dispatch,
    conservative fault latching, cleanup phase and finish. Each mutant keeps the
    extracted branch structure (same conditions, same calls), changing only an
    error value or an assigned phase, so a failure is a semantic goal rather
    than a proof-shape mismatch."""
    return [
        # Correlation must check the generation as well as the job and request.
        ("coordinator-correlation-generation",
         "c.job.request == who.request && c.job.generation == who.generation",
         "c.job.request == who.request"),
        ("coordinator-settle-correlation-terminal",
         "    if !correlated(c, who) {\n        return Err(CoordinatorError::Correlation);\n    }\n    match fuel::settle",
         "    if !correlated(c, who) {\n        return Err(CoordinatorError::Terminal);\n    }\n    match fuel::settle"),
        ("coordinator-admit-phase", "            phase: Phase::Preparing,", "            phase: Phase::Diffing,"),
        ("coordinator-reserve-terminal-error",
         "    if phase_eq(c.phase, Phase::Done) || phase_eq(c.phase, Phase::Failed) {\n        return Err(CoordinatorError::Terminal);",
         "    if phase_eq(c.phase, Phase::Done) || phase_eq(c.phase, Phase::Failed) {\n        return Err(CoordinatorError::Phase);"),
        ("coordinator-enter-active-error",
         "        return Err(CoordinatorError::Fuel(FuelError::ActiveGrant));\n    }\n    c.phase = dst;",
         "        return Err(CoordinatorError::Phase);\n    }\n    c.phase = dst;"),
        ("coordinator-fail-latch", "    c.phase = Phase::Failed;", "    c.phase = Phase::Preparing;"),
        ("coordinator-finish-error",
         "    if !phase_eq(c.phase, Phase::Cleaning) {\n        return Err(CoordinatorError::Phase);",
         "    if !phase_eq(c.phase, Phase::Cleaning) {\n        return Err(CoordinatorError::Terminal);"),
        ("coordinator-cleanup-phase", "            c.phase = Phase::Cleaning;", "            c.phase = Phase::Preparing;"),
    ]

def coordinator_mutations(dest, command):
    """Each kernel mutant must extract, fail its refinement with a semantic goal and
    fail the shared coordinator traces natively; a weakened public claim must fail
    the Contract binding; the restored tree must pass again."""
    rust = dest / "crates/vdiff-kernel/src/coordinator.rs"
    original = rust.read_text()
    command("coordinator-control-proof", ["lake", "build", "VerifiedDiff.Contract",
                                          "VerifiedDiff.CoordinatorFixtures"], True)
    command("coordinator-control-tests", ["cargo", "test", "--locked", "--target", TARGET,
            "-p", "vdiff-kernel", "--test", "coordinator", "shared_coordinator_traces"], True)
    cases = coordinator_kernel_cases()
    try:
        for name, old, new in cases:
            if original.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            rust.write_text(original.replace(old, new))
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.Coordinator"], False,
                    ("unsolved goals", "omega could not prove", "scalar_tac failed"))
            command(name + "-tests", ["cargo", "test", "--locked", "--target", TARGET,
                    "-p", "vdiff-kernel", "--test", "coordinator", "shared_coordinator_traces"], False,
                    ("panicked at crates/vdiff-kernel/", "panicked at $DISPOSABLE/crates/vdiff-kernel/"))
    finally:
        rust.write_text(original)
    command("coordinator-restore-extract", ["python3", "tools/verify.py", "extract"], True)
    command("coordinator-restore-proof", ["lake", "build", "VerifiedDiff.Contract",
                                          "VerifiedDiff.CoordinatorFixtures"], True)
    command("coordinator-restore-tests", ["cargo", "test", "--locked", "--target", TARGET,
            "-p", "vdiff-kernel", "--test", "coordinator", "shared_coordinator_traces"], True)
    public = dest / "formal/VerifiedDiff/Public.lean"
    original_public = public.read_text()
    anchor = "theorem coordinator_settle_charges (c : vdiff_kernel.coordinator.Coordinator)"
    if original_public.count(anchor) != 1:
        raise RuntimeError("mutation anchor coordinator-weakened-statement is ambiguous or missing")
    try:
        public.write_text(original_public.replace(anchor, anchor + " (vacuous : False)"))
        command("coordinator-weakened-statement", ["lake", "build", "VerifiedDiff.Contract"], False,
                "error: formal/VerifiedDiff/Contract.lean:")
    finally:
        public.write_text(original_public)
    command("coordinator-restore-statement", ["lake", "build", "VerifiedDiff.Contract"], True)


def checking_kernel_cases():
    """Bounded strict checking: session start, span inspection, KEEP byte mode, the
    completed-span cursor, coverage errors, unit charging and conclusion. Each mutant
    keeps the extracted branch structure and changes an error value, a constant or an
    assigned field, so a failure is a semantic goal rather than a proof-shape mismatch."""
    return [
        ("checking-start-index", "            index: 0,", "            index: 1,"),
        ("checking-inspect-zero-error",
         "        c.error = Some(PlanError::ZeroLength);",
         "        c.error = Some(PlanError::AdjacentKind);"),
        ("checking-inspect-delete-previous",
         "            c.previous = Some(Kind::Delete);",
         "            c.previous = Some(Kind::Insert);"),
        ("checking-inspect-keep-offset",
         "            c.comparing = true;\n            c.offset = 0;",
         "            c.comparing = true;\n            c.offset = 1;"),
        ("checking-compare-error",
         "        c.error = Some(PlanError::UnequalKeep);",
         "        c.error = Some(PlanError::SourceRemainder);"),
        ("checking-compare-completed-previous",
         "        c.previous = Some(Kind::Keep);",
         "        c.previous = Some(Kind::Delete);"),
        ("checking-finish-error",
         "    if c.s != source.len() {\n        c.error = Some(PlanError::SourceRemainder);",
         "    if c.s != source.len() {\n        c.error = Some(PlanError::TargetRemainder);"),
        ("checking-outcome-complete", "                PlanOutcome::Complete", "                PlanOutcome::Yield"),
        ("checking-conclude-error", "        Some(e) => Err(e),", "        Some(_) => Err(PlanError::ZeroLength),"),
    ]


def checking_mutations(dest, command):
    """Each kernel-facing checker mutant must extract, fail its refinement with a semantic
    goal and fail the native checker tests; the restored tree must pass again."""
    rust = dest / "crates/vdiff-check/src/plan.rs"
    original = rust.read_text()
    command("checking-control-proof", ["lake", "build", "VerifiedDiff.Contract",
                                       "VerifiedDiff.Public"], True)
    command("checking-control-tests", ["cargo", "test", "--locked", "--target", TARGET,
            "-p", "vdiff-check", "--test", "plan"], True)
    cases = checking_kernel_cases()
    try:
        for name, old, new in cases:
            if original.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            rust.write_text(original.replace(old, new))
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.Checking"], False,
                    ("unsolved goals", "omega could not prove", "scalar_tac failed"))
            command(name + "-tests", ["cargo", "test", "--locked", "--target", TARGET,
                    "-p", "vdiff-check", "--test", "plan"], False,
                    ("panicked at crates/vdiff-check/", "panicked at $DISPOSABLE/crates/vdiff-check/"))
    finally:
        rust.write_text(original)
    command("checking-restore-extract", ["python3", "tools/verify.py", "extract"], True)
    command("checking-restore-proof", ["lake", "build", "VerifiedDiff.Contract",
                                       "VerifiedDiff.Public"], True)
    command("checking-restore-tests", ["cargo", "test", "--locked", "--target", TARGET,
            "-p", "vdiff-check", "--test", "plan"], True)


def checking_host_cases():
    """Native checking-phase mutants: settlement must charge the work actually used,
    the checking phase must be entered and guarded, and each must fail the host tests."""
    return [
        ("host-checking-settle",
         "        // Settlement precedes observing the outcome, as in the DP phase.\n"
         "        match coordinator::settle(self.coordinator, self.job, report.work_used) {",
         "        // Settlement precedes observing the outcome, as in the DP phase.\n"
         "        match coordinator::settle(self.coordinator, self.job, 0) {"),
        ("host-checking-guard",
         "        if !matches!(self.snapshot().phase, Phase::Checking) {",
         "        if false {"),
        ("host-checking-entry",
         "        coordinator::enter_checking(self.coordinator, self.job)\n"
         "            .map_err(WorkspaceFailure::Coordinator)?;",
         "        Ok::<(), CoordinatorError>(())\n"
         "            .map_err(WorkspaceFailure::Coordinator)?;"),
    ]


def checking_host_mutations(dest, command):
    """Checking-phase orchestration is native host code: each mutant must fail the
    host tests with a panic in the host crate, and the restored tree must pass."""
    host = dest / "crates/vdiff-host/src/lib.rs"
    original = host.read_text()
    test_command = ["cargo", "test", "--locked", "--target", TARGET,
                    "-p", "vdiff-host"]
    command("host-checking-control-tests", test_command, True)
    try:
        for name, old, new in checking_host_cases():
            if original.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            host.write_text(original.replace(old, new))
            command(name + "-tests", test_command, False,
                    ("panicked at crates/vdiff-host/src/lib.rs",
                     "panicked at $DISPOSABLE/crates/vdiff-host/src/lib.rs"))
    finally:
        host.write_text(original)
    command("host-checking-restored-tests", test_command, True)


def fuel_mutations(dest, command):
    """Cumulative fuel, useful grants, protected cleanup and single settlement."""
    rust = dest / "crates/vdiff-kernel/src/fuel.rs"
    original = rust.read_text()
    command("fuel-control-proof", ["lake", "build", "VerifiedDiff.Contract",
                                  "VerifiedDiff.FuelFixtures"], True)
    command("fuel-control-tests", ["python3", "tools/verify.py", "test"], True)
    cases = [
        ("fuel-cleanup-admission", "computation: total - cleanup,", "computation: total,"),
        ("fuel-cleanup-isolation", "if ledger.cleaning {\n        ledger.cleanup\n",
         "if ledger.cleaning {\n        ledger.computation\n"),
        ("fuel-grant-cap", "if requested < remaining {", "if requested > remaining {"),
        ("fuel-actual-charge", "ledger.computation -= used;", "ledger.computation -= ledger.grant;"),
        ("fuel-duplicate-reserve", "if ledger.active {\n        return Err(FuelError::ActiveGrant);\n    }\n    if minimum",
         "if false {\n        return Err(FuelError::ActiveGrant);\n    }\n    if minimum"),
        ("fuel-minimum-equality", "if remaining < minimum {", "if remaining <= minimum {"),
        ("fuel-report-equality", "if used > ledger.grant {", "if used >= ledger.grant {"),
        ("fuel-cleanup-transition", "ledger.cleaning = true;", "ledger.cleaning = false;"),
        ("fuel-release-grant", "ledger.active = false;", "ledger.active = true;"),
    ]
    try:
        for name, old, new in cases:
            if original.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            rust.write_text(original.replace(old, new))
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.Fuel"], False,
                    ("unsolved goals", "omega could not prove", "scalar_tac failed"))
            command(name + "-tests", ["python3", "tools/verify.py", "test"], False,
                    "panicked at crates/vdiff-kernel/tests/fuel.rs")
    finally:
        rust.write_text(original)
    command("fuel-restore-extract", ["python3", "tools/verify.py", "extract"], True)
    command("fuel-restore-proof", ["lake", "build", "VerifiedDiff.Contract", "VerifiedDiff.FuelFixtures"], True)
    command("fuel-restore-tests", ["python3", "tools/verify.py", "test"], True)
    public = dest / "formal/VerifiedDiff/Public.lean"
    original_public = public.read_text()
    anchor = "theorem fuel_reserve_success (s : vdiff_kernel.fuel.Ledger)"
    if original_public.count(anchor) != 1:
        raise RuntimeError("mutation anchor fuel-weakened-statement is ambiguous or missing")
    try:
        public.write_text(original_public.replace(anchor, anchor + " (vacuous : False)"))
        command("fuel-weakened-statement", ["lake", "build", "VerifiedDiff.Contract"], False,
                "error: formal/VerifiedDiff/Contract.lean:")
    finally:
        public.write_text(original_public)
    command("fuel-restore-statement", ["lake", "build", "VerifiedDiff.Contract"], True)


def plan_spec_mutations(dest, command):
    """M1d foundation only: semantic rejection, concrete witness, restored control.
    No Rust correspondence claim is made by these specification mutations."""
    spec = dest / "formal/VerifiedDiff/Spec/Plan.lean"
    original = spec.read_text()
    cases = [
        ("plan-insert-overrun", "| .insert =>\n          if b.length < s.count then",
         "| .insert =>\n          if False then",
         "Plan.check ([] : List Nat) [1] [⟨.insert, 2⟩]",
         ".ok ()", ".error .targetOverrun"),
        ("plan-keep-comparison", "else if a.take s.count ≠ b.take s.count then",
         "else if False then",
         "Plan.check ([1] : List Nat) [2] [⟨.keep, 1⟩]",
         ".ok ()", ".error .unequalKeep"),
        ("plan-source-remainder", "if a ≠ [] then .error .sourceRemainder",
         "if False then .error .sourceRemainder",
         "Plan.check ([1] : List Nat) [] []",
         ".ok ()", ".error .sourceRemainder"),
        ("plan-literal-cursor", "| b, ⟨.keep, n⟩ :: rest => literals (b.drop n) rest",
         "| b, ⟨.keep, _⟩ :: rest => literals b rest",
         "Plan.literals ([1, 2] : List Nat) [⟨.keep, 1⟩, ⟨.insert, 1⟩]",
         "[1]", "[2]"),
        ("plan-payload-digest", "digest a, digest b, digest payload",
         "digest a, digest b, digest lits",
         "(Plan.lower (fun bs => List.replicate 32 bs.length) [] [7] [⟨.insert, 1⟩]).header.payloadDigest",
         "List.replicate 32 1", "List.replicate 32 10"),
    ]
    (dest / ".work").mkdir(exist_ok=True)
    witness = dest / ".work/PlanWitness.lean"
    try:
        for name, old, new, expr, mutated, control in cases:
            if original.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            spec.write_text(original.replace(old, new))
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Proofs.Plan"], False,
                    ("unsolved goals", "omega could not prove"))
            witness.write_text("import VerifiedDiff.Spec.Plan\nopen VerifiedDiff.Spec\n"
                               f"example : {expr} = {mutated} := by decide\n")
            command(name + "-witness", ["lake", "env", "lean", ".work/PlanWitness.lean"], True)
            spec.write_text(original)
            command(name + "-restore", ["lake", "build", "VerifiedDiff.Proofs.Plan"], True)
            witness.write_text("import VerifiedDiff.Spec.Plan\nopen VerifiedDiff.Spec\n"
                               f"example : {expr} = {control} := by decide\n")
            command(name + "-control", ["lake", "env", "lean", ".work/PlanWitness.lean"], True)
    finally:
        spec.write_text(original)


def plan_rust_mutations(dest, command):
    """Extract each checker mutant, require a semantic proof failure, and run
    every Rust suite so solver failures cannot hide plan fixture failures."""
    rust = dest / "crates/vdiff-check/src/plan.rs"
    original = rust.read_text()
    cases = [
        ("plan-rust-byte-comparison", "if source[c.s + c.offset] != target[c.t + c.offset] {",
         "if source[c.s + c.offset] == target[c.t + c.offset] {"),
        ("plan-rust-zero-length", "if span.len == 0 {", "if span.len == usize::MAX {"),
        ("plan-rust-insert-bound", "Kind::Insert => {\n            if span.len > target.len() - c.t {",
         "Kind::Insert => {\n            if span.len >= target.len() - c.t {"),
        ("plan-rust-source-remainder", "if c.s != source.len() {", "if c.s > source.len() {"),
        ("plan-rust-adjacency", "if same_kind(kind, span.kind) {", "if !same_kind(kind, span.kind) {"),
        ("plan-rust-target-binding", "None => Ok(ValidatedPlan {\n            source,\n            target,",
         "None => Ok(ValidatedPlan {\n            source,\n            target: source,"),
        ("plan-rust-policy-binding", "            spans,\n            policy,\n        })",
         "            spans,\n            policy: PolicyId::Unspecified,\n        })"),
        ("plan-rust-always-error", "    match cursor.error {\n        Some(e) => Err(e),",
         "    if source.len() == source.len() {\n        return Err(PlanError::ZeroLength);\n    }\n"
         "    match cursor.error {\n        Some(e) => Err(e),"),
    ]
    try:
        for name, old, new in cases:
            if original.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            rust.write_text(original.replace(old, new))
            command(name + "-format", ["cargo", "fmt", "--all"], True)
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            # The checker units are proved in Refinement.Checking; Refinement.Plan covers only
            # the accessors. The remainder check's refinement fails at a type mismatch.
            proof_markers = ("unsolved goals", "omega could not prove", "scalar_tac failed")
            if name == "plan-rust-source-remainder":
                proof_markers += ("Type mismatch: After simplification",)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.Checking"], False,
                    proof_markers)
            command(name + "-tests", ["python3", "tools/verify.py", "test"], False,
                    ("panicked at crates/vdiff-check/", "panicked at $DISPOSABLE/crates/vdiff-check/"))
    finally:
        rust.write_text(original)
    command("plan-rust-restore-extract", ["python3", "tools/verify.py", "extract"], True)
    command("plan-rust-restore-proof", ["lake", "build", "VerifiedDiff.Refinement.Checking"], True)
    command("plan-rust-restore-tests", ["python3", "tools/verify.py", "test"], True)


def encoding_rust_mutations(dest, command):
    """Storage admission: exact arithmetic, quotas, equality boundaries and
    nonvacuous success. Every Rust mutant extracts and fails both proof/tests."""
    rust = dest / "crates/vdiff-check/src/encoding.rs"
    original = rust.read_text()
    cases = [
        ("encoding-header-size", "let mut size = 144;", "let mut size = 143;"),
        ("encoding-framing-size", "size += 9;", "size += 8;"),
        ("encoding-insert-size", "size += span.len;", "size += 0;"),
        ("encoding-framing-boundary", "if size > usize::MAX - 9 {", "if size >= usize::MAX - 9 {"),
        ("encoding-insert-boundary", "if span.len > usize::MAX - size {", "if span.len >= usize::MAX - size {"),
        ("encoding-source-boundary", "if validated.source().len() > limits.source {", "if validated.source().len() >= limits.source {"),
        ("encoding-target-boundary", "if validated.target().len() > limits.target {", "if validated.target().len() >= limits.target {"),
        ("encoding-operations-boundary", "if validated.spans().len() > limits.operations {", "if validated.spans().len() >= limits.operations {"),
        ("encoding-payload-boundary", "if payload > limits.payload {", "if payload >= limits.payload {"),
        ("encoding-capacity-boundary", "if sizes.total > capacity {", "if sizes.total >= capacity {"),
        ("encoding-payload-offset", "let payload = total - 144;", "let payload = total - 143;"),
    ]
    try:
        for name, old, new in cases:
            if original.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            rust.write_text(original.replace(old, new))
            command(name + "-format", ["cargo", "fmt", "--all"], True)
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.Encoding"], False,
                    ("unsolved goals", "omega could not prove", "scalar_tac failed"))
            command(name + "-tests", ["python3", "tools/verify.py", "test"], False,
                    "panicked at crates/vdiff-check/tests/encoding.rs")
    finally:
        rust.write_text(original)
    command("encoding-restore-extract", ["python3", "tools/verify.py", "extract"], True)
    command("encoding-restore-proof", ["lake", "build", "VerifiedDiff.Refinement.Encoding"], True)
    command("encoding-restore-tests", ["python3", "tools/verify.py", "test"], True)


def encoding_spec_mutations(dest, command):
    """Reject weakened admission predicates with witnesses and restored controls."""
    spec = dest / "formal/VerifiedDiff/Spec/Encoding.lean"
    original = spec.read_text()
    cases = [
        ("encoding-spec-header-overflow", "else if max < 144 + Plan.payloadSize spans then",
         "else if max < Plan.payloadSize spans then",
         "Encoding.storage 143 ⟨0, 0, 0, 0⟩ 0 0 []", ".ok ⟨0, 144⟩", ".error .sizeOverflow"),
        ("encoding-spec-capacity-equality", "if capacity < sizes.total then",
         "if capacity ≤ sizes.total then",
         "Encoding.preflight 144 ⟨0, 0, 0, 0⟩ 0 0 [] 144", ".error .outputCapacity", ".ok ⟨0, 144⟩"),
    ]
    (dest / ".work").mkdir(exist_ok=True)
    witness = dest / ".work/EncodingWitness.lean"
    try:
        for name, old, new, expr, mutated, control in cases:
            if original.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            spec.write_text(original.replace(old, new))
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Proofs.Encoding"], False,
                    ("unsolved goals", "omega could not prove"))
            witness.write_text("import VerifiedDiff.Spec.Encoding\nopen VerifiedDiff.Spec\n"
                               f"example : {expr} = {mutated} := by decide\n")
            command(name + "-witness", ["lake", "env", "lean", ".work/EncodingWitness.lean"], True)
            spec.write_text(original)
            command(name + "-restore", ["lake", "build", "VerifiedDiff.Proofs.Encoding"], True)
            witness.write_text("import VerifiedDiff.Spec.Encoding\nopen VerifiedDiff.Spec\n"
                               f"example : {expr} = {control} := by decide\n")
            command(name + "-control", ["lake", "env", "lean", ".work/EncodingWitness.lean"], True)
    finally:
        spec.write_text(original)


def spool_mutations(dest, command):
    """Wire bytes, target traversal, and header invalidation must be semantic
    obligations of the extracted implementation, with native witnesses too."""
    rust = dest / "crates/vdiff-check/src/encoding.rs"
    original = rust.read_text()
    cases = [
        ("spool-low-byte", "(value % 256) as u8", "(value % 128) as u8"),
        ("spool-u64-shift", "value /= 256;", "value /= 128;"),
        ("spool-opcode", "Kind::Insert => 2,", "Kind::Insert => 3,"),
        ("spool-length-offset", "write_u64(out, dest + 1,", "write_u64(out, dest + 2,"),
        ("spool-keep-cursor", "Kind::Keep => (t + span.len, next)", "Kind::Keep => (t, next)"),
        ("spool-literal-offset", "copy_bytes(target, t, span.len, out, next);", "copy_bytes(target, 0, span.len, out, next);"),
        ("spool-header-byte", "let sizes = preflight(validated, limits, out.len())?;\n    copy_bytes(&[0; 144], 0, 144, out, 0);",
         "let sizes = preflight(validated, limits, out.len())?;\n    copy_bytes(&[1; 144], 0, 144, out, 0);"),
        ("spool-header-short", "copy_bytes(&[0; 144], 0, 144, out, 0);", "copy_bytes(&[0; 144], 0, 143, out, 0);"),
    ]
    try:
        for name, old, new in cases:
            if original.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            rust.write_text(original.replace(old, new))
            command(name + "-format", ["cargo", "fmt", "--all"], True)
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.Spool"], False,
                    ("unsolved goals", "omega could not prove", "scalar_tac failed"))
            command(name + "-tests", ["python3", "tools/verify.py", "test"], False,
                    "panicked at crates/vdiff-check/tests/encoding.rs")
    finally:
        rust.write_text(original)
    command("spool-restore-extract", ["python3", "tools/verify.py", "extract"], True)
    command("spool-restore-proof", ["lake", "build", "VerifiedDiff.Refinement.Spool"], True)
    command("spool-restore-tests", ["python3", "tools/verify.py", "test"], True)


def finalize_mutations(dest, command):
    """Final bytes, actual digest range, digest identity and detached metadata.
    Require semantic proof rejection and a native encoding-test witness."""
    rust = dest / "crates/vdiff-check/src/encoding.rs"
    original = rust.read_text()
    cases = [
        ("finalize-magic", "&[86, 68, 80, 65,", "&[85, 68, 80, 65,"),
        ("finalize-target-length", "write_u64(out, 24, header.target_length);",
         "write_u64(out, 24, header.source_length);"),
        ("finalize-payload-length", "write_u64(out, 40, header.payload_length);",
         "write_u64(out, 40, header.operations);"),
        ("finalize-source-offset", "copy_bytes(source_digest, 0, 32, out, 48);",
         "copy_bytes(source_digest, 0, 32, out, 49);"),
        ("finalize-digest-short", "copy_bytes(payload_digest, 0, 32, out, 112);",
         "copy_bytes(payload_digest, 0, 31, out, 112);"),
        ("finalize-payload-start", "provider.digest(&out[144..sizes.total])",
         "provider.digest(&out[143..sizes.total])"),
        ("finalize-digest-order", "write_header(out, header, &source_digest, &target_digest, &payload_digest);",
         "write_header(out, header, &target_digest, &source_digest, &payload_digest);"),
        ("finalize-policy", "policy: validated.policy(),",
         "policy: vdiff_contracts::plan::PolicyId::Unspecified,"),
        ("finalize-metadata", "storage: sizes,",
         "storage: Storage { payload: sizes.total, total: sizes.total },"),
    ]
    try:
        for name, old, new in cases:
            if original.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            rust.write_text(original.replace(old, new))
            command(name + "-format", ["cargo", "fmt", "--all"], True)
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.Finalize"], False,
                    ("unsolved goals", "omega could not prove", "scalar_tac failed"))
            command(name + "-tests", ["python3", "tools/verify.py", "test"], False,
                    "panicked at crates/vdiff-check/tests/encoding.rs")
    finally:
        rust.write_text(original)
    command("finalize-restore-extract", ["python3", "tools/verify.py", "extract"], True)
    command("finalize-restore-proof", ["lake", "build", "VerifiedDiff.Refinement.Finalize"], True)
    command("finalize-restore-tests", ["python3", "tools/verify.py", "test"], True)


def encoding_mutations(dest, command):
    encoding_rust_mutations(dest, command)
    encoding_spec_mutations(dest, command)


def stream_mutations(dest, command):
    """The latched stream handle: each mutant replaces one value (the recorded
    error, the latched return or the finish report) and keeps the branch
    structure, so a failure is a semantic goal in the stream refinement and a
    failed native test, not a proof-shape mismatch. A weakened binding must
    fail the Contract build, and the restored tree must pass again."""
    rust = dest / "crates/vdiff-check/src/vdp1.rs"
    original = rust.read_text()
    semantic = ("unsolved goals", "omega could not prove", "scalar_tac failed")
    cases = [
        ("stream-recorded-error", "            s.failed = Some(e);\n            Err(e)\n",
         "            s.failed = Some(DecodeError::Truncated);\n            Err(e)\n"),
        ("stream-recorded-none", "            s.failed = Some(e);\n", "            s.failed = None;\n"),
        ("stream-latched-return", "    if let Some(e) = s.failed {\n        return Err(e);\n    }",
         "    if let Some(e) = s.failed {\n        return Err(DecodeError::Truncated);\n    }"),
        ("stream-finish-report", "        Some(e) => Err(e),\n        None => finish(&s.decoder),",
         "        Some(_) => Err(DecodeError::Truncated),\n        None => finish(&s.decoder),"),
    ]
    try:
        for name, old, new in cases:
            if original.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            rust.write_text(original.replace(old, new))
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.Vdp1"], False, semantic)
            command(name + "-tests", ["python3", "tools/verify.py", "test"], False,
                    ("panicked at crates/vdiff-check/tests/vdp1.rs",))
    finally:
        rust.write_text(original)
    command("stream-restore-extract", ["python3", "tools/verify.py", "extract"], True)
    command("stream-restore-proof", ["lake", "build", "VerifiedDiff.Refinement.Vdp1"], True)
    command("stream-restore-tests", ["python3", "tools/verify.py", "test"], True)
    # The vacuous argument goes on the refinement the binding uses, so the
    # reviewed statement no longer matches and the Contract build fails.
    refinement = dest / "formal/VerifiedDiff/Refinement/Vdp1.lean"
    original_refinement = refinement.read_text()
    anchor = "theorem stream_latched (s : vdp1.Stream)"
    if original_refinement.count(anchor) != 1:
        raise RuntimeError("mutation anchor stream-weakened-binding is ambiguous or missing")
    try:
        refinement.write_text(original_refinement.replace(anchor, "theorem stream_latched (vacuous : False) (s : vdp1.Stream)"))
        command("stream-weakened-binding", ["lake", "build", "VerifiedDiff.Contract"], False,
                "error: formal/VerifiedDiff/Contract.lean:")
    finally:
        refinement.write_text(original_refinement)
    command("stream-restore-binding", ["lake", "build", "VerifiedDiff.Contract"], True)


def cleanup_mutations(dest, command):
    """Bounded cleanup: kernel mutants change one comparison, one stored byte or
    the cursor step, keeping the loop structure, so a failure is a semantic goal
    in the scan refinement and a failed native test. Host mutants change the
    settlement and the completion check, and fail the host tests. The restored
    tree must pass again."""
    kernel = dest / "crates/vdiff-kernel/src/cleanup.rs"
    host = dest / "crates/vdiff-host/src/lib.rs"
    original_kernel, original_host = kernel.read_text(), host.read_text()
    # A stored byte other than zero makes the refinement's byte equality unprovable;
    # the elaborator reports that as heartbeat exhaustion at the same proof.
    semantic = ("unsolved goals", "omega could not prove", "scalar_tac failed",
                "maximum number of heartbeats")
    kernel_tests = ["cargo", "test", "--locked", "--target", TARGET,
                    "-p", "vdiff-kernel", "--test", "cleanup"]
    host_tests = ["cargo", "test", "--locked", "--target", TARGET,
                  "-p", "vdiff-host", "--lib"]
    kernel_cases = [
        ("cleanup-overrun-grant", "    while i < buf.len() && used < grant {",
         "    while i < buf.len() && used <= grant {"),
        ("cleanup-stored-byte", "        buf[i] = 0;\n", "        buf[i] = 1;\n"),
        ("cleanup-skip-last-byte", "    while i < buf.len() && used < grant {",
         "    while i + 1 < buf.len() && used < grant {"),
    ]
    host_cases = [
        ("cleanup-charge-nothing",
         "        match coordinator::settle(self.coordinator, self.job, used) {\n            Ok(()) => (Ok(used), self),",
         "        match coordinator::settle(self.coordinator, self.job, 0) {\n            Ok(()) => (Ok(used), self),"),
        ("cleanup-finish-unchecked", "        if self.next < self.buffer.len() {\n",
         "        if false {\n"),
        ("cleanup-reference-clean-guard", "        if !*self.reference_clean {\n",
         "        if false {\n"),
        ("cleanup-reference-dirty", "        self.reference_clean = false;\n",
         "        self.reference_clean = true;\n"),
    ]
    command("cleanup-control-tests", kernel_tests, True)
    try:
        for name, old, new in kernel_cases:
            if original_kernel.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            kernel.write_text(original_kernel.replace(old, new))
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.Cleanup"], False, semantic)
            command(name + "-tests", kernel_tests, False, ("panicked at crates/vdiff-kernel/",))
    finally:
        kernel.write_text(original_kernel)
    command("cleanup-restore-extract", ["python3", "tools/verify.py", "extract"], True)
    command("cleanup-restore-proof", ["lake", "build", "VerifiedDiff.Refinement.Cleanup"], True)
    command("cleanup-restore-tests", kernel_tests, True)
    command("cleanup-control-host", host_tests, True)
    try:
        for name, old, new in host_cases:
            if original_host.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            host.write_text(original_host.replace(old, new))
            command(name + "-tests", host_tests, False,
                    ("panicked at crates/vdiff-host/src/lib.rs", "panicked at crates/vdiff-host/src/cleaning.rs"))
    finally:
        host.write_text(original_host)
    command("cleanup-restore-host", host_tests, True)


def encoding_session_mutations(dest, command):
    """Bounded spool and header finalization: each mutant changes one constant,
    one comparison or one argument and keeps the branch structure, so a failure
    is a Lean goal over the extracted model (the header plan, the record cost,
    the clearing threshold, the capacity guard or the digest order) or a failed
    native test. The restored tree must pass again."""
    rust = dest / "crates/vdiff-check/src/encoding.rs"
    original = rust.read_text()
    # The finalize digest-order mutant fails at the header equation, where the
    # swapped digests no longer equal the specification's header.
    semantic = ("unsolved goals", "omega could not prove", "scalar_tac failed",
                "maximum number of heartbeats", "simp made no progress",
                "Type mismatch\n  out1_post")
    tests = ["cargo", "test", "--locked", "--target", TARGET,
             "-p", "vdiff-check", "--test", "encoding"]
    cases = [
        ("encode-header-length", "        (true, 144, grant - 144)", "        (true, 143, grant - 144)"),
        ("encode-record-cost", "    9 + if let Kind::Insert = span.kind {",
         "    8 + if let Kind::Insert = span.kind {"),
        ("encode-clear-threshold", "    } else if grant >= 144 {", "    } else if grant > 144 {"),
        ("finalize-capacity", "    if out.len() < FINALIZE_COST {", "    if out.len() <= FINALIZE_COST {"),
        ("finalize-digest-order",
         "    write_header(out, header, source_digest, target_digest, payload_digest);",
         "    write_header(out, header, target_digest, source_digest, payload_digest);"),
        ("finalize-payload-digest-order",
         "    write_header(out, header, source_digest, target_digest, payload_digest);",
         "    write_header(out, header, payload_digest, target_digest, source_digest);"),
    ]
    command("encode-control-tests", tests, True)
    try:
        for name, old, new in cases:
            if original.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            rust.write_text(original.replace(old, new))
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.SpoolSession"], False, semantic)
            command(name + "-tests", tests, False, ("panicked at crates/vdiff-check/tests/encoding.rs",))
    finally:
        rust.write_text(original)
    command("encode-restore-extract", ["python3", "tools/verify.py", "extract"], True)
    command("encode-restore-proof", ["lake", "build", "VerifiedDiff.Refinement.SpoolSession"], True)
    command("encode-restore-tests", tests, True)


def digest_scan_mutations(dest, command):
    """Bounded digest scan: kernel mutants change the offset step and the grant
    comparison, keeping the structure, so a failure is a semantic Lean goal and a
    failed kernel test. A host mutant feeds the wrong slice and fails the host
    tests. The restored tree must pass again."""
    kernel = dest / "crates/vdiff-kernel/src/digest.rs"
    host = dest / "crates/vdiff-host/src/lib.rs"
    original_kernel, original_host = kernel.read_text(), host.read_text()
    semantic = ("unsolved goals", "omega could not prove", "scalar_tac failed",
                "maximum number of heartbeats", "simp made no progress")
    kernel_tests = ["cargo", "test", "--locked", "--target", TARGET,
                    "-p", "vdiff-kernel", "--test", "digest"]
    host_tests = ["cargo", "test", "--locked", "--target", TARGET,
                  "-p", "vdiff-host", "--lib", "coordinator_tests"]
    kernel_cases = [
        ("digest-offset-step", "            offset: s.offset + chunk,", "            offset: s.offset + grant,"),
        ("digest-grant-comparison", "    let chunk = if grant < remaining { grant } else { remaining };",
         "    let chunk = if grant > remaining { grant } else { remaining };"),
    ]
    host_cases = [
        ("digest-host-slice", "            self.provider.update(state, &self.input[at..at + chunk]);",
         "            self.provider.update(state, &self.input[..chunk]);"),
    ]
    command("digest-control-tests", kernel_tests, True)
    try:
        for name, old, new in kernel_cases:
            if original_kernel.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            kernel.write_text(original_kernel.replace(old, new))
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.Digest"], False, semantic)
            command(name + "-tests", kernel_tests, False, ("panicked at crates/vdiff-kernel/tests/digest.rs",))
    finally:
        kernel.write_text(original_kernel)
    command("digest-restore-extract", ["python3", "tools/verify.py", "extract"], True)
    command("digest-restore-proof", ["lake", "build", "VerifiedDiff.Refinement.Digest"], True)
    command("digest-restore-tests", kernel_tests, True)
    command("digest-control-host", host_tests, True)
    try:
        for name, old, new in host_cases:
            if original_host.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            host.write_text(original_host.replace(old, new))
            command(name + "-tests", host_tests, False, ("panicked at crates/vdiff-host/src/lib.rs",))
    finally:
        host.write_text(original_host)
    command("digest-restore-host", host_tests, True)


def sha256_mutations(dest, command):
    """Native SHA-256 provider: each host mutant changes one expression in the
    provider and keeps its shape. The NIST vectors, the independent padding
    references, the streaming partitions and the encoded header tests must reject
    it; no Lean goal is involved, since the digest is a host assumption (ADR
    0020). The restored tree must pass again."""
    provider = dest / "crates/vdiff-host/src/sha256.rs"
    original = provider.read_text()
    tests = ["cargo", "test", "--locked", "--target", TARGET,
             "-p", "vdiff-host", "--test", "sha256"]
    cases = [
        ("sha256-one-shot", "        state.update(bytes);\n        state.finish()",
         "        state.update(&bytes[..bytes.len() / 2]);\n        state.finish()"),
        ("sha256-update-tail", "        state.update(bytes)\n",
         "        state.update(&bytes[..bytes.len().saturating_sub(1)])\n"),
        ("sha256-finish-byte", "    fn finish(&self, state: Sha256State) -> [u8; 32] {\n        state.finish()\n",
         "    fn finish(&self, state: Sha256State) -> [u8; 32] {\n        let mut out = state.finish();\n"
         "        out[31] ^= 1;\n        out\n"),
        ("sha256-padding-length", "        while self.filled != 56 {",
         "        while self.filled != 55 {"),
    ]
    command("sha256-control-tests", tests, True)
    try:
        for name, old, new in cases:
            if original.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            provider.write_text(original.replace(old, new))
            command(name + "-tests", tests, False, ("panicked at crates/vdiff-host/tests/sha256.rs",))
    finally:
        provider.write_text(original)
    command("sha256-restore-tests", tests, True)


def lifecycle_mutations(dest, command):
    """Commit lifecycle and issuer: each kernel mutant changes one guard, bound,
    counter step, binding or branch, keeping the shape of the extracted model. A
    failure is a Lean goal over the refinement or a failed native lifecycle test,
    and the restored tree must pass again."""
    kernel = dest / "crates/vdiff-kernel/src/lifecycle.rs"
    original = kernel.read_text()
    semantic = ("unsolved goals", "omega could not prove", "scalar_tac failed",
                "maximum number of heartbeats", "simp made no progress", "type mismatch")
    tests = ["cargo", "test", "--locked", "--target", TARGET,
             "-p", "vdiff-kernel", "--test", "lifecycle"]
    cases = [
        ("lifecycle-cutoff-label", "        Phase::Authorized => Err(Error::Cutoff),",
         "        Phase::Authorized => Err(Error::Phase),"),
        ("lifecycle-binding-destination",
         "    if artifact != state.identity || destination != state.destination {",
         "    if artifact != state.identity {"),
        ("lifecycle-length-check", "    if len != state.expected {",
         "    if len == state.expected {"),
        ("lifecycle-issue-bound", "    if issuer.next < issuer.last {",
         "    if issuer.next <= issuer.last {"),
        ("lifecycle-issue-step", "                next: issuer.next + 1,",
         "                next: issuer.next + 2,"),
        ("lifecycle-rejection-branch", "    if ok {\n        Ok(moved(state, Phase::Validated))",
         "    if !ok {\n        Ok(moved(state, Phase::Validated))"),
    ]
    command("lifecycle-control-tests", tests, True)
    try:
        for name, old, new in cases:
            if original.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            kernel.write_text(original.replace(old, new))
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.Lifecycle"], False, semantic)
            command(name + "-tests", tests, False, ("panicked at crates/vdiff-kernel/tests/lifecycle.rs",))
    finally:
        kernel.write_text(original)
    command("lifecycle-restore-extract", ["python3", "tools/verify.py", "extract"], True)
    command("lifecycle-restore-proof", ["lake", "build", "VerifiedDiff.Refinement.Lifecycle"], True)
    command("lifecycle-restore-tests", tests, True)


def publication_mutations(dest, command):
    """Native no-clobber publication: each host mutant changes one outcome, one
    cleanup, one sync, the commit gate, the destination binding or the name limit,
    keeping the shape of the code. The fault-injecting tests must reject it; no Lean
    goal is involved, since the filesystem is outside the verified core (ADR 0022).
    The restored tree must pass again."""
    publish = dest / "crates/vdiff-host/src/publish.rs"
    original = publish.read_text()
    tests = ["cargo", "test", "--locked", "--target", TARGET,
             "-p", "vdiff-host", "--test", "publish"]
    cases = [
        ("publish-exists-outcome",
         "        Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {",
         "        Err(error) if error.kind() == io::ErrorKind::NotFound => {"),
        ("publish-dir-sync-ignored",
         "    let dir_synced = store.sync_dir(dir).is_ok();",
         "    let _ = store.sync_dir(dir);\n    let dir_synced = true;"),
        ("publish-failed-stage-cleanup",
         "        if error.kind() != io::ErrorKind::AlreadyExists {\n            let _ = store.remove(&staged);\n        }",
         "        if error.kind() != io::ErrorKind::AlreadyExists {\n        }"),
        ("publish-ambiguous-cleanup",
         "        Err(_) => {\n            let _ = store.remove(&staged);\n            return Ok(Publication::Ambiguous);",
         "        Err(_) => {\n            return Ok(Publication::Ambiguous);"),
        ("publish-destination-binding",
         "    if lifecycle.destination() != destination {",
         "    if false && lifecycle.destination() != destination {"),
        ("publish-name-limit",
         "    if staged.as_encoded_bytes().len() > NAME_MAX {",
         "    if false && staged.as_encoded_bytes().len() > NAME_MAX {"),
    ]
    command("publish-control-tests", tests, True)
    try:
        for name, old, new in cases:
            if original.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            publish.write_text(original.replace(old, new))
            command(name + "-tests", tests, False, ("panicked at crates/vdiff-host/tests/publish.rs",))
    finally:
        publish.write_text(original)
    command("publish-restore-tests", tests, True)


def workflow_mutations(dest, command):
    """Byte workflows: each mutant disables one digest check in apply, makes the
    target check vacuous, moves the inclusive diff input limit by one byte, or swaps
    the digests the diff hands to finalization. The workflow tests must reject it.
    The restored tree must pass again. No Lean goal is involved (ADR 0023)."""
    workflow = dest / "crates/vdiff-host/src/workflow.rs"
    original = workflow.read_text()
    tests = ["cargo", "test", "--locked", "--target", TARGET,
             "-p", "vdiff-host", "--test", "workflow"]
    cases = [
        ("workflow-source-digest",
         "    if budget_digest(budget, source)?[..] != patch[48..80] {",
         "    if false && budget_digest(budget, source)?[..] != patch[48..80] {"),
        ("workflow-payload-digest",
         "    if budget_digest(budget, &patch[HEADER..HEADER + payload_length])?[..] != patch[112..144] {",
         "    if false && budget_digest(budget, &patch[HEADER..HEADER + payload_length])?[..] != patch[112..144] {"),
        ("workflow-target-digest",
         "    let target_ok = budget_digest(budget, &out)?[..] == patch[80..112];",
         "    let target_ok = true;"),
        ("workflow-input-limit",
         "    if source.len() > policy.max_input {\n        return Err(WorkflowError::TooLarge(Input::Source));\n    }\n    if target.len() > policy.max_input {",
         "    if source.len() >= policy.max_input {\n        return Err(WorkflowError::TooLarge(Input::Source));\n    }\n    if target.len() > policy.max_input {"),
        ("workflow-diff-digest-wiring",
         "        &[source_digest, target_digest, payload_digest],",
         "        &[target_digest, source_digest, payload_digest],"),
        # The gate is observable only when the engine is faulty, so the gate-off change
        # is paired with a payload corruption that the gate would have refused.
        ("workflow-diff-gate-with-engine-fault",
         "    let replay = replay_matches(&mut job, source, target, &out, policy)?;",
         "    let replay = {\n        if out.len() > HEADER {\n            out[HEADER] ^= 1;\n        }\n        true\n    };"),
        ("workflow-apply-charge-nothing",
         "fuel::settle(self, units)", "fuel::settle(self, 0)"),
        ("workflow-replay-charge-nothing",
         "coordinator::settle(&mut self.coordinator, self.job, units)",
         "coordinator::settle(&mut self.coordinator, self.job, 0)"),
        ("workflow-replay-fresh-budget",
         "    let replay = replay_matches(&mut job, source, target, &out, policy)?;",
         "    let replay = apply(source, &out, policy, identity, destination)\n"
         "        .map(|applied| applied.bytes() == target).unwrap_or(false);"),
        ("workflow-patch-quota", "    if sized.total > policy.max_patch {",
         "    if false {"),
    ]
    command("workflow-control-tests", tests, True)
    try:
        for name, old, new in cases:
            if original.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            workflow.write_text(original.replace(old, new))
            command(name + "-tests", tests, False, ("panicked at crates/vdiff-host/tests/workflow.rs",))
    finally:
        workflow.write_text(original)
    command("workflow-restore-tests", tests, True)


def reference_cleanup_mutations(dest, command):
    """Cleaning of the reference table (ADR 0024). Kernel mutants change one stored
    value, one bound or the cursor step of the word scan, keeping the loop structure,
    so a failure is a semantic Lean goal in the word-scan refinement or a failed kernel
    test. Host mutants change the settlement and the completion check of the table
    cleaning, and fail its host tests. The restored tree must pass again."""
    kernel = dest / "crates/vdiff-kernel/src/cleanup_cells.rs"
    host = dest / "crates/vdiff-host/src/cleaning.rs"
    original_kernel, original_host = kernel.read_text(), host.read_text()
    semantic = ("unsolved goals", "omega could not prove", "scalar_tac failed",
                "maximum number of heartbeats", "simp made no progress")
    kernel_tests = ["cargo", "test", "--locked", "--target", TARGET,
                    "-p", "vdiff-kernel", "--test", "cleanup_cells"]
    host_tests = ["cargo", "test", "--locked", "--target", TARGET,
                  "-p", "vdiff-host", "--lib", "cleaning"]
    kernel_cases = [
        ("cells-stored-value", "        cells[i] = 0;\n", "        cells[i] = 1;\n"),
        ("cells-overrun-grant", "    while i < cells.len() && used < grant {",
         "    while i < cells.len() && used <= grant {"),
        ("cells-skip-last", "    while i < cells.len() && used < grant {",
         "    while i + 1 < cells.len() && used < grant {"),
    ]
    host_cases = [
        ("cleaning-finish-unchecked", "        if self.next < self.table.len() {\n",
         "        if false {\n"),
        ("cleaning-charge-nothing",
         "        match kernel::settle(self.coordinator, self.job, used) {",
         "        match kernel::settle(self.coordinator, self.job, 0) {"),
    ]
    command("reference-cleanup-control-tests", kernel_tests, True)
    try:
        for name, old, new in kernel_cases:
            if original_kernel.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            kernel.write_text(original_kernel.replace(old, new))
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.CleanupCells"], False, semantic)
            command(name + "-tests", kernel_tests, False, ("panicked at crates/vdiff-kernel/",))
    finally:
        kernel.write_text(original_kernel)
    command("reference-cleanup-restore-extract", ["python3", "tools/verify.py", "extract"], True)
    command("reference-cleanup-restore-proof", ["lake", "build", "VerifiedDiff.Refinement.CleanupCells"], True)
    command("reference-cleanup-restore-tests", kernel_tests, True)
    command("reference-cleanup-control-host", host_tests, True)
    try:
        for name, old, new in host_cases:
            if original_host.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            host.write_text(original_host.replace(old, new))
            command(name + "-tests", host_tests, False, ("panicked at crates/vdiff-host/src/cleaning.rs",))
    finally:
        host.write_text(original_host)
    command("reference-cleanup-restore-host", host_tests, True)


def run_mutations(root, logs, review_record):
    """Run every mutation, writing logs to `logs`, a milestone-specific directory."""
    records = []
    shutil.rmtree(logs, ignore_errors=True)
    logs.mkdir(parents=True)
    label = logs.relative_to(root)
    with tempfile.TemporaryDirectory(prefix="vdiff-mutations-") as tmp:
        # Resolve the symlinked temporary root (/var is /private/var on macOS), because
        # the tools print resolved paths and the output substitution must match them.
        dest = Path(tmp).resolve()
        snapshot(root, dest)

        def command(name, args, expected, marker=None):
            if any(record["name"] == name for record in records):
                raise RuntimeError(f"duplicate mutation step {name}; refusing to overwrite its evidence")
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
        extraction_boundary_mutations(dest, command)
        admission_mutations(dest, command)
        workspace_mutations(dest, command)
        fuel_mutations(dest, command)
        sliced_mutations(dest, command)
        initialization_mutations(dest, command)
        coordinator_mutations(dest, command)
        checking_mutations(dest, command)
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
        kind_source = dest / "crates/vdiff-contracts/src/span.rs"
        original_kind = kind_source.read_text()
        normalizer_cases = {
            "merge-any-kind": ("Kind::Keep => matches!(b, Kind::Keep),",
                               "Kind::Keep => matches!(b, Kind::Keep | Kind::Delete),"),
            "zero-span": ("    if span.len == 0 {", "    if false {"),
            "overflow-bound": ("if span.len > usize::MAX - next {", "if span.len >= usize::MAX - next {"),
            "merged-length": ("len: span.len + next,", "len: next + next,"),
            "error-kind": ("return Err(NormalizeError::ZeroLength);", "return Err(NormalizeError::LengthOverflow);"),
            # After the loop, so only the success frame is wrong.
            "prefix-clobber": ("    }\n    Ok(head)\n}\n", "    }\n    if head > 0 {\n        spans[0] = Span {\n"
                               "            kind: vdiff_contracts::span::Kind::Insert,\n            len: 7,\n        };\n    }\n    Ok(head)\n}\n"),
        }
        test_markers = {"prefix-clobber": "frame"}
        semantic_failures = ["unsolved goals", "omega could not prove", "scalar_tac failed"]
        for name, (old, new) in normalizer_cases.items():
            source = kind_source if name == "merge-any-kind" else normalizer
            original_source = original_kind if name == "merge-any-kind" else original_normalizer
            if original_source.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            source.write_text(original_source.replace(old, new))
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.Normalization"], False,
                    "error: formal/VerifiedDiff/Refinement/Normalization.lean:")
            if not any(f in (logs / f"{name}-proof.log").read_text() for f in semantic_failures):
                raise RuntimeError(f"{name} did not expose an unproved semantic obligation")
            command(name + "-tests", ["python3", "tools/verify.py", "test"], False,
                    "panicked at crates/vdiff-check/tests/normalize.rs")
            if test_markers.get(name, "") not in (logs / f"{name}-tests.log").read_text():
                raise RuntimeError(f"{name} did not fail the expected test assertion")
            source.write_text(original_source)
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
        stream_mutations(dest, command)
        cleanup_mutations(dest, command)
        reference_cleanup_mutations(dest, command)
        encoding_session_mutations(dest, command)
        digest_scan_mutations(dest, command)
        sha256_mutations(dest, command)
        lifecycle_mutations(dest, command)
        publication_mutations(dest, command)
        workflow_mutations(dest, command)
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

        # M1c reference diff mutants, under the same three requirements.
        solver = dest / "crates/vdiff-engine/src/dp.rs"
        original_solver = solver.read_text()
        # Each keeps the extracted program's shape, so the refinement fails on a
        # value obligation rather than on a changed control flow.
        solver_cases = {
            "tie-break": ("    if table[below + j] <= table[row + j + 1] {",
                          "    if table[below + j] < table[row + j + 1] {"),
            "delete-successor": ("    let delete = table[below + j];", "    let delete = table[row + j];"),
            "merged-kind": ("        out[k - 1] = Span { kind, len: len + 1 };",
                            "        out[k - 1] = Span {\n            kind: Kind::Keep,\n            len: len + 1,\n        };"),
            "keep-advance": ("        Kind::Keep => (i + 1, j + 1, row + width),",
                             "        Kind::Keep => (i + 1, j, row + width),"),
            "insert-row": ("        Kind::Insert => (i, j + 1, row),", "        Kind::Insert => (i, j + 1, row + width),"),
            "workspace-check": ("    if table.len() < size {", "    if table.len() <= size {"),
            "capacity-check": ("    if k == out.len() {", "    if k > out.len() {"),
            "cells-bound": ("    if rows > usize::MAX / width {", "    if rows >= usize::MAX / width {"),
            "diff-error-kind": ("        return Err(DiffError::OutputCapacity);", "        return Err(DiffError::Workspace);"),
        }
        for name, (old, new) in solver_cases.items():
            if original_solver.count(old) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            solver.write_text(original_solver.replace(old, new))
            command(name + "-extract", ["python3", "tools/verify.py", "extract"], True)
            command(name + "-proof", ["lake", "build", "VerifiedDiff.Refinement.Diff"], False,
                    "error: formal/VerifiedDiff/Refinement/Diff.lean:")
            if not any(f in (logs / f"{name}-proof.log").read_text() for f in semantic_failures):
                raise RuntimeError(f"{name} did not expose an unproved semantic obligation")
            command(name + "-tests", ["python3", "tools/verify.py", "test"], False,
                    ("panicked at crates/vdiff-engine/tests/dp.rs", "panicked at crates/vdiff-engine/src/dp.rs"))
        solver.write_text(original_solver)
        command("solver-restore-extract", ["python3", "tools/verify.py", "extract"], True)

        # A different tie-break keeps minimum cost, so only the policy statement
        # and the golden scripts can reject it.
        diff_spec = dest / "formal/VerifiedDiff/Spec/Diff.lean"
        diff_proofs = dest / "formal/VerifiedDiff/Proofs/Diff.lean"
        original_diff_spec, original_diff_proofs = diff_spec.read_text(), diff_proofs.read_text()
        tie = "      else if dist a (y :: b) ≤ dist (x :: a) b then .delete :: t (y :: b)\n"
        minimum = "  | y :: b => if x = y then d b else min (d (y :: b)) (distRow x a d b) + 1\n"
        policy_span = ("theorem trace_cons_cons", "@[simp] theorem trace_nil_right")
        optimal_span = ("theorem trace_fits", "theorem fits_keeps")
        equation = "      if x = y then dist a b else min (dist a (y :: b)) (dist (x :: a) b) + 1 := rfl\n"
        if (original_diff_spec.count(tie) != 1 or original_diff_spec.count(minimum) != 1
                or original_diff_proofs.count(equation) != 1
                or any(original_diff_proofs.count(a) != 1 for a in policy_span + optimal_span)):
            raise RuntimeError("mutation anchor spec-tie-break or spec-max-distance is ambiguous or missing")

        def diff_rejected_within(name, span):
            first = original_diff_proofs[:original_diff_proofs.index(span[0])].count("\n") + 1
            last = original_diff_proofs[:original_diff_proofs.index(span[1])].count("\n")
            failure = (logs / f"{name}.log").read_text()
            lines = [int(n) for n in re.findall(r"error: formal/VerifiedDiff/Proofs/Diff\.lean:(\d+):", failure)]
            if not any(first <= n <= last for n in lines):
                raise RuntimeError(f"{name} was not rejected by the expected theorem")

        diff_spec.write_text(original_diff_spec.replace(tie, tie.replace(" ≤ ", " < ")))
        command("spec-tie-break", ["lake", "build", "VerifiedDiff.Proofs.Diff"], False,
                "error: formal/VerifiedDiff/Proofs/Diff.lean:")
        diff_rejected_within("spec-tie-break", policy_span)
        command("spec-tie-break-golden", ["lake", "build", "VerifiedDiff.DiffFixtures"], False,
                "error: formal/VerifiedDiff/DiffFixtures.lean:")
        tie_witness = dest / ".work/TieBreakWitness.lean"
        tie_witness.write_text("import VerifiedDiff.Spec.Diff\nopen VerifiedDiff.Spec\n"
            "-- The mutated policy changes the section 7.4 script but not its cost.\n"
            "example : diff [97, 98] [98, 98] = [⟨.insert, 1⟩, ⟨.delete, 1⟩, ⟨.keep, 1⟩] := by decide\n"
            "example : cost (planEdits [98, 98] (diff [97, 98] [98, 98])) = 2 := by decide\n")
        command("spec-tie-break-witness", ["lake", "env", "lean", ".work/TieBreakWitness.lean"], True)
        diff_spec.write_text(original_diff_spec)

        # A recurrence taking the larger successor misguides the policy. With its
        # equation restated to match, the optimality proofs must reject it, and a
        # concrete script refutes it.
        diff_spec.write_text(original_diff_spec.replace(minimum, minimum.replace("min (", "max (")))
        diff_proofs.write_text(original_diff_proofs.replace(equation, equation.replace("min (", "max (")))
        command("spec-max-distance", ["lake", "build", "VerifiedDiff.Proofs.Diff"], False,
                "error: formal/VerifiedDiff/Proofs/Diff.lean:")
        diff_rejected_within("spec-max-distance", optimal_span)
        max_witness = dest / ".work/MaxDistanceWitness.lean"
        max_template = ("import VerifiedDiff.Spec.Diff\nopen VerifiedDiff.Spec\n"
            "-- Q inserts two bytes and keeps one: it reconstructs [1, 1, 0] from [0] at cost 2.\n"
            "example : meaning [0] [.insert [1, 1], .keep 1] = some [1, 1, 0] ∧\n"
            "    cost ([.insert [1, 1], .keep 1] : List (Edit Nat)) = 2 := by decide\n{}")
        max_witness.write_text(max_template.format(
            "-- Refutes diff_optimal for the mutated recurrence.\n"
            "example : cost (planEdits [1, 1, 0] (diff [0] [1, 1, 0])) = 4 := by decide\n"))
        command("spec-max-distance-witness", ["lake", "env", "lean", ".work/MaxDistanceWitness.lean"], True)
        diff_spec.write_text(original_diff_spec)
        diff_proofs.write_text(original_diff_proofs)
        command("diff-restore-proofs", ["lake", "build", "VerifiedDiff.Proofs.Diff", "VerifiedDiff.DiffFixtures"], True)
        max_witness.write_text(max_template.format(
            "-- Control: unmutated, the reference script attains it.\n"
            "example : cost (planEdits [1, 1, 0] (diff [0] [1, 1, 0])) = 2 := by decide\n"))
        command("spec-max-distance-control", ["lake", "env", "lean", ".work/MaxDistanceWitness.lean"], True)

        encoding_mutations(dest, command)
        spool_mutations(dest, command)
        finalize_mutations(dest, command)
        plan_rust_mutations(dest, command)
        plan_spec_mutations(dest, command)

        public = dest / "formal/VerifiedDiff/Public.lean"
        original_public = public.read_text()
        # An unsatisfiable hypothesis keeps every proof valid but makes the claim vacuous.
        for name, anchor in [("weakened-statement", "    (capacity : target.length ≤ out.length) :\n"),
                             ("weakened-normalize-statement",
                              "    (fits : ∀ s ∈ canonical, s.count ≤ Usize.max) :\n"),
                             ("weakened-patch-statement",
                              "    (capacity : doc.header.targetLength ≤ out.length) :\n"),
                             ("weakened-diff-statement",
                              "    (capacity : (Spec.diff source.val target.val).length ≤ out.length) :\n")]:
            if original_public.count(anchor) != 1:
                raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
            public.write_text(original_public.replace(anchor, anchor[:-3] + " (vacuous : False) :\n"))
            command(name, ["lake", "build"], False, "formal/VerifiedDiff/Contract.lean:")
        encode_anchor = "theorem encode_success {D : Type}"
        if original_public.count(encode_anchor) != 1:
            raise RuntimeError("mutation anchor weakened-encode-statement is ambiguous or missing")
        public.write_text(original_public.replace(encode_anchor,
            "theorem encode_success (vacuous : False) {D : Type}"))
        command("weakened-encode-statement", ["lake", "build"], False,
                "formal/VerifiedDiff/Contract.lean:")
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

        generated = dest / "formal/VerifiedDiff/Generated/VdiffVerify.lean"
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
