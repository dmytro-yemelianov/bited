# M1e native no-clobber publication

Status: implementation slice; M1e remains open.

## Decision

A committed artifact is published by `vdiff_host::publish::publish`, which is host
I/O outside the verified core. The verified part is the gate: publication is refused
unless the lifecycle of ADR 0021 is in its `Committed` phase, and the staged name is
derived from that lifecycle's sealed artifact identity, so a commit for one artifact
cannot publish another. Refused calls perform no filesystem operation.

The publication itself runs in this order:

1. Create the staged name `.<file name>.vdiff-stage-<artifact>` in the destination's
   directory, exclusively. A failure here, a write failure, or a sync failure removes
   the stage best-effort and reports `StagingFailed`; the destination is untouched.
2. Publish with a hard link from the stage to the destination. A link that finds the
   destination already present reports `Exists`, removes the stage and overwrites
   nothing. Any other link failure reports `Ambiguous`, because the link may have been
   created before the error was reported; the host must check the destination.
3. Remove the stage. A failure reports `PublishedWithStage`.
4. Sync the directory. A failure reports `PublishedNotDurable`: the file exists but a
   crash may lose the directory entry.
5. Otherwise `Published`.

The filesystem is behind the `Storage` trait. `StdStorage` is the standard
implementation: exclusive create, write, file sync, hard link, remove and directory sync.
Tests use a fault-injecting in-memory filesystem that can fail any operation, with or
without its effect.

## What is claimed

Native claims, with no Lean obligation: a destination is never overwritten; a staging
failure leaves the destination absent; a link failure is never reported as success; the
directory sync and the stage removal each report their own outcome; and publication is
refused before any operation unless the lifecycle is committed.

## Acceptance

`crates/vdiff-host/tests/publish.rs` has six tests: publish once and refuse to clobber,
with no stage left behind; refusal without touching the filesystem; staging faults at
create, write and sync; link failures with and without effect; directory-sync and
stage-removal outcomes; and a round trip on the standard filesystem in a temporary
directory that leaves only the destination.

`tools/mutations.py::publication_mutations` runs four host mutants, each rejected by a
panic in `tests/publish.rs`: the exists outcome mapped to ambiguous, the directory sync
result ignored, the stage cleanup removed, and the commit gate disabled. The focused runner
`evidence/m1e-publish-runner.py` records the clean control (the project verify), the control
tests, the mutants, the restore and the restored verify.

## Not in this slice

The byte CLI that calls publication, job-wide staging and native file storage for inputs,
end-to-end hostile tests of the CLI, the full historical mutation suite and the independent
review remain part of the M1e goal. Crash durability beyond the directory sync is not
claimed: the outcomes say what was reported, not what survives a power loss.
