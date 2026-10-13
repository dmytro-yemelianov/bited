# M1e native no-clobber publication

Status: implementation slice; M1e remains open.

## Decision

`vdiff_host::publish::publish` publishes a committed artifact. It takes the `Committed`
token by value, so one commit publishes at most once, and the token can only be made by
the byte workflows (ADR 0023). The Lean lifecycle proves the commit's guarantees; the
filesystem is outside the verified core and its claims are native.

The commit gate is the token itself: a `Committed` value exists only when the byte workflows
have taken a lifecycle to `Committed`, so `publish` has no separate phase check. A check on
the phase would be dead code through the public API, and a mutant on it would be equivalent.

The checks that remain come before any filesystem operation:

1. The destination identity the caller names must equal the one the commit authorized
   (`Binding`).
2. The private staged name `.<file name>.vdiff-stage-<identity>` must fit the name limit
   of 255 bytes (`NameTooLong`).

A bare destination name lives in the current directory, so its directory sync targets `.`.

Then the publication runs in this order:

1. Create the stage exclusively beside the destination and write and sync it through the
   same handle (`Storage::stage`). If the create fails with `AlreadyExists`, the stage was
   not created here and is left alone. Any other failure removes the stage and reports
   `StagingFailed`; the destination is untouched.
2. Publish with a hard link from the stage to the destination. `Exists` if the destination
   is present: the stage is removed and nothing is overwritten. Any other link failure
   reports `Ambiguous`, because the link may have been created before the error; the stage
   is removed in every case.
3. Remove the stage. A failure reports `PublishedWithStage`.
4. Sync the directory. A failure reports `PublishedNotDurable`: the file exists but a
   crash may lose the directory entry.
5. Otherwise `Published`.

`StdStorage` implements the storage with an exclusive create, a write and a sync through
one handle, a hard link, a remove and a directory sync. The fault-injecting test storage
can fail any step, with or without its effect.

## What is claimed

Native claims: a destination is never overwritten; a staging failure leaves the
destination absent; a link failure is never a success and always removes the stage; a
stage is never written through a second name; the directory sync and the stage removal
each report their own outcome; a commit publishes at most once, and only to the destination
identity it authorized; an over-long name is refused before any operation.

Limits of these claims. The destination identity is a host value, and the path is not bound
to it: the CLI passes the same constant for both steps, so that check is constant against
constant there. The fsync calls in `StdStorage` (`sync_all` on the stage and on the
directory) are not observable by the tests, which use an in-memory store for the outcome
claims. Their presence is checked by reading the code, not by a mutant.

Trust boundary. The output directory must not be writable by another principal during
publication. A symlink placed at the staged name before the link is linked as a symlink,
so the published name would point at its target. Closing this needs a handle-level link,
which the platform does not offer here; it is a documented boundary, not a checked property.

## Acceptance

`crates/vdiff-host/tests/publish.rs` has nine tests: publish once and refuse to clobber,
with no stage left behind; refusal of an unauthorized destination with no filesystem
operation; staging faults, including a partial write; an existing stage that is not
removed by a failed create; link failures with and without effect, both ambiguous, with
the stage removed; directory-sync and stage-removal outcomes; a bare name that syncs `.`;
an over-long name refused up front; and a round trip on the standard filesystem in a
temporary directory.

`tools/mutations.py::publication_mutations` runs six mutants, each rejected by a panic in
`tests/publish.rs`: the exists outcome mapped to ambiguous, the directory sync ignored, the
failed-stage cleanup removed, the ambiguous cleanup removed, the destination binding disabled,
and the name limit disabled. The focused runner
`evidence/m1e-publish-runner.py` records the clean control, the control tests, the mutants,
the restore and the restored verify.

## Not in this slice

Crash durability beyond the directory sync is not claimed: the outcomes report what the
calls returned, not what survives a power loss. Stage files left by a crash are not
reclaimed by this publication.
