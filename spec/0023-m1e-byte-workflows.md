# M1e byte diff and apply workflows, and the `vdiff` CLI

Status: implementation slice; M1e remains open.

## Decision

`vdiff_host::workflow` provides the two byte workflows, and the `vdiff` binary
(`crates/vdiff-cli`) runs them on files. Publication is the caller's, through the
no-clobber `publish` of ADR 0022.

`diff(source, target, policy)` runs the verified job pipeline under one coordinator
ledger: admit the reference workspace under the policy's quotas, initialize it to
completion, run the reference diff to completion, check the spans, copy the checked
spans out of the job, encode into a buffer sized exactly by `encoding::storage`, digest
the source, the target and the staged payload with the native SHA-256 (ADR 0020), and
finalize the header. Before the lifecycle commits, the produced patch is decoded and
applied again, and the result must equal the target. A failed replay is `Rejected` and
nothing is committed.

`apply(source, patch, policy)` parses the little-endian header, bounds the declared
sizes by the policy, and checks the source digest and the payload digest before the
verified applier runs. It then checks the target digest of the produced bytes. Only
after all three digests match does the lifecycle commit the target. A wrong source is
refused before any byte is written.

Both workflows commit through the lifecycle of ADR 0021: admit, seal the length, validate,
authorize the one destination, commit.

## Policy

`Policy::standard()`: 64 KiB per input, a 1 MiB patch, at most 4 Mi reference cells,
65536 spans, 64 MiB of reference storage, a total budget of 2^32 units and a cleanup
pool of 4096. The quotas are inclusive. The reference diff is quadratic in input
length, so the cell quota bounds its work and its memory. Larger inputs need the
optimized engine, which is not part of M1e.

## CLI

`vdiff diff <source> <target> <patch>` and `vdiff apply <source> <patch> <target>`. Inputs
are read within their limits, and a file over its limit is refused without being read
in full. Exit codes: 0 written; 1 refused by a policy limit or a workflow step (the
message names the step); 2 usage or I/O error; 3 the destination already exists, so
nothing was written; 4 written but not fully confirmed (the directory sync failed, or a
staged name could not be removed); 5 not written and not confirmed (staging failed, or
the link was ambiguous).

## What is claimed

Native claims, tested end to end: a patch made by `diff` applies to its source and gives
the target, and the lifecycle is committed; a wrong source, a corrupted payload, a wrong
target digest and a truncated patch are each refused with a typed error; empty inputs
round-trip; the input limit is inclusive; the cell quota and the budget are typed
refusals; the CLI writes nothing on any refusal and never overwrites.

The verified parts reused here are the reference diff, the checking phase, the encoding
spool and finalization, the digest scan and the lifecycle, all proved in earlier slices.
The SHA-256 provider is the host assumption of ADR 0020. No new Lean obligation is added.

## Acceptance

`crates/vdiff-host/tests/workflow.rs` has ten tests. `crates/vdiff-cli/tests/cli.rs` runs
the built binary on real files in five cases: round trip with no-clobber, a wrong source,
a truncated patch, an oversized input, and missing files and usage. `tools/mutations.py::
workflow_mutations` runs four mutants, each rejected by a panic in `tests/workflow.rs`: the
source digest check disabled, the payload digest check disabled, the target digest check
disabled, and the inclusive input limit made exclusive. The focused runner
`evidence/m1e-workflow-runner.py` records the clean control (the project verify), the control
tests, the mutants, the restore and the restored verify.

A mutant that disables the replay in `diff` is not used: no input can expose it without a
faulty engine, so it would be unkillable by the tests and would prove nothing.

## Not in this slice

- The cleaning phase is not run. The staged buffer is the output, and the reference
  workspace is private and dropped with the job. The scrub discipline of ADR 0016 is not
  applied to it, which is a gap to close before closure.
- Inputs are held in memory as bounded snapshots. Spooling staged bytes to files, and
  native file storage for inputs, are not implemented.
- The full historical mutation suite, the independent review, the review pin and the local
  `m1e` tag remain part of the M1e goal.
