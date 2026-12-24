# M1e byte diff and apply workflows, and the `vdiff` CLI

Status: implementation slice; M1e remains open.

## Decision

`vdiff_host::workflow` provides the two byte workflows, and the `vdiff` binary
(`crates/vdiff-cli`) runs them on files. Each takes the artifact identity and the
destination identity from the host, and returns a `Committed` token that only
`publish` (ADR 0022) consumes.

`diff(source, target, policy, identity, destination)` runs the verified job pipeline
under one coordinator ledger. It admits the reference workspace under the policy's
quotas, initializes it to completion, runs the reference diff to completion, checks the
spans, copies the checked spans out of the job, checks the exact `encoding::storage`
document size against `max_patch` before allocating staging, encodes into that buffer,
digests the source, the target and the payload with the native
SHA-256 (ADR 0020), and finalizes the header. It then applies the produced patch with the
verified streaming decoder and applier, checks all three digests, and requires the result
to equal the target. Replay and the final byte comparison use the remaining computation
pool of the same coordinator, without creating another ledger or commit token. Fuel
exhaustion during replay remains a typed budget refusal. Only then does the lifecycle commit (ADR 0021). The lifecycle admits
the expected length, seals the length actually produced, validates with that check, and
authorizes the destination.

`apply(source, patch, policy, identity, destination)` parses the little-endian header,
bounds the declared sizes by the policy, and checks the source digest and the payload
digest before the verified applier runs. It requires the target digest before the
lifecycle validates and commits, so a mismatch is `TargetDigest` and nothing is committed. A
wrong source is refused before any byte is written.

Standalone `apply` owns a ledger admitted from `total_fuel` and `cleanup_fuel`, with the
cleanup allowance protected from computation. The native adapter reserves before each
operation and settles afterwards: one unit per byte hashed, initialized, decoded or copied; one per applied
event; and one per digest finalization or decoder finish. Digest updates contain at most
4096 bytes. The decoder receives one byte per step, so a malformed byte is charged even
when decoding fails, and literal events contain one byte. KEEP copies reserve their
whole span's cost before copying. Output initialization is admitted before reserving its
buffer; a failed allocation settles zero work and releases the grant. Replay comparisons
charge each byte actually compared. An exhausted allowance yields no committed value, including with zero fuel.
These are native orchestration claims over the existing verified primitives, tested
here; the host adapter itself is not extracted or given a new refinement theorem.

## Policy

`Policy::standard()`: 64 KiB per input, a 1 MiB patch, at most 4 Mi reference cells,
65536 spans, 64 MiB of reference storage, a total budget of 2^32 units and a cleanup pool
of 4 Mi cells (`1 << 22`, equal to the cell quota). The quotas are inclusive. The reference table holds `(n + 1) * (m + 1)` cells, so
the cell quota is the effective bound on the pair of input lengths. About 2 KiB per input
reaches it, not 64 KiB; the 64 KiB ceiling is a per-input check that the cell quota
dominates. A refusal by the cell quota is reported as a workspace quota refusal, which
names the quota kinds but not their values. The reference diff is quadratic, so no
optimized engine is part of M1e.

## CLI

`vdiff diff <source> <target> <patch>` and `vdiff apply <source> <patch> <target>`. Arguments
are taken as OS strings, so a non-UTF-8 argument is a usage error, not a panic. Inputs are
read within their limits, and a file over its limit is refused without being read in full.
Each run takes one identity from a fresh issuer, so identities are not reused within a run
and are not persisted across runs. The CLI authorizes one destination, identity 1, for
its output.

Exit codes: 0 written; 1 refused by a policy limit or a workflow step (the message names
the step); 2 usage or I/O error; 3 the destination already exists, so nothing was written;
4 written but not fully confirmed (the directory sync failed, or a staged name could not be
removed); 5 not written and not confirmed (staging failed, or the link was ambiguous).

## What is claimed

Native claims, tested end to end: a patch made by `diff` applies to its source and gives
the target, and the lifecycle is committed; a wrong source, a corrupted payload, a wrong
target digest and a truncated patch are each refused with a typed error; empty inputs
round-trip; the input limit is inclusive; the cell quota and the budget are typed
refusals; the CLI writes nothing on any refusal and never overwrites; a bare output name is
published with a durable outcome; a non-UTF-8 argument exits without a panic.

The verified parts reused here are the reference diff, the checking phase, the encoding
spool and finalization, the digest scan and the lifecycle, all proved in earlier slices.
The SHA-256 provider is the host assumption of ADR 0020. No new Lean obligation is added.

## Acceptance

`crates/vdiff-host/tests/workflow.rs` also checks every insufficient budget and exact
budget equality for a KEEP/DELETE/INSERT patch, protected cleanup fuel, exhaustion in
diff replay, patch-quota admission before encoding and equality, and literals spanning
digest chunk boundaries. `crates/vdiff-cli/tests/cli.rs` has
seven: the binary on real files with no-clobber, a wrong source and a truncated patch
writing nothing, an oversized input, missing files and usage, a bare output name, and a
non-UTF-8 argument. `tools/mutations.py::workflow_mutations` runs ten mutants, each
rejected by a panic in `tests/workflow.rs`: the source digest check disabled, the payload
digest check disabled, the target check made vacuous, the inclusive input limit made
exclusive, the digests handed to finalization swapped, and the diff gate disabled together
with a payload corruption, apply charging nothing, replay charging nothing or resetting
its budget, and the patch quota being bypassed. The source-digest test uses a wrong source of the same length, so only the source digest
reports `SourceDigest`, and it does so before the applier runs.

The diff gate is not killed by disabling it alone. With a correct engine the replay never
fails, so the gate changes no test outcome. Its effect shows only when the engine is faulty,
which is why the gate is paired with a corruption in the mutant that it would refuse. The focused runner
`evidence/m1e-workflow-runner.py` records the clean control, the control tests, the mutants,
the restore and the restored verify.

## Not in this slice

- The cleaning phase runs for `diff`, which clears the reference table through the cleanup
  pool before the lifecycle commits (ADR 0024). `apply` has no reference table, so it has
  nothing to clean.
- Inputs are held in memory as bounded snapshots. Spooling staged bytes to files, and
  native file storage for inputs, are not implemented; that scope decision is ADR 0025.
- Identities are not persisted across runs.
- The full historical mutation suite and the independent review remain part of the M1e goal.
