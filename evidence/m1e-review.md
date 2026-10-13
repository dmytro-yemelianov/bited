# M1e author's report

Status: the author's map for the independent reviewer. It is not evidence, it does not
close M1e, and the reviewer should verify each claim against the code and the proofs.

## Slices in this session

| Commit | Slice | ADR |
| --- | --- | --- |
| 4fd00f4 | Header finalization as a bounded unit under the coordinator | 0019 |
| bb28f4c | Native SHA-256 digest provider for the closed and streaming contracts | 0020 |
| d2cad32 | Pure commit lifecycle with proved single-use commit and cutoff | 0021 |
| 4bfaf6e | Native no-clobber publication with explicit outcomes | 0022 |
| c1a7778 | Byte diff and apply workflows and the `vdiff` CLI | 0023 |
| cff2ecc | Formatting of the lifecycle kernel tests | - |

Earlier M1e slices (ADRs 0005 to 0018, from `a4969e7` and before) are in HANDOVER.

## Where each claim is checked

- Lean, proof-map rows `encode-finalize-header` and `encode-finalize-short`, bound in
  `Statements` as `FinalizeHeaderRefines` and `FinalizeShortRefines`.
- Lean, proof-map rows `lifecycle-*`, bound in `Statements` and `Contract`: the extracted
  step and admit refine `Spec.Lifecycle`; commit needs authorization and binds; cancel is
  allowed only before authorization and is cut off after it; a committed lifecycle is
  final; authorization needs validation; validation needs a seal; a seal issues the next
  identity below the bound; exhaustion is typed.
- Native, no Lean obligation: SHA-256 against the FIPS vectors, Python `hashlib` boundary
  digests, streaming partitions, and the encoded header (`crates/vdiff-host/tests/sha256.rs`);
  publication under fault injection and on the real filesystem (`tests/publish.rs`); the
  byte workflows end to end (`tests/workflow.rs`); the binary on real files
  (`crates/vdiff-cli/tests/cli.rs`); the pure lifecycle transitions (`crates/vdiff-kernel/tests/lifecycle.rs`).
- Mutants for each slice, in `tools/mutations.py`, each rejected by a Lean goal or a
  native test: `finalize_*`, `sha256_mutations`, `lifecycle_mutations`,
  `publication_mutations`, `workflow_mutations`. Focused runs are in `evidence/m1e-*.json`.

## Decisions the reviewer should challenge

1. The SHA-256 is hand-written, with no external crate (ADR 0020). `tools/verify.py` pins
   `vdiff-host`'s dependencies to its inward path crates. A pinned `sha2` was built and
   withdrawn for that reason. Adopting a crate would be a policy change to `NATIVE_CRATES`.
2. The lifecycle has no shared trace fixtures (ADR 0021). Its claims are universal, and
   the native table tests cover the transitions. This departs from the ADR 0012 convention.
3. Publication's outcomes (ADR 0022). `Ambiguous` means a link failed for a reason other
   than existence, and the destination may exist. `PublishedNotDurable` means only that the
   directory sync failed. Crash durability beyond that is not claimed.
4. The byte workflows (ADR 0023) do not run the cleaning phase. The staged buffer is the
   output, and the reference workspace is dropped with the job, so ADR 0016's scrub
   discipline is not applied to it. This is listed as pending.
5. The standard policy (ADR 0023): 64 KiB inputs, a 1 MiB patch, at most 4 Mi reference
   cells, 65536 spans, 64 MiB of reference storage, a total budget of 2^32 and a cleanup pool
   of 4096. These are product choices and can be changed in `Policy::standard`.
6. The pending list in `tools/verify.py` was reduced. Removed as satisfied: job-wide
   snapshot/staging and native file storage (inputs are bounded in-memory snapshots, and
   the only file-backed step is the staged publication); the streaming digest contract
   (native provider, coordinator digest tests); the lifecycle (ADR 0021); publication and
   the CLI (ADRs 0022 and 0023). Still pending: the cleaning phase, and the full mutation
   evidence and independent review.

## Known gaps

- The cleaning phase is not run by the byte workflows (decision 4).
- The reference diff is quadratic. The standard policy bounds it, and no optimized engine is part of M1e.
- Staged bytes are not spooled to a file, and inputs are read into memory within their limits.
- Durability beyond the directory sync is not claimed. The outcomes report what the calls returned.
- The end-to-end diff replays its own patch, so a faulty engine would be caught only by that replay, not by a dedicated mutant.

## How to check

- `python3 tools/verify.py verify`: extraction, the full Lean build, the axiom audit and coverage.
- `cargo fmt --all -- --check` and `cargo test --workspace --locked --no-fail-fast`.
- The focused runners in `evidence/m1e-*-runner.py` regenerate each slice's evidence.
