# M1d author report: specification foundation

Status: in progress. This is an author report, not an independent review or a
milestone-closure record. Rust checking/lowering, encoding, bounded payload
spooling, and finalization refinement are not implemented by this slice.

## Contract and proof claims

The representation and error precedence are fixed in
`spec/0005-m1d-plan-lowering.md`. `Spec/Plan.lean` defines a strict input-bound
reading separately from the executable checker. KEEP checks both ranges and
compares their actual contents. INSERT checks target bounds before taking its
bytes. Both inputs must be completely consumed. Canonicality is required, but
optimality is not: a fixture accepts delete-one/insert-one for an identity whose
optimal cost is zero.

Ten obligations were added to the proof map, all explicitly marked with no
Rust function or extracted model. Each has a separate proposition in
`Statements.lean` and a binding in `Contract.lean`. They cover:

- exact checker acceptance;
- strict reading's coverage and reconstruction;
- strict reading from coverage and reconstruction;
- strict validity of the M1c reference diff;
- preservation of the full semantic script by literal selection;
- reconstruction of the target by the lowered VDP1 document (`P-08` at
  specification level);
- exact payload length, `9 * span_count + inserted_byte_count`;
- document validity under caller quotas, representable fields, byte-valued
  literals, and a digest provider returning 32 bytes;
- strict decoding of the finalized document's encoding;
- document-event application to sufficient staging, producing the target and
  preserving the unused suffix.

The M1c strict-reading obligation is now discharged without treating
`planEdits` as a validity checker: `reads_of_coverage_meaning` uses coverage to
exclude truncation and reconstruction to recover equality of kept ranges.
`diff_valid` applies that result to `diff_covers`, `diff_meaning`, and
`diff_canonical`.

Digests remain function parameters. `DigestShape` says only that the result is
32 bytes, and does not assume or prove SHA-256 correctness. The tests use an
explicitly named toy provider to make source, target, and payload digest inputs
observable. The application theorem describes the already specified VDP1
events; it is not an M1d Rust encoder or checker refinement.

## Executed checks

- `cargo xtask test`: passed; the existing 13 Rust tests include the exhaustive
  65,025 binary input pairs. No Rust source changed in this slice.
- `cargo xtask verify`: passed; fresh extraction matches the checked-in model,
  fixtures are fresh, all project proofs rebuild, and all 69 proof-map
  obligations resolve to theorems.
- Lean audits: all 31 project modules imported; 4,312 declarations use only
  `propext`, `Classical.choice`, and `Quot.sound`.
- `conformance/plan.tsv`: 26 kernel-checked specification cases, seven accepted
  plans with pinned literal pools, exact payload bytes, finalized headers,
  reconstruction, and strict round trips. Rust consumption of this TSV is
  pending.

The M1d mutation section is `plan_spec_mutations` in `tools/mutations.py`, also
called by the full mutation suite. Its isolated execution uses a clean
`mutations.snapshot`, builds `VerifiedDiff.Proofs.Plan`, then runs each mutant,
its concrete witness, restored proof build, and unmutated control. The mutants
remove INSERT bounds, remove KEEP comparison, ignore the source remainder,
read INSERT literals from the wrong target cursor, and digest only literals
instead of the encoded payload. The isolated run's logs and results are in
`.work/m1d-foundation-mutations/`. The run passed all 21 steps: the clean
control, five required semantic rejections, five witnesses, five restored
proof builds, and five unmutated controls.

The complete historical mutation suite and `cargo xtask evidence` have not
been rerun for this checkpoint. No M1d independent review or review pin exists.
The previously closed milestones remain reproducible from their tags.

## Remaining milestone obligations

Implement an input-bound private Rust `ValidatedPlan`, exact byte checking and
lowering, the VDP1 encoder, bounded payload spooling, and header/digest
finalization. Extract and prove the Rust functions against these contracts;
consume the shared fixtures from Rust and add encoder/refinement mutations.
Add the policy-ID constant with detached result metadata, then obtain the
independent review and execute the full evidence run.

`tools/verify.py` targets M1d and records these pending implementation
obligations. Even a current review cannot mark the milestone closed while
that list is nonempty. The foundation passing technical checks does not earn
a completed M1d claim.
