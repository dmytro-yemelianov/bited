# Frame/record composition prototype

Development 0.2.0 now includes a separate, unpublished `bited-mvck-parsers` package
under `experiments/mvck/parsers/`. It implements the frame and record contracts in
[binary-core.md](binary-core.md). The format is local to this experiment.

Both parsers operate on a temporary copy of the borrowed cursor and commit it
only on success. Errors preserve the entire entry cursor. A record frame error
retains its absolute position after the tag, while the enclosing record error
names record entry. Integer error consumption stays relative to its header.
The length checks preserve limit → usize representation → payload availability
precedence. The implementation borrows payloads and has no runtime dependency
other than bited, allocator use or unsafe code.

## Checked evidence

The independent Lean list/Nat model defines the length/payload relation and
sequencing. The extracted source refines that model, including errors and metadata.
Source totality proves the two defensive panic arms unreachable for valid cursors.
Additional theorems establish payload bounds, exact advancement, input preservation
and whole-cursor rollback. The formal profile remains the pinned 64-bit extraction
target. WASI executes the 32-bit length-representation cases; RISC-V is a compilation
check, not a second formal refinement profile.

| Obligation | Main evidence |
|---|---|
| FRM-01, FRM-04, FRM-05 | `read_frame_refines`, `read_frame_error_atomic`; independent ordered semantics |
| FRM-02, FRM-03 | `read_frame_success_extent`; cursor suffix/borrow contracts |
| FRM-06 | `frame_erases`, `read_frame_resource_contract`: at most 12 source byte reads |
| CMP-01, CMP-02 | `read_record_refines`, `read_record_error_atomic`, `read_record_success_extent` |
| CMP-03 | `record_erases`, `read_record_resource_contract`: at most 1 + 12 = 13 source byte reads |

Proofs are in `lean/Bited/Parsers/`. Their own inventory is `mvck_parsers` in
`verification/coverage.json`; the root Rust crate still has 48 explicit entry points.
Parser theorem names do not extend the root crate's Rust API.

The source bridge extracts the adapter with its actual bited dependency. Before
linking dependency names to the existing Lean kernel, it checks declaration token
identity and semantic attributes. Identifier boundaries are preserved; only layout
and external crate qualification are normalized. Rust source-name metadata is
excluded. Seven shared types and eleven shared function definitions must match.
Unknown declarations or changed bodies/attributes fail the gate. The bridge is
part of the translation trust boundary, not a semantic discovery engine.

The byte-access model is generated from the adapter definitions and delegates to
the existing cursor models. Result erasure and bounds are separate theorems;
source refinement supplies totality. Borrowed slice views add zero byte-indexing
events. Counters in the actual Rust source independently check frame/record reads
over the finite source-access corpus and cursor entry positions. No machine-load,
cycle, stack-size, constant-time or physical-pointer theorem is claimed. Borrow
aliasing and zero allocation are also checked in host/WASI execution tests.

Run:

```sh
python3 scripts/check-parsers
python3 scripts/check-source-accesses
python3 scripts/fuzz --target parsers
python3 scripts/benchmark-parsers
python3 scripts/verify --development
```

The parser tests use a separately written u128 arithmetic decoder and transaction
oracle, exercise all final header byte values, nonzero offsets, adjacent frames,
policy retries and 2,000 deterministic sequences of 64 operations. A separate
coverage-guided target runs 200,000 seeded ASan cases. Fuzzing and finite probes
supplement the universal model theorems.

## Performance pilot

The baseline implements the complete same result/error contract with a manual
offset and the same bited decoder. Tests compare both against the independent
oracle. It is an unverified integration baseline sharing a verified codec; it is
not the protocol's independently developed decoder arm or conventional-library arm.

Each paired run has 15 samples, alternating order, 16,384 rounds per sample and
1,024 attempts per round. Input construction is outside timing. Payloads are
borrowed without scanning. Failure cases retry unchanged state. Measurements
include loops and `black_box`; system noise and cache state are not controlled.

The initial cross-crate `inline` implementation made short successful records
about 1.8–1.9 times slower than the manual baseline. Forcing the three adapter
functions inline preserved the generated Lean files byte-for-byte. The final
comparison also forces the manual helpers inline, so both sides receive the same
hint. Frozen raw data are under `verification/mvck/measurements/`:

- `parser-composition-before-fusion.json`: initial settings, including the penalty.
- `parser-composition-after-inlining.json`: exploratory parser-only inlining; the
  unmatched baseline prevents an architectural speedup conclusion.
- `parser-composition-matched-inlining.json`: both sides forced inline.

| Input | Frame/manual median ratio | Record/manual median ratio |
|---|---:|---:|
| Empty payload | 0.979 | 1.027 |
| 8-byte payload | 0.972 | 1.019 |
| 127-byte payload | 0.994 | 0.877 |
| 128-byte payload | 0.574 | 0.525 |
| 1,024-byte payload | 0.568 | 0.524 |
| Truncated header | 1.036 | 1.070 |
| Overflow | 1.015 | 1.097 |
| Noncanonical header | 1.055 | 1.078 |
| Limit exceeded | 1.128 | 1.072 |
| Truncated payload | 1.026 | 1.043 |

Values below one favor composition in this run. Some error paths retain an
overhead; raw ranges show outliers. This single-host pilot does not establish
optimality, a universal speedup or acceptable instruction-cache/code-size costs
of forced inlining. The first run can be reconstructed by replacing the three
adapter `inline(always)` attributes with `inline` and removing the two manual
helper attributes, using the archived source hashes to check the reconstruction.

## Reuse and cost boundary

Frame proofs reuse the cursor's integer-read, remaining, take and position
contracts. Record proofs add tag sequencing and rollback while reusing the proved
frame contract. Resource reasoning reuses the byte and integer models; a generic
trace-bound/erasure rule separates new accounting from already-proved safety.
The obligation/dependency ledger is `verification/mvck/composition-ledger.json`.

Validation commands record wall time in `parser-checks.json`. Discovery,
implementation, proof-authoring and review effort were not prospectively logged
for this session. They remain unknown; no percentage of engineering savings or
proof-cost reduction is inferred from theorem counts, source size or timings.
The manual baseline was authored in the same session and is not an independent
controlled cost sample. A conventional-library baseline, independent specification
review, held-out applications, proof-maintenance trials and economic comparison
remain required. E2 has a functioning composition prototype, not a completed
research outcome. Registry records remain candidates.
