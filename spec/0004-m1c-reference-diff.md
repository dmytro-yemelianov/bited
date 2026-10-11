# M1c bounded reference diff

The reference solver computes a minimum insertion/deletion script over bytes (`bytes-v1`) with the `dp-delete-first-v1` traceback of section 7.1. Its independent contract is the M0 edit semantics. The script must reconstruct the target with `meaning`, and no script that reconstructs the target may cost less by `cost`. Section 3.3 places no restriction on the competitors: any `List (Edit α)` counts, not only scripts the solver could represent.

The specification has four parts:
- `dist a b` is the suffix-distance recurrence. It is `|b|` when `a` is empty and `|a|` when `b` is empty. With equal heads it is the distance of the tails. Otherwise it is one plus the smaller of the distances after deleting the source head and after inserting the target head.
- `trace a b` is the policy, one kind per transition. With equal heads it keeps. Otherwise it deletes when the delete successor's distance is at most the insert successor's, and inserts otherwise. When one side is exhausted, it inserts or deletes the rest.
- `diff a b` groups the transitions into canonical spans with M1a's `cons`.
- `planEdits b spans` is the semantic script of a diff plan that already covers its inputs (section 3.4). KEEP and INSERT advance a target cursor, and INSERT takes its bytes from the target. A KEEP's bytes come from the source, so reconstruction implies that the source bytes it keeps equal the target bytes. It is not a validity check: an INSERT longer than the remaining target is silently truncated. M1d's plan checker needs a strict reading that rejects a KEEP or INSERT past the target.

The proved properties are:
- **Reconstruction** (`diff_meaning`, `P-02`): `meaning a (planEdits b (diff a b)) = some b`.
- **Minimum cost** (`diff_optimal`, `P-03`): for every `Q` with `meaning a Q = some b`, `cost (planEdits b (diff a b)) ≤ cost Q`. The cost of the script is `dist a b`, and `dist_minimal` shows that `dist` is the minimum. The policy's successor comparison therefore compares true minimum remaining costs.
- **LCS identity** (`dist_lcs`): every common subsequence `s` satisfies `2|s| + dist a b ≤ |a| + |b|`, and the symbols the policy keeps attain equality. This is section 3.3's `D = n + m - 2·LCS`, with LCS defined by `List.Sublist` rather than by a recurrence.
- **Exact coverage** (`diff_covers`): the KEEP and DELETE counts sum to `|a|`, and the KEEP and INSERT counts to `|b|`. With it, no span runs past either input. That the spans are a valid plan under M1d's strict reading is for M1d to prove once it defines that reading; agreement of the kept bytes still rests on reconstruction.
- **Canonical output** (`diff_canonical`), and at most `|a| + |b|` spans (`diff_length_le`).

Keeping equal heads is always optimal: `dist (x :: a) (x :: b) = dist a b`, and `dist` is the minimum. So "keep equal symbols when that transition is optimal" is the same as keeping whenever the heads are equal. `trace_cons_cons` states the policy as an equation. Golden fixtures pin concrete scripts. They include section 7.4's `ab -> bb`, which gives `D:1,K:1,I:1` where suffix trimming would give `D:1,I:1,K:1`. Both scripts cost two, so cost alone cannot distinguish them.

The Rust entry point is `diff(source, target, table, out)`:
- `table` is caller-provided workspace holding the `(n + 1)(m + 1)` suffix distances, and the solver does not allocate. The solver accepts any table at least that long, and `cells(n, m)` returns the count. A count that does not fit in `usize` is `Workspace`.
- Section 7.1's configurable cell limit, enforced before allocation, is a caller obligation that M1c does not cover. A caller compares `cells(n, m)`, or its byte size, with its configured limit before allocating the table. The byte size needs another multiplication outside the verified code. M1e's admission carries this obligation.
- `diff` checks the table first, before any work. A short table returns `Workspace` and leaves `out` untouched.
- It then fills the table bottom-up and traces from `(0, 0)`, appending each transition to `out` and extending the last span when the kind repeats.
- `OutputCapacity` is exact: the canonical script has more spans than `out`. `n + m` spans always suffice. On this error `out` holds partial spans, which callers discard. Success returns the span count `k` and leaves `out[k..]` unchanged. The table's contents afterwards are unspecified.

`diffBounded` states this outcome, and `diff_refines` proves it for every represented input with no precondition, so the solver cannot panic, overflow or diverge. `diff_success` instantiates it for a large enough table and output, and `diff_sound` gives the properties of every success. `diff_rejects` states both errors declaratively, and `diff_terminates` and `cells_count` complete the API.

Arithmetic is safe without further checks. Every index is below `(n + 1)(m + 1) ≤ table.len() ≤ usize::MAX`, and every distance is at most `n + m`. The loops carry the start of the current row instead of multiplying, so the only multiplication is in `cells`, after a division check. Cell `(i, j)` is at `i * (m + 1) + j`. Fill and trace advance the row start by `m + 1`.

The solver lives in `vdiff-check` as module `dp`, not in a separate `vdiff-engine` crate (section 11.1). The pinned Aeneas gives an extracted enum's `Discriminant` instance a global name derived from the type's last name component, such as `instDiscriminantKindIsize`. Two models that each include `vdiff_contracts::span::Kind` therefore cannot be imported into one Lean environment. A facade crate that only re-exports both crates extracts nothing. Until the extraction of several crates is settled, one crate keeps one model. Moving `dp` later is a rename. It must happen before the M1e kernel depends on `vdiff-check`, because section 11.1 forbids the kernel depending on the engine. The plan's M1e row carries this obligation. The solver shares no state with the checker modules; it reuses only `same_kind`. The error type `DiffError` is in `vdiff-contracts`.

M1c excludes four things:
- **Configured-limit admission** and allocation of the table are a caller obligation (above). M1e's admission carries them.
- **Fuel and sliced execution** (section 5.3) belong to M1e's kernel. The fill and trace helpers are the units a sliced driver would step. The work is `(n + 1)(m + 1)` cells plus at most `n + m` transitions.
- **Lowering** spans to VDP1 or the M0 patch program belongs to M1d. Tests lower to the M0 program to check reconstruction, without a proof claim.
- **Prefix and suffix trimming** stay disabled (section 7.4).

The tests:
- run all 65,025 pairs of binary sequences of length at most seven (section 14.1). For each pair they check canonical output, reconstruction through the verified M0 applier, and cost `n + m - 2·LCS` against an LCS oracle that enumerates every subsequence;
- compare every golden script;
- check exact output capacity and that the workspace check precedes any work.

The gates are milestone M1c. The reviewed files add this ADR, `Spec/Diff.lean`, `DiffError`, the solver tests and the golden fixtures.
