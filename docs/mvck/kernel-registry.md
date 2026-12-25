# Verified Kernel Registry contract

- **Version:** 0.1.0
- **Status:** Proposed architecture and evidence format

The initial registry is a version-controlled collection of records and checked
artifacts. Manual semantic matching precedes automation. A hosted service and
automated composition search require evidence that manual reuse is valuable.

## Semantic identity and compatibility

A semantic identifier names an operation and its behavioral family. The initial
candidate identifiers include `mvck.binary.uvarint.u64.prefix.canonical` and
`mvck.parsing.cursor.borrowed.atomic`. Identifiers are provisional until contract
review. `contract_version`, implementation package version and record schema version
are separate identities. An immutable record is addressed by its content digest;
the semantic identifier and contract version alone do not select an implementation.

Contract clauses describe representation, domains, success, errors, state effects,
resources and assumptions. A candidate is compatible with a requirement only when
the caller establishes its preconditions and the candidate's guarantees imply the
required guarantees under the selected profile. The review records these
implications or the proof obligations needed to establish them.

Canonical and bounded-noncanonical decoders have distinct accepted languages.
Prefix and exact decoders have distinct suffix contracts. Signed ZigZag differs
from signed LEB128. Matching names, Rust signatures, hashes or shared valid-input
examples cannot establish semantic compatibility.

An observable behavioral change creates a new contract version and triggers
consumer compatibility review, even if it only strengthens rejection conditions.
Implementation changes preserving the full contract retain its version and obtain
new implementation/evidence digests. Assumption, target and resource-model changes
require explicit revalidation. A theorem with the same name and a different
statement is changed evidence.

## Kernel records

The [JSON Schema](../../verification/mvck/kernel-record.schema.json) uses
[JSON Schema Draft 2020-12](https://json-schema.org/draft/2020-12/json-schema-core).
It checks record structure and admission prerequisites. Semantic review and proof
checking are additional required checks. Schema validation never confers proof.

| Field | Meaning |
|---|---|
| `semantic_id`, `contract_version`, `family` | Semantic identity independent of package naming; family labels remain extensible |
| `stage` | Candidate, qualified or revoked; qualified applies only to the recorded claims and profiles |
| `contract` | Specification artifact, parameters, preconditions, postconditions, errors and state effects |
| `assumptions` | Logical, translation, target and runtime assumptions |
| `implementation` | Rust crate/version, commit, working-tree flag and input digests; null for a proposal |
| `proofs` | Exact Lean declarations and source digests; proof checking also binds statements and compiled closure |
| `resource_contract` | Accounting domain, claimed bounds and known exclusions |
| `targets` | Separate formal, execution and compilation support claims per architecture |
| `dependencies` | Required semantic contract versions and assumption compatibility |
| `evidence` | Typed results; passed results require a hashed report |
| `qualification` | Hashed admission decision report, present only after the decision is checked |
| `limitations` | Unsupported behavior, scope and remaining gaps |

All paths are relative to the repository or unpacked evidence workspace, and must
resolve inside that workspace. Digests use SHA-256 over exact bytes. Validators
reject missing files, escaping symlinks, duplicate semantic dependencies and
mismatched digests. The schema's path syntax is only an initial lexical check.

When working_tree_dirty is true, source_commit identifies the parent commit and
the input digests identify the development snapshot. Qualified records require a
clean committed implementation whose files match that commit.

The [u64 candidate](../../verification/mvck/candidates/uvarint-u64-canonical.json)
and [cursor candidate](../../verification/mvck/candidates/cursor.json) catalogue
the development source and theorem references as declared evidence. Both remain
candidates pending admission. Cursor CUR-10 has scoped metered source byte-read
bounds; the instrumentation inventory is part of its accounting trust.

## Admission and revocation

Admission requires a reviewable decision report binding the semantic identifier,
contract version, specification, implementation, evidence digests and target claims.
The final record points to that report. The registry index then hashes the final
record. The decision report does not hash the final record that references it,
avoiding a digest cycle; admission checks that their shared fields agree exactly.

The admission workflow must:

1. Validate structure and resolve all source/artifact identities. Pin the
   specification, toolchains, primitive models and dependency compatibility.
2. Independently review the semantic clauses, assumptions, errors and target scope.
3. Regenerate the Rust-derived model and check byte identity with the proved model.
4. Build the proof closure, verify every declared theorem and statement digest,
   audit transitive axioms and replay stored proofs with the pinned checker.
5. Run independent-oracle, property, differential and required target tests; bind
   fuzz configuration and outcomes. Preserve failing cases.
6. Record performance distributions, compiler settings, caller code size and
   limits. Verify resource theorems against their stated accounting domain.
7. Check archived-source linkage and issue the decision for the listed profiles.

The schema requires passed evidence categories for qualified records; the workflow
must additionally verify their reports, input coverage and results. A resource
claim about Rust source accesses requires source-access evidence. A theorem about
reference consumption cannot substitute for it. Qualification may state that
resource refinement is unavailable, but composition cannot use an unavailable bound.

Revocation preserves the old record and records its reason and affected consumers.
Factory tasks must exclude revoked evidence and recheck dependent compositions.
Historical execution support cannot be silently promoted to formal target coverage.

## Composition records and engine

An initial composition record is a reviewed artifact with these required fields:
composition identifier/version; independent requirement clauses; node record
digests and implementation identities; edges with data/state transfers; assumption
implications; new obligation IDs; exact theorem statements and evidence; target
profile; resource accounting domain; integration cost and maintenance dependencies.
Its machine schema is finalized after the first manual composition in phase 3.

| Step | Required output |
|---|---|
| Match requirements | Candidate contracts and an explicit compatibility decision per required clause |
| Find missing capabilities | Unmet clauses, adapters and new kernels with stable obligation IDs |
| Construct graph | Pinned nodes and data, state, error and resource edges |
| Generate obligations | Preconditions at each call, frame conditions, error/state behavior and composed postconditions |
| Produce implementation | Rust source with an extraction mapping for every explicit adapter entry point |
| Validate | New integration proofs, source linkage and execution evidence |
| Measure | Runtime, code size, new engineering/proof cost and discovery cost |
| Record reuse | Reusable composition evidence with explicit consumer assumptions |

For `tag ++ frame`, the graph connects byte cursor, u64 length decoder, length
limit, checked conversion and slice extraction. The edges must establish valid
positions, header consumption bounds, payload availability and whole-record
rollback. A checked node provides its contract; it does not discharge these edges
merely by appearing in the graph.

Semantic correctness, source access cost, allocation, target execution and measured
speed have distinct evidence paths. Shared state, aliasing, concurrency, unsafe
operations, FFI and I/O require explicit additional contracts when introduced.
The initial planner must return unresolved obligations rather than silently adding
assumptions to make a composition appear verified.
