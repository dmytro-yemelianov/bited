# MVCK research specification

- **Parent:** Verified Software Factory
- **Track:** RQ-07 Minimality, Compositionality, and Verified Reuse
- **Priority:** High
- **Version:** 0.1.0
- **Status:** Proposed
- **Primary technologies:** Lean 4, Rust and AI-assisted program synthesis

## Hypothesis and scope

A useful share of systems functionality may be constructible from small,
independently specified computational kernels. Reusing their contracts and
composition evidence may reduce the marginal cost of subsequent components.
The study measures implementation complexity, verification effort, trusted core,
maintenance, total cost and marginal cost. Source length is one descriptive
measurement; practical minimality is a tradeoff among these dimensions.

Bited is the initial binary representation and streaming case. A shortest Varint
representation theorem establishes wire-length minimality within that format.
Computational minimality requires comparisons among alternative decompositions,
primitive sets and implementations. A compact implementation found by experiment
must be described with that experimental scope.

## Research questions and required evidence

| Question | Required investigation | Initial bited contribution |
|---|---|---|
| RQ-07.1 Computational minimality | Compare source, semantic clauses, primitives, state, proof effort, runtime and trusted assumptions across decompositions | Shared unsigned core, typed adapters and fixed state provide an initial decomposition |
| RQ-07.2 Kernel discovery | Compare manual design with AI decomposition, slicing, specification mining, semantic matching and extraction on unseen tasks | Manual contract and implementation are a reference candidate |
| RQ-07.3 Compositional verification | Prove how assumptions, results, errors, state and resources combine; identify additional integration obligations | Signed adapters and stream lifecycle proofs demonstrate internal composition |
| RQ-07.4 Reuse economics | Compare independent code, conventional shared code, formal specifications and reusable verified compositions, including maintenance | Execution benchmarks exist; marginal engineering cost requires new data |
| RQ-07.5 Minimality and performance | Compare generic code and specializations, including caller code size and proof repair | Inlining, fixed-word length computation and bounded-buffer specialization are existing cases |

Stateful behavior enters E1 through incremental decoding and the cursor, and E2
through parser transactions. Concurrency, unsafe Rust, FFI and external I/O require
separate integration contracts and experiments. The safe, single-threaded pilot
cannot establish their compositional properties. Timer FFI in benchmark code
belongs to the measurement boundary, outside the codec proof scope.

## Kernel selection and taxonomy

A candidate needs an independent behavioral contract, a bounded scope, an explicit
trust boundary and at least one plausible external consumer. Admission records
successful and failed extraction attempts. A candidate expands only when an
application requirement or measured tradeoff justifies the expansion.

| Family | Candidate primitives | Pilot role |
|---|---|---|
| Binary representation | Varint, ZigZag, bit packing, endian conversion | Varint and ZigZag start E1 |
| Parsing | Cursor, checked bounds, sequencing, alternatives | Cursor and sequencing start E1/E2 |
| Streaming | Buffers, backpressure, incremental transitions | Existing integer state machine; backpressure is future work |
| State machines | Transitions, invariants, event processing | Reachability and terminal states support E1 |
| Serialization | Encoding, decoding, schema constraints | Integer and framed-record composition |
| Memory | Regions, ownership contracts, bounded allocation | Borrowed slices initially; allocation is future work |
| Concurrency | Queues, synchronization, scheduling | Separate future study |
| Cryptographic interfaces | Byte operations, constant-time contracts, state | Separate future study; bited has value-dependent length and branches |
| Protocols | Framing, sessions, message validation | First E2 adapter; protocol acceptance needs its own contract |
| Storage | Pages, indexing, transactions | Potential held-out consumer family |

The taxonomy is open. Splitting, merging or rejecting a family requires a recorded
reason and an assessment of affected contracts and consumers. No universal
instruction set is assumed.

## Integration into the factory

The registry participates in requirement analysis, implementation planning,
verification, validation and maintenance. Every component task first records its
required semantic clauses and target assumptions, then queries available contracts.
The resulting composition graph identifies reused evidence and new obligations.
The production record binds the implementation, proof closure and measurements.

```mermaid
flowchart LR
    R[Component requirements] --> M[Semantic matching]
    K[Kernel registry] --> M
    M --> G[Candidate composition graph]
    G --> O[Integration proof obligations]
    O --> I[Rust implementation and Lean proofs]
    I --> V[Validation and measurements]
    V --> C[Component evidence record]
    C --> K
    C --> E[Cost and maintenance evaluation]
```

Matching begins with reviewed manual decisions. A graph containing verified nodes
still needs edge obligations, composed postconditions and resource accounting.
Only checked composition evidence becomes reusable in later tasks. The
[registry contract](kernel-registry.md) specifies evidence identity and admission.

## Deliverables and acceptance

| Deliverable | Required output | Starting status |
|---|---|---|
| D1 Survey | Primary-source survey of computational minimality, verified libraries and compositional proof architectures, with explicit selection rationale | Research task; the codec's bibliography alone does not complete it |
| D2 Taxonomy | Versioned candidate families and formal selection/rejection criteria | Initial criteria above; revise after E2/E3 |
| D3 Registry architecture | Semantic records, schema, admission rules, compatibility and composition evidence | Specified in this package; service and matching implementation are future work |
| D4 Prototype specification | Lean/Rust binary core, cursor, errors, state and resource contracts | Existing codec plus proposed cursor/parser contracts |
| D5 Cross-domain design | Independent tasks, held-out applications, comparison groups and controlled budgets | Specified in the experimental protocol; executions pending |
| D6 Evaluation methodology | Correctness, performance, engineering cost, reuse and maintenance measurements | Specified in the experimental protocol; economic results pending |
| D7 Architectural recommendation | Evidence-based decision to adopt, narrow or reject factory-wide discovery and composition | Due after manual composition, transfer and maintenance evaluation |

The roadmap follows phases 0–5: survey; binary core; registry; manual composition;
cross-domain transfer and specialization; maintenance and marginal-cost evaluation.
Automated discovery starts only after manual reuse demonstrates measurable value
under the [experimental criteria](experiments.md). A negative result is a valid
deliverable when it identifies the boundary that failed.
