# M0 representation and policies

The development cycle is an independent Lean contract, safe Rust, Charon/Aeneas extraction of that Rust, then Lean refinement. Generated bodies are never hand edited.

`bytes-v1` compares bytes exactly. KEEP copies source bytes, DELETE consumes source bytes, INSERT copies literal bytes. All operations have positive length, and success consumes all source bytes. Cost counts inserted and deleted bytes. Adjacent same-kind operations are accepted by this M0 executor; wire canonicalization belongs to M1.

Semantic scripts contain literal values. An input-bound diff plan will refer to its input identities and ranges. The M0 patch program consists of operations plus its own immutable literal pool; INSERT ranges refer only to that pool. These are distinct representations. Diff plans and the VDP1 decoder do not yet exist.

The native API uses `usize` indices. There is no integer conversion in this API: invalid input ranges are rejected using subtraction before addition, including maximal values. VDP1's `u64` to native-width conversions belong to its decoder. The currently recorded extraction/build target is `aarch64-apple-darwin` with 64-bit pointers.

Error precedence within each operation is zero length, source/literal range, then output capacity. After all operations, incomplete source consumption is an error. Operations are checked in program order, so an error describes only the first failing operation. `OutputCapacity` does not imply that a larger buffer would succeed: with source `41`, the program `K:1,D:0` reports `OutputCapacity` for capacity 0 and `ZeroLength` for capacity 1. A failing operation performs no writes; earlier operations may have modified private staging. Callers must discard staging on error. Success preserves every output byte after the returned length.

Rust initially used one loop with enum matching and early returns. The pinned Aeneas version rejected its enum expansion. Moving the operation into a helper preserved the public semantics and extracted successfully; no hand model replaced the Rust function.

The subsequent reference solver policy is `dp-delete-first-v1`; tie-breaking is observable. VDP1 version 1 uses the 144-byte header and strict canonical payload specified in `verified-diff-patch-spec.md`. This ADR does not claim those later components are implemented.
