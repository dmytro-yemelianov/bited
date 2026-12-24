# Source byte-access accounting

CUR-10 uses a ghost counter, separate from the older declared `Cost` profiles.
One event is one successful byte indexing read at Rust source level. Borrowed
slice views, slice lengths and scalar operations produce no such event. This
does not count CPU loads, instructions, cycles, stack size or allocated memory.

`scripts/generate-access-model` transforms the actual Aeneas-extracted decoder
loop bodies, u64 fast path and cursor read wrappers into `Metered` computations.
`Slice.index_usize` becomes `readByte`, which increments a Nat counter. Reviewed
scalar calls are lifted without charge. An unfamiliar call is rejected.
Reviewed byte-free callees are pinned by body digests in
`verification/mvck/access-model.json`; a changed callee requires review before
the model can regenerate. The checked-in ghost definitions are machine-generated.

Lean proves that erasing the counter recovers the extracted source behavior.
The fuel-based ghost scan equals the actual source loop on all valid states;
fuel is absent from production Rust. Bounds include errors, both decoding
policies and the u64 fast path before fallback scanning.

| Cursor operation | Maximum source byte reads |
|---|---:|
| Construction, position, remaining, remaining_bytes, take | 0 |
| read_u8 | 1 |
| read_u32 | 5 |
| read_u64 | 12 |

`cursorSequence_erases` links a finite metered sequence to the actual extracted
cursor lifecycle. `cursorSequence_reads` preserves validity and the original
input and bounds the total counter by the sum of the per-call budgets. This is
an upper bound: short reads, EOF and early failures can cost less. The twelve-read
u64 bound includes two preliminary reads followed by ten scan reads.

The accounting trust boundary includes the instrumentation transformer, the
reviewed byte-free call inventory and the Aeneas primitive-to-source event
mapping. Result erasure alone cannot validate the placement of counters. The
generation drift gate, mutation regressions and independent Rust source counter
probe provide additional checks of that mapping. They do not turn the compiler
or hardware into formally verified components.

`scripts/check-source-accesses` instruments the Rust byte access sites directly.
It checks finite decoder inputs and cursor entry positions, including failed
operations and slice-only calls. This execution evidence supplements the
universal Lean model theorems; it is not itself a universal proof.

The formal extraction target remains aarch64-apple-darwin with 64-bit usize.
WASI execution and RISC-V compilation are separate target evidence. These source
access theorems do not extend the formal target profile or prove timing bounds.
