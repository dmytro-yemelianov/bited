# Binary core and parser contracts

- **Version:** 0.1.0
- **Status:** CUR-01–CUR-10 and FRM/CMP prototype proofs implemented; controlled E2 evaluation pending

Existing Varint, ZigZag, decoding policy, error precedence and stream lifecycle
contracts remain those of [VVZ-SPEC-0.1.0](../specification.md). Its pinned 351
fixtures remain unchanged. New fixtures supplement them.

## Bounded cursor

The cursor holds an immutable borrowed slice and a private position. The initial
implementation uses safe Rust, `no_std`, fixed storage and no allocation. It needs
no new runtime dependency. Concurrency and external I/O remain caller concerns.

Cursor interface summary; implementation is in src/cursor.rs:

```rust,ignore
pub struct Cursor<'a> { /* private input and position */ }

pub struct CursorError {
    pub offset: usize,
    pub kind: CursorErrorKind,
}
pub enum CursorErrorKind {
    Insufficient { requested: usize, remaining: usize },
    Decode(DecodeError),
}

impl<'a> Cursor<'a> {
    pub fn new(input: &'a [u8]) -> Self;
    pub fn position(&self) -> usize;
    pub fn remaining(&self) -> usize;
    pub fn remaining_bytes(&self) -> &'a [u8];
    pub fn read_u8(&mut self) -> Result<u8, CursorError>;
    pub fn take(&mut self, count: usize) -> Result<&'a [u8], CursorError>;
    pub fn read_u32(&mut self, policy: DecodePolicy)
        -> Result<Decoded<u32>, CursorError>;
    pub fn read_u64(&mut self, policy: DecodePolicy)
        -> Result<Decoded<u64>, CursorError>;
}
```

Write the abstract state as `(input, p)`, with `0 <= p <= input.len()`.
Every public operation preserves the input and this invariant. All failures leave
the complete cursor unchanged. `offset` always names the position at which the
failed operation began. No public setter can construct an invalid position.

| Operation | Success | Failure |
|---|---|---|
| `new(input)` | Position 0 | Infallible |
| `position()` | Returns `p` | Infallible |
| `remaining()` | Returns `input.len() - p` | Infallible |
| `remaining_bytes()` | Returns `input[p..]` | Infallible |
| `take(n)` | If `n <= remaining`, returns `input[p..p+n]`, advances by `n` | Otherwise `Insufficient { requested: n, remaining }` |
| `read_u8()` | Returns the next byte, advances by 1 | Empty suffix gives `Insufficient { requested: 1, remaining: 0 }` |
| `read_uW(policy)` | Returns exactly `decode_uW(input[p..], policy)` and advances by its `consumed` | Wraps the exact codec error in `Decode`, including its relative `consumed` |

`take(0)` succeeds at every valid position, including EOF, and returns an empty
slice. A request of `usize::MAX` is checked against remaining capacity before
addition. Prove `p+n <= input.len()` before computing `p+n`.

Decoder consumption and cursor advancement have different meanings on failure.
For `80 00` under canonical policy, the nested error is `NonCanonical` with
`consumed = 2`; the cursor position is unchanged. For an empty suffix, the nested
error is `Truncated` with `consumed = 0`. The caller decides whether to retry,
skip a frame or stop parsing. No operation performs implicit resynchronization.

The decoder's canonical flag, width checks and error precedence are preserved.
An arbitrary suffix after the first valid integer does not affect its result.
Returned slices borrow the original immutable input, with no copy or lifetime
extension beyond that input.

## Cursor proof obligations

| ID | Required statement |
|---|---|
| CUR-01 | Construction establishes `p = 0` and `p <= input.len()` |
| CUR-02 | Observers return the abstract position and suffix and preserve state |
| CUR-03 | Successful `take` returns the specified bytes and exact next position |
| CUR-04 | Failed `take` reports exact requested/remaining values and preserves state |
| CUR-05 | `read_u8` refines the one-byte cursor transition, including EOF |
| CUR-06 | Each integer read composes the existing decoder theorem with a checked position update |
| CUR-07 | Every failure preserves state and exposes the specified error and relative consumption |
| CUR-08 | Every finite sequence of public calls preserves reachability and checked arithmetic/access |
| CUR-09 | Borrowed contents and suffix framing are preserved; no output or input byte writes occur |
| CUR-10 | Resource bounds account for every source byte access, including decoder fast-path reads |

The Lean reference cursor uses a byte list and Nat position, with an explicit
validity predicate. The extracted methods refine its independent transitions.
CursorLifecycle proves whole-state rollback and totality for every finite public
call sequence after construction. Its proofs discharge private-state validity for
reachable cursors. CUR-01–CUR-09 have functional proof families. CUR-10 uses a
separate mechanically instrumented byte-read model with result erasure and
universal sequence bounds. See [source-access accounting](source-access-model.md)
for the event definition, primitive mapping and additional trust inventory.
It does not turn declared word-operation charges into exact traces or timing bounds.

## Frame parser

The first composition adapter parses one integer length followed by that many
payload bytes. Its format is local to this experiment. External protocol
compatibility requires a separate specification.

The adapter lives in a separate, non-published experimental Rust package under
`experiments/mvck/parsers/`. It depends on the cursor and codec. Its extracted
definitions and Lean integration proofs have their own inventory; a theorem
about the root crate does not cover the adapter automatically.

```rust,ignore
pub struct Frame<'a> {
    pub payload: &'a [u8],
    pub header_len: usize,
    pub canonical_length: bool,
}
pub struct FrameError {
    pub offset: usize,
    pub kind: FrameErrorKind,
}
pub enum FrameErrorKind {
    Length(DecodeError),
    LimitExceeded { length: u64, limit: u64 },
    LengthNotRepresentable { length: u64 },
    TruncatedPayload { declared: u64, available: usize },
}
pub fn read_frame<'a>(cursor: &mut Cursor<'a>, max_payload_len: u64,
    policy: DecodePolicy) -> Result<Frame<'a>, FrameError>;
```

The entire call is atomic with respect to cursor state. Errors report its entry
position, including when the failure occurs after a successfully decoded header.
One implementation strategy creates a temporary cursor over `remaining_bytes()`,
performs the speculative reads there, and advances the original cursor once with
`take(temporary.position())` after all checks succeed. Prove that the commit cannot
fail. Temporary positions are relative to the entry suffix; error offsets must be
rebased to the original input with a proved bounded addition. Nested codec
`consumed` remains relative to its own header attempt.

The parser performs these decisions in order:

1. Decode a u64 prefix from the entry suffix using the selected policy. Preserve
   codec errors and their relative header consumption in `Length`.
2. Reject `length > max_payload_len` with `LimitExceeded`.
3. Convert the length to `usize` with a checked conversion. Failure gives
   `LengthNotRepresentable`.
4. Compare the converted length with the bytes remaining after the header.
   Insufficient bytes give `TruncatedPayload` with that post-header availability.
5. Return the borrowed payload and header metadata, then commit the cursor position
   after the payload. Preserve the following suffix.

The limit check precedes platform conversion even when both would fail. A zero
length succeeds with an empty payload. The maximum u64 length may pass a caller's
limit and still fail conversion on a 32-bit target. That target-specific error is
an explicit adapter behavior, while integer wire decoding remains width-independent.
Bounds checks use subtraction before addition, avoiding unchecked
`header_len + payload_len` or `position + header_len + payload_len`.

The parser neither allocates from the length nor scans payload contents. It
cannot treat the configured maximum as proof that the supplied payload exists.
Repeated calls parse adjacent frames. EOF between frames is decided by the caller;
calling `read_frame` at EOF attempts a header and returns truncated length.

| ID | Required statement |
|---|---|
| FRM-01 | Success is equivalent to the independent length-plus-payload relation |
| FRM-02 | The declared length equals payload length, respects the configured limit and fits the target position type |
| FRM-03 | Position advances by exactly the header and payload lengths; the following suffix is preserved |
| FRM-04 | Error classification follows the decision order above; every failure preserves entry state |
| FRM-05 | All offset calculations, slice bounds and conversions are defined |
| FRM-06 | Resource composition includes all header reads; payload slicing performs no payload byte reads or copies |

## Record parser and sequencing

The second E2 adapter parses `tag:u8 ++ frame`, returning the tag and `Frame`.
Its experimental public interface is:

```rust,ignore
pub struct Record<'a> {
    pub tag: u8,
    pub frame: Frame<'a>,
}
pub struct RecordError {
    pub offset: usize,
    pub kind: RecordErrorKind,
}
pub enum RecordErrorKind {
    Tag(CursorError),
    Frame(FrameError),
}
pub fn read_record<'a>(cursor: &mut Cursor<'a>, max_payload_len: u64,
    policy: DecodePolicy) -> Result<Record<'a>, RecordError>;
```

It uses the same frame policy and maximum. If the tag is absent, report the cursor
byte error. Otherwise preserve the frame failure, with its frame offset at the byte
after the tag and an enclosing record offset at entry. Failure rolls back the
whole record cursor, including the tag read. Success advances by one tag byte and
the frame's wire length. No tag values are reserved in this experimental format.

CMP-01 proves this sequencing and nested-error contract; CMP-02 proves whole-record
atomicity; CMP-03 proves the sum of source access costs and preservation of the
unconsumed suffix. Record and frame proofs must identify which obligations are
discharged by prior evidence and which require a new integration lemma.

The development implementation copies the complete cursor for speculative work,
preserving absolute offsets directly, and assigns it back only after success.
It does not use the alternative suffix/rebase strategy described above. Both
parsers are implemented and extracted, with functional refinements, atomicity,
success extents and source byte-read bounds; see [prototype evidence and its
evaluation limits](parser-prototype.md).

## Required validation cases

Supplement the original fixtures with nonzero entry offsets, EOF, zero-length
takes/payloads, `usize::MAX` requests, insufficient payloads and adjacent frames.
Exercise canonical and bounded policies, every header error, equal/over-limit
lengths, and simultaneous limit/conversion/truncation failures to pin precedence.
On a 32-bit execution target, include lengths above `usize::MAX` with an adequate
u64 limit. Test record failure after a valid tag and rollback after valid headers.

Use an independently written list/arithmetic oracle. State-sequence tests must
compare outcomes and state after every operation, including retries after failure.
Fuzz cursor operations and parser transactions with the same contracts. Preserve
minimized regressions. Extract actual Rust entry points, inventory every new public
method and adapter, audit the proof closure and replay stored proofs before
promoting any new behavior to a qualified record.

Source byte-read counts, distinct accessed positions, logical consumption and CPU
loads are separate measures. A u64 fallback can perform two preliminary source
reads plus ten scan reads. Result equivalence with the scan does not transport
that access cost. No CPU-cycle or compiler-stack theorem is claimed here.
