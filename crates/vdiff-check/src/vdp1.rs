use crate::apply::{copy_bytes, fits};
use vdiff_contracts::span::{Kind, Span};
use vdiff_contracts::vdp1::{ApplyError, DecodeError, Event, Header, Limits, PatchError, Phase};

/// Magic `VDPATCH` and NUL, version 1, flags 0, digest algorithm 1, reserved.
const FIXED: [u8; 16] = [
    0x56, 0x44, 0x50, 0x41, 0x54, 0x43, 0x48, 0x00, 1, 0, 0, 0, 1, 0, 0, 0,
];

/// Bounded decoder state behind `Stream`. Fields are private, and the stepping
/// functions are crate-private: callers hold a `Stream`, which latches errors.
pub struct Decoder {
    limits: Limits,
    header_bytes: [u8; 144],
    header_len: usize,
    header: Header,
    phase: Phase,
    previous: Option<Kind>,
    operations: u64,
    source: u64,
    target: u64,
    payload: u64,
}

pub(crate) fn decoder(limits: Limits) -> Decoder {
    Decoder {
        limits,
        header_bytes: [0; 144],
        header_len: 0,
        header: Header {
            source_length: 0,
            target_length: 0,
            operations: 0,
            payload_length: 0,
        },
        phase: Phase::Opcode,
        previous: None,
        operations: 0,
        source: 0,
        target: 0,
        payload: 0,
    }
}

/// The 144 header bytes; bytes 48..144 are the source, target and payload
/// digests. Meaningful once the header event has been returned.
pub fn header_bytes(d: &Decoder) -> [u8; 144] {
    d.header_bytes
}

enum Step {
    Nothing,
    Header(Header),
    Span(Span),
    Literal,
}

fn fixed_error(position: usize) -> DecodeError {
    if position < 8 {
        DecodeError::BadMagic
    } else if position < 10 {
        DecodeError::UnsupportedVersion
    } else if position < 12 {
        DecodeError::UnsupportedFlags
    } else if position < 13 {
        DecodeError::UnsupportedDigest
    } else {
        DecodeError::ReservedNonzero
    }
}

/// Little-endian `u64` at `bytes[at..at + 8]`; the caller checks the range.
fn read_u64(bytes: &[u8], at: usize) -> u64 {
    bytes[at] as u64
        + 256
            * (bytes[at + 1] as u64
                + 256
                    * (bytes[at + 2] as u64
                        + 256
                            * (bytes[at + 3] as u64
                                + 256
                                    * (bytes[at + 4] as u64
                                        + 256
                                            * (bytes[at + 5] as u64
                                                + 256
                                                    * (bytes[at + 6] as u64
                                                        + 256 * bytes[at + 7] as u64))))))
}

fn within_limits(limits: Limits, h: Header) -> bool {
    h.source_length <= limits.source as u64
        && h.target_length <= limits.target as u64
        && h.operations <= limits.operations as u64
        && h.payload_length <= limits.payload as u64
}

/// Whether byte `b` at header position `p` agrees with the fixed prefix.
fn fixed_ok(p: usize, b: u8) -> bool {
    p >= 16 || b == FIXED[p]
}

fn read_header(bytes: &[u8; 144]) -> Header {
    Header {
        source_length: read_u64(bytes, 16),
        target_length: read_u64(bytes, 24),
        operations: read_u64(bytes, 32),
        payload_length: read_u64(bytes, 40),
    }
}

/// One header byte; the caller has checked `d.header_len < 144`.
fn header_byte(d: &mut Decoder, b: u8) -> Result<Step, DecodeError> {
    let p = d.header_len;
    if !fixed_ok(p, b) {
        return Err(fixed_error(p));
    }
    d.header_bytes[p] = b;
    if p + 1 < 144 {
        d.header_len = p + 1;
        return Ok(Step::Nothing);
    }
    let h = read_header(&d.header_bytes);
    if !within_limits(d.limits, h) {
        return Err(DecodeError::LimitExceeded);
    }
    // The header is committed only after admission.
    d.header_len = p + 1;
    d.header = h;
    Ok(Step::Header(h))
}

fn kind_of(b: u8) -> Option<Kind> {
    match b {
        0 => Some(Kind::Keep),
        1 => Some(Kind::Delete),
        2 => Some(Kind::Insert),
        _ => None,
    }
}

fn repeats(previous: Option<Kind>, k: Kind) -> bool {
    match previous {
        Some(p) => vdiff_contracts::span::same_kind(p, k),
        None => false,
    }
}

fn opcode_byte(d: &mut Decoder, b: u8) -> Result<Step, DecodeError> {
    if d.operations == d.header.operations {
        return Err(DecodeError::OperationCount);
    }
    match kind_of(b) {
        None => Err(DecodeError::UnknownOpcode),
        Some(k) => {
            if repeats(d.previous, k) {
                return Err(DecodeError::AdjacentKind);
            }
            d.phase = Phase::Length {
                kind: k,
                bytes: [0; 8],
                count: 0,
            };
            d.previous = Some(k);
            d.operations += 1;
            Ok(Step::Nothing)
        }
    }
}

fn consumes_source(k: Kind) -> bool {
    !matches!(k, Kind::Insert)
}

fn produces_target(k: Kind) -> bool {
    !matches!(k, Kind::Delete)
}

fn is_insert(k: Kind) -> bool {
    matches!(k, Kind::Insert)
}

/// Checks a completed length against every declared remainder.
fn check_length(d: &Decoder, k: Kind, n: u64) -> Result<(), DecodeError> {
    if n == 0 {
        return Err(DecodeError::ZeroLength);
    }
    if consumes_source(k) && d.header.source_length - d.source < n {
        return Err(DecodeError::SourceOverrun);
    }
    if produces_target(k) && d.header.target_length - d.target < n {
        return Err(DecodeError::TargetOverrun);
    }
    if is_insert(k) && d.header.payload_length - d.payload < n {
        return Err(DecodeError::PayloadOverrun);
    }
    Ok(())
}

fn complete(d: &mut Decoder, k: Kind, n: u64) -> Result<Step, DecodeError> {
    match check_length(d, k, n) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    d.source += if consumes_source(k) { n } else { 0 };
    d.target += if produces_target(k) { n } else { 0 };
    d.phase = if is_insert(k) {
        Phase::Literal { remaining: n }
    } else {
        Phase::Opcode
    };
    // After admission, n is at most a usize limit, so the conversion is exact.
    Ok(Step::Span(Span {
        kind: k,
        len: n as usize,
    }))
}

fn length_byte(
    d: &mut Decoder,
    k: Kind,
    bytes: [u8; 8],
    count: usize,
    b: u8,
) -> Result<Step, DecodeError> {
    let mut bytes = bytes;
    bytes[count] = b;
    if count + 1 < 8 {
        d.phase = Phase::Length {
            kind: k,
            bytes,
            count: count + 1,
        };
        return Ok(Step::Nothing);
    }
    complete(d, k, read_u64(&bytes, 0))
}

fn literal_byte(d: &mut Decoder, remaining: u64) -> Step {
    d.phase = if remaining == 1 {
        Phase::Opcode
    } else {
        Phase::Literal {
            remaining: remaining - 1,
        }
    };
    Step::Literal
}

fn payload_byte(d: &mut Decoder, b: u8) -> Result<Step, DecodeError> {
    if d.payload == d.header.payload_length {
        return Err(DecodeError::PayloadOverrun);
    }
    d.payload += 1;
    match d.phase {
        Phase::Opcode => opcode_byte(d, b),
        Phase::Length { kind, bytes, count } => length_byte(d, kind, bytes, count, b),
        Phase::Literal { remaining } => Ok(literal_byte(d, remaining)),
    }
}

fn step(d: &mut Decoder, b: u8) -> Result<Step, DecodeError> {
    if d.header_len < 144 {
        header_byte(d, b)
    } else {
        payload_byte(d, b)
    }
}

fn in_literal(d: &Decoder) -> bool {
    matches!(d.phase, Phase::Literal { .. })
}

/// Continues a literal run that started at `start`; stops at the end of the
/// chunk or of the literal.
fn literal_run(
    d: &mut Decoder,
    chunk: &[u8],
    start: usize,
) -> Result<(usize, Option<Event>), DecodeError> {
    let mut i = start + 1;
    while i < chunk.len() && in_literal(d) {
        match step(d, chunk[i]) {
            Ok(_) => i += 1,
            Err(e) => return Err(e),
        }
    }
    Ok((
        i,
        Some(Event::Literal {
            start,
            len: i - start,
        }),
    ))
}

/// Consumes bytes of `chunk` until one event is available or the chunk ends.
/// Returns the number of bytes consumed and the event, if any. Literal
/// events are ranges of `chunk` ending at the returned count. A chunk boundary
/// may fall anywhere. After an error the state is partly advanced and the
/// stream is invalid; it stays well formed, so further calls cannot panic.
/// `stream_next` latches the error so that no caller steps past it.
pub(crate) fn next(d: &mut Decoder, chunk: &[u8]) -> Result<(usize, Option<Event>), DecodeError> {
    next_at(d, chunk, 0)
}

/// Like `next`, starting at `chunk[at]`; returns the index after the bytes
/// consumed. Callers keep `at <= chunk.len()`.
fn next_at(
    d: &mut Decoder,
    chunk: &[u8],
    at: usize,
) -> Result<(usize, Option<Event>), DecodeError> {
    let mut i = at;
    while i < chunk.len() {
        match step(d, chunk[i]) {
            Ok(Step::Nothing) => i += 1,
            Ok(Step::Header(h)) => return Ok((i + 1, Some(Event::Header(h)))),
            Ok(Step::Span(s)) => return Ok((i + 1, Some(Event::Span(s)))),
            Ok(Step::Literal) => return literal_run(d, chunk, i),
            Err(e) => return Err(e),
        }
    }
    Ok((i, None))
}

/// End of input: everything declared must have been read. `stream_finish`
/// reports a latched error before calling this.
pub(crate) fn finish(d: &Decoder) -> Result<(), DecodeError> {
    if d.header_len < 144
        || !matches!(d.phase, Phase::Opcode)
        || d.payload < d.header.payload_length
    {
        return Err(DecodeError::Truncated);
    }
    if d.operations < d.header.operations {
        return Err(DecodeError::OperationCount);
    }
    if d.source < d.header.source_length {
        return Err(DecodeError::SourceLength);
    }
    if d.target < d.header.target_length {
        return Err(DecodeError::TargetLength);
    }
    Ok(())
}

/// A streaming decoder handle. The first error it reports is latched: later
/// `stream_next` calls return that error without consuming bytes or reporting
/// events, and `stream_finish` returns it, so no caller steps past a failure.
pub struct Stream {
    decoder: Decoder,
    failed: Option<DecodeError>,
}

pub fn stream(limits: Limits) -> Stream {
    Stream {
        decoder: decoder(limits),
        failed: None,
    }
}

impl Stream {
    /// The decoder state, for `header_bytes` and `apply_event`.
    pub fn decoder(&self) -> &Decoder {
        &self.decoder
    }
}

/// Consumes bytes of `chunk` as `next` does, latching the first error.
pub fn stream_next(s: &mut Stream, chunk: &[u8]) -> Result<(usize, Option<Event>), DecodeError> {
    if let Some(e) = s.failed {
        return Err(e);
    }
    match next(&mut s.decoder, chunk) {
        Ok(r) => Ok(r),
        Err(e) => {
            s.failed = Some(e);
            Err(e)
        }
    }
}

/// End of input: a latched error is reported first, then the declared lengths
/// are checked as `finish` does.
pub fn stream_finish(s: &Stream) -> Result<(), DecodeError> {
    match s.failed {
        Some(e) => Err(e),
        None => finish(&s.decoder),
    }
}

/// Positions in the source and in the staging buffer.
pub struct Applier {
    source: usize,
    target: usize,
}

pub fn applier() -> Applier {
    Applier {
        source: 0,
        target: 0,
    }
}

/// Bytes written to staging so far.
pub fn written(a: &Applier) -> usize {
    a.target
}

/// Call on the header event: the declared lengths must fit the supplied
/// source and staging buffer.
pub fn check_header(d: &Decoder, source: &[u8], out: &[u8]) -> Result<(), ApplyError> {
    if d.header.source_length != source.len() as u64 {
        return Err(ApplyError::SourceLength);
    }
    if d.header.target_length > out.len() as u64 {
        return Err(ApplyError::OutputCapacity);
    }
    Ok(())
}

fn apply_span(a: &mut Applier, source: &[u8], out: &mut [u8], s: Span) -> Result<(), ApplyError> {
    match s.kind {
        Kind::Keep => {
            if !fits(a.source, s.len, source.len()) || !fits(a.target, s.len, out.len()) {
                return Err(ApplyError::Range);
            }
            copy_bytes(source, a.source, s.len, out, a.target);
            a.source += s.len;
            a.target += s.len;
            Ok(())
        }
        Kind::Delete => {
            if !fits(a.source, s.len, source.len()) {
                return Err(ApplyError::Range);
            }
            a.source += s.len;
            Ok(())
        }
        Kind::Insert => Ok(()),
    }
}

fn apply_literal(
    a: &mut Applier,
    out: &mut [u8],
    chunk: &[u8],
    start: usize,
    len: usize,
) -> Result<(), ApplyError> {
    if !fits(start, len, chunk.len()) || !fits(a.target, len, out.len()) {
        return Err(ApplyError::Range);
    }
    copy_bytes(chunk, start, len, out, a.target);
    a.target += len;
    Ok(())
}

/// Applies one event from `stream_next` on `chunk`. Header events are checked with
/// `check_header`. Partial output on error is invalid staging data.
pub fn apply_event(
    a: &mut Applier,
    d: &Decoder,
    source: &[u8],
    out: &mut [u8],
    chunk: &[u8],
    ev: Event,
) -> Result<(), ApplyError> {
    match ev {
        Event::Header(_) => check_header(d, source, out),
        Event::Span(s) => apply_span(a, source, out, s),
        Event::Literal { start, len } => apply_literal(a, out, chunk, start, len),
    }
}

/// Decodes one event at `patch[at]` and applies it; returns the next index.
fn patch_step(
    d: &mut Decoder,
    a: &mut Applier,
    source: &[u8],
    out: &mut [u8],
    patch: &[u8],
    at: usize,
) -> Result<usize, PatchError> {
    match next_at(d, patch, at) {
        Err(e) => Err(PatchError::Decode(e)),
        Ok((k, None)) => Ok(k),
        Ok((k, Some(ev))) => match apply_event(a, d, source, out, patch, ev) {
            Ok(()) => Ok(k),
            Err(e) => Err(PatchError::Apply(e)),
        },
    }
}

/// Applies a complete in-memory VDP1 patch to `source`, writing the target to
/// the start of `out`. Success returns the target length; the rest of `out` is
/// unchanged. On error `out` is invalid staging data. Digests are not checked.
pub fn apply_patch(
    source: &[u8],
    patch: &[u8],
    out: &mut [u8],
    limits: Limits,
) -> Result<usize, PatchError> {
    let mut d = decoder(limits);
    let mut a = applier();
    let mut i = 0;
    while i < patch.len() {
        match patch_step(&mut d, &mut a, source, out, patch, i) {
            Ok(k) => i = k,
            Err(e) => return Err(e),
        }
    }
    match finish(&d) {
        Ok(()) => Ok(a.target),
        Err(e) => Err(PatchError::Decode(e)),
    }
}
