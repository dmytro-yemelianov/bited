use vdiff_contracts::span::{Kind, Span};
use vdiff_contracts::vdp1::{DecodeError, Event, Header, Limits, Phase};

/// Magic `VDPATCH` and NUL, version 1, flags 0, digest algorithm 1, reserved.
const FIXED: [u8; 16] = [
    0x56, 0x44, 0x50, 0x41, 0x54, 0x43, 0x48, 0x00, 1, 0, 0, 0, 1, 0, 0, 0,
];

/// Bounded streaming decoder state. Fields are private: every state a caller
/// can hold comes from `decoder` and `next`.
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

pub fn decoder(limits: Limits) -> Decoder {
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
    d.header_len = p + 1;
    if p + 1 < 144 {
        return Ok(Step::Nothing);
    }
    let h = read_header(&d.header_bytes);
    if !within_limits(d.limits, h) {
        return Err(DecodeError::LimitExceeded);
    }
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
        Some(p) => crate::normalize::same_kind(p, k),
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
/// events are ranges of `chunk`. A chunk boundary may fall anywhere.
pub fn next(d: &mut Decoder, chunk: &[u8]) -> Result<(usize, Option<Event>), DecodeError> {
    let mut i = 0;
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

/// End of input: everything declared must have been read.
pub fn finish(d: &Decoder) -> Result<(), DecodeError> {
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
