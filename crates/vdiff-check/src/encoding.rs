// Allocation-free storage admission for encoding an input-bound plan.

use crate::apply::copy_bytes;
use crate::plan::ValidatedPlan;
use vdiff_contracts::encoding::{DigestProvider, EncodeError, Encoded, Storage};
use vdiff_contracts::span::{Kind, Span};
use vdiff_contracts::vdp1::{Header, Limits};

fn framed_size(spans: &[Span]) -> Result<usize, EncodeError> {
    let mut size = 144;
    let mut i = 0;
    while i < spans.len() {
        if size > usize::MAX - 9 {
            return Err(EncodeError::SizeOverflow);
        }
        size += 9;
        let span = spans[i];
        if let Kind::Insert = span.kind {
            if span.len > usize::MAX - size {
                return Err(EncodeError::SizeOverflow);
            }
            size += span.len;
        }
        i += 1;
    }
    Ok(size)
}

/// Exact payload and complete VDP1 document sizes, before allocating staging.
/// Errors: source, target, operation quota, native overflow, then payload quota.
/// The result does not authorize encoding different inputs or a smaller buffer.
pub fn storage(validated: &ValidatedPlan<'_>, limits: Limits) -> Result<Storage, EncodeError> {
    if validated.source().len() > limits.source {
        return Err(EncodeError::SourceLimit);
    }
    if validated.target().len() > limits.target {
        return Err(EncodeError::TargetLimit);
    }
    if validated.spans().len() > limits.operations {
        return Err(EncodeError::OperationLimit);
    }
    let total = framed_size(validated.spans())?;
    let payload = total - 144;
    if payload > limits.payload {
        return Err(EncodeError::PayloadLimit);
    }
    Ok(Storage { payload, total })
}

/// Recheck storage admission against the capacity of the intended staging.
/// This writes nothing and creates no finalized patch or digest claim.
pub fn preflight(
    validated: &ValidatedPlan<'_>,
    limits: Limits,
    capacity: usize,
) -> Result<Storage, EncodeError> {
    let sizes = storage(validated, limits)?;
    if sizes.total > capacity {
        return Err(EncodeError::OutputCapacity);
    }
    Ok(sizes)
}

// The caller has admitted the complete eight-byte output range.
fn write_u64(out: &mut [u8], dest: usize, mut value: u64) {
    let mut i = 0;
    while i < 8 {
        out[dest + i] = (value % 256) as u8;
        value /= 256;
        i += 1;
    }
}

fn opcode(kind: Kind) -> u8 {
    match kind {
        Kind::Keep => 0,
        Kind::Delete => 1,
        Kind::Insert => 2,
    }
}

// Validated target coverage and preflight admit every range before this call.
fn write_span(target: &[u8], span: Span, t: usize, out: &mut [u8], dest: usize) -> (usize, usize) {
    out[dest] = opcode(span.kind);
    write_u64(out, dest + 1, span.len as u64);
    let next = dest + 9;
    match span.kind {
        Kind::Keep => (t + span.len, next),
        Kind::Delete => (t, next),
        Kind::Insert => {
            copy_bytes(target, t, span.len, out, next);
            (t + span.len, next + span.len)
        }
    }
}

fn write_payload(target: &[u8], spans: &[Span], out: &mut [u8]) {
    let mut t = 0;
    let mut dest = 144;
    let mut i = 0;
    while i < spans.len() {
        (t, dest) = write_span(target, spans[i], t, out, dest);
        i += 1;
    }
}

/// Stage an exact VDP1 payload from this bound plan without allocating literals.
/// Admission errors leave the entire buffer unchanged. Success clears the
/// 144-byte header, writes the payload, and preserves bytes after `total`.
/// Staging has invalid magic until separate header/digest finalization.
pub fn spool(
    validated: &ValidatedPlan<'_>,
    limits: Limits,
    out: &mut [u8],
) -> Result<Storage, EncodeError> {
    let sizes = preflight(validated, limits, out.len())?;
    copy_bytes(&[0; 144], 0, 144, out, 0);
    write_payload(validated.target(), validated.spans(), out);
    Ok(sizes)
}

// The complete header range has already been admitted by spool.
fn write_header(
    out: &mut [u8],
    header: Header,
    source_digest: &[u8; 32],
    target_digest: &[u8; 32],
    payload_digest: &[u8; 32],
) {
    copy_bytes(
        &[86, 68, 80, 65, 84, 67, 72, 0, 1, 0, 0, 0, 1, 0, 0, 0],
        0,
        16,
        out,
        0,
    );
    write_u64(out, 16, header.source_length);
    write_u64(out, 24, header.target_length);
    write_u64(out, 32, header.operations);
    write_u64(out, 40, header.payload_length);
    copy_bytes(source_digest, 0, 32, out, 48);
    copy_bytes(target_digest, 0, 32, out, 80);
    copy_bytes(payload_digest, 0, 32, out, 112);
}

/// A bounded spool of one admitted plan. A unit is the clearing of the 144
/// header bytes, costing 144, or one span record, costing 9 bytes plus the
/// literal bytes of an INSERT. `spool_advance` performs whole units while they
/// fit the grant, so a call's work is at most its grant and equals the bytes it
/// wrote. The staged bytes equal those of `spool` once the spool is done. The
/// state holds positions only; the plan and the output are passed to each call.
#[derive(Clone, Copy)]
pub struct SpoolState {
    cleared: bool,
    index: usize,
    t: usize,
    dest: usize,
}

/// Work of one advance: bytes written, and whether the whole document is staged.
#[derive(Clone, Copy)]
pub struct SpoolReport {
    pub work_used: usize,
    pub done: bool,
}

/// Admits the plan against the output as `spool` does. Errors leave the output
/// unchanged; success writes nothing until `spool_advance`.
pub fn spool_start(
    validated: &ValidatedPlan<'_>,
    limits: Limits,
    out: &[u8],
) -> Result<SpoolState, EncodeError> {
    preflight(validated, limits, out.len())?;
    Ok(SpoolState {
        cleared: false,
        index: 0,
        t: 0,
        dest: 144,
    })
}

/// Bytes the next unit writes, or `None` once the document is staged.
pub fn spool_next_cost(validated: &ValidatedPlan<'_>, state: SpoolState) -> Option<usize> {
    if !state.cleared {
        return Some(144);
    }
    let spans = validated.spans();
    if state.index == spans.len() {
        None
    } else {
        Some(record_cost(spans[state.index]))
    }
}

fn record_cost(span: Span) -> usize {
    9 + if let Kind::Insert = span.kind {
        span.len
    } else {
        0
    }
}

/// Stages span records from `index` while they fit `left`. Returns the target
/// cursor, the output cursor, the next index and the budget left.
fn stage_records(
    target: &[u8],
    spans: &[Span],
    out: &mut [u8],
    mut t: usize,
    mut dest: usize,
    mut index: usize,
    mut left: usize,
) -> (usize, usize, usize, usize) {
    while index < spans.len() && record_cost(spans[index]) <= left {
        let span = spans[index];
        let cost = record_cost(span);
        (t, dest) = write_span(target, span, t, out, dest);
        index += 1;
        left -= cost;
    }
    (t, dest, index, left)
}

/// Stages whole units while they fit `grant`. The work reported is the bytes
/// written, never more than `grant`; a unit that does not fit waits for a grant
/// at least its cost.
pub fn spool_advance(
    validated: &ValidatedPlan<'_>,
    state: SpoolState,
    out: &mut [u8],
    grant: usize,
) -> (SpoolReport, SpoolState) {
    let SpoolState {
        cleared,
        index,
        t,
        dest,
    } = state;
    let (cleared, clear_len, budget) = header_plan(cleared, grant);
    copy_bytes(&[0; 144], 0, clear_len, out, 0);
    let (t, dest, index, left) = stage_records(
        validated.target(),
        validated.spans(),
        out,
        t,
        dest,
        index,
        budget,
    );
    let work = clear_len + (budget - left);
    let done = finished(cleared, index, validated.spans().len());
    (
        SpoolReport {
            work_used: work,
            done,
        },
        SpoolState {
            cleared,
            index,
            t,
            dest,
        },
    )
}

/// The header step of an advance: whether it is cleared afterwards, how many
/// header bytes this call clears, and the budget left for records. The header
/// is cleared only when the grant covers it, and no record is staged before it.
fn header_plan(cleared: bool, grant: usize) -> (bool, usize, usize) {
    if cleared {
        (true, 0, grant)
    } else if grant >= 144 {
        (true, 144, grant - 144)
    } else {
        (false, 0, 0)
    }
}

fn finished(cleared: bool, index: usize, len: usize) -> bool {
    cleared && index == len
}

/// The bytes a finalization writes: the complete 144-byte header.
pub const FINALIZE_COST: usize = 144;

/// Writes the header over a staged document whose payload is `payload` bytes,
/// with the digests of the source, the target and the staged payload. The
/// staged payload must already be in place; the output must hold the header.
pub fn finalize(
    validated: &ValidatedPlan<'_>,
    payload: usize,
    out: &mut [u8],
    source_digest: &[u8; 32],
    target_digest: &[u8; 32],
    payload_digest: &[u8; 32],
) -> Result<(), EncodeError> {
    if out.len() < FINALIZE_COST {
        return Err(EncodeError::OutputCapacity);
    }
    let header = Header {
        source_length: validated.source().len() as u64,
        target_length: validated.target().len() as u64,
        operations: validated.spans().len() as u64,
        payload_length: payload as u64,
    };
    write_header(out, header, source_digest, target_digest, payload_digest);
    Ok(())
}

/// Encode a complete VDP1 document into caller-owned staging.
/// Admission errors preserve the whole buffer and never call the provider.
/// Success preserves bytes after `storage.total` and returns detached policy
/// metadata. A provider panic/nontermination does not finalize the staging.
pub fn encode<D: DigestProvider>(
    validated: &ValidatedPlan<'_>,
    limits: Limits,
    out: &mut [u8],
    provider: &D,
) -> Result<Encoded, EncodeError> {
    let sizes = spool(validated, limits, out)?;
    let source_digest = provider.digest(validated.source());
    let target_digest = provider.digest(validated.target());
    let payload_digest = provider.digest(&out[144..sizes.total]);
    let header = Header {
        source_length: validated.source().len() as u64,
        target_length: validated.target().len() as u64,
        operations: validated.spans().len() as u64,
        payload_length: sizes.payload as u64,
    };
    write_header(out, header, &source_digest, &target_digest, &payload_digest);
    Ok(Encoded {
        storage: sizes,
        policy: validated.policy(),
    })
}
