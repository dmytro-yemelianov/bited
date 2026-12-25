//! Same transactional length/payload operation, cursor versus a manual offset.
//! This is a hot-input pilot, not a cross-domain or engineering-cost experiment.
use bited::{decode_u64, encode_u64, Cursor, DecodeError, DecodePolicy};
use serde_json::json;
use std::{hint::black_box, time::Instant};

const REPEATS: usize = 15;
const ROUNDS: usize = 8192;
const ATTEMPTS: usize = 4096;

#[derive(Debug, PartialEq)]
enum Failure {
    Length(DecodeError),
    Limit,
    Representation,
    Payload,
}

fn cursor_frame<'a>(cursor: &mut Cursor<'a>, limit: u64) -> Result<&'a [u8], Failure> {
    let mut trial = *cursor;
    let header = trial.read_u64(DecodePolicy::Canonical).map_err(|error| {
        let bited::CursorErrorKind::Decode(error) = error.kind else {
            unreachable!()
        };
        Failure::Length(error)
    })?;
    if header.value > limit {
        return Err(Failure::Limit);
    }
    let length = usize::try_from(header.value).map_err(|_| Failure::Representation)?;
    let payload = trial.take(length).map_err(|_| Failure::Payload)?;
    *cursor = trial;
    Ok(payload)
}

fn offset_frame<'a>(input: &'a [u8], offset: &mut usize, limit: u64) -> Result<&'a [u8], Failure> {
    let header = decode_u64(&input[*offset..], DecodePolicy::Canonical).map_err(Failure::Length)?;
    if header.value > limit {
        return Err(Failure::Limit);
    }
    let length = usize::try_from(header.value).map_err(|_| Failure::Representation)?;
    let start = *offset + header.consumed;
    if length > input.len() - start {
        return Err(Failure::Payload);
    }
    let end = start + length;
    let payload = &input[start..end];
    *offset = end;
    Ok(payload)
}

#[inline(never)]
fn cursor_batch(input: &[u8], limit: u64) -> (usize, usize) {
    let mut cursor = Cursor::new(input);
    let mut checksum = 0;
    for _ in 0..ATTEMPTS {
        match cursor_frame(&mut cursor, limit) {
            Ok(payload) => checksum ^= black_box(payload).len(),
            Err(error) => {
                black_box(error);
            }
        }
    }
    (cursor.position(), checksum)
}

#[inline(never)]
fn offset_batch(input: &[u8], limit: u64) -> (usize, usize) {
    let mut offset = 0;
    let mut checksum = 0;
    for _ in 0..ATTEMPTS {
        match offset_frame(input, &mut offset, limit) {
            Ok(payload) => checksum ^= black_box(payload).len(),
            Err(error) => {
                black_box(error);
            }
        }
    }
    (offset, checksum)
}

fn time(function: fn(&[u8], u64) -> (usize, usize), input: &[u8], limit: u64) -> f64 {
    let start = Instant::now();
    for _ in 0..ROUNDS {
        black_box(function(black_box(input), black_box(limit)));
    }
    start.elapsed().as_nanos() as f64 / (ROUNDS * ATTEMPTS) as f64
}

fn main() {
    let mut datasets = Vec::new();
    for length in [0usize, 8, 127, 128, 1024] {
        let mut input = Vec::new();
        for _ in 0..ATTEMPTS {
            input.extend_from_slice(encode_u64(length as u64).as_bytes());
            input.resize(input.len() + length, 0x55);
        }
        datasets.push((format!("valid-payload-{length}"), input, 1024));
    }
    datasets.extend([
        ("truncated-header".into(), vec![0x80; 9], u64::MAX),
        ("ten-byte-overflow".into(), vec![0xff; 10], u64::MAX),
        ("noncanonical-header".into(), vec![0x80, 0], u64::MAX),
        ("limit-exceeded".into(), vec![128, 1], 127),
        ("truncated-payload".into(), vec![128, 1], 128),
    ]);
    let mut results = Vec::new();
    for (name, input, limit) in datasets {
        assert_eq!(cursor_batch(&input, limit), offset_batch(&input, limit));
        let mut cursor_ns = Vec::new();
        let mut offset_ns = Vec::new();
        for repeat in 0..REPEATS {
            // Alternate paired order to reduce systematic warmup/drift bias.
            let (cursor, offset) = if repeat % 2 == 0 {
                (
                    time(cursor_batch, &input, limit),
                    time(offset_batch, &input, limit),
                )
            } else {
                let offset = time(offset_batch, &input, limit);
                (time(cursor_batch, &input, limit), offset)
            };
            cursor_ns.push(cursor);
            offset_ns.push(offset);
        }
        let mut ratios: Vec<f64> = cursor_ns
            .iter()
            .zip(&offset_ns)
            .map(|(c, o)| c / o)
            .collect();
        ratios.sort_by(f64::total_cmp);
        results.push(
            json!({"dataset":name,"input_bytes":input.len(),"limit":limit,
            "cursor_ns_per_attempt":cursor_ns,"offset_ns_per_attempt":offset_ns,
            "paired_ratio_median":ratios[REPEATS/2],"paired_ratio_min":ratios[0],
            "paired_ratio_max":ratios[REPEATS-1]}),
        );
    }
    println!(
        "{}",
        json!({"schema":"bited-cursor-pilot/0.1","repeats":REPEATS,
        "rounds_per_sample":ROUNDS,"attempts_per_round":ATTEMPTS,"results":results,
        "scope":"Canonical u64 length + borrowed payload, transactional commit; identical decoder, limits and failure order. Error inputs retry the unchanged cursor/offset.",
        "limits":"Single host, reused inputs, uncontrolled system noise. Includes loop/black_box overhead. No optimality, cross-domain reuse or development-cost conclusion."})
    );
}
