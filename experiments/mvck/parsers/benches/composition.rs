//! Full frame/record results, same decoder/policy, paired with manual offsets.
use bited::{encode_u64, Cursor, DecodePolicy};
use bited_mvck_parsers::{read_frame, read_record};
use serde_json::json;
use std::{hint::black_box, time::Instant};

#[path = "../tests/support/manual.rs"]
mod manual;

const ATTEMPTS: usize = 1024;
const ROUNDS: usize = 16384;
const REPEATS: usize = 15;

#[inline(never)]
fn composed(input: &[u8], limit: u64, record: bool) -> usize {
    let mut cursor = Cursor::new(input);
    for _ in 0..ATTEMPTS {
        if record {
            let _ = black_box(read_record(&mut cursor, limit, DecodePolicy::Canonical));
        } else {
            let _ = black_box(read_frame(&mut cursor, limit, DecodePolicy::Canonical));
        }
    }
    cursor.position()
}

#[inline(never)]
fn offset(input: &[u8], limit: u64, record: bool) -> usize {
    let mut position = 0;
    for _ in 0..ATTEMPTS {
        if record {
            let _ = black_box(manual::record(
                input,
                &mut position,
                limit,
                DecodePolicy::Canonical,
            ));
        } else {
            let _ = black_box(manual::frame(
                input,
                &mut position,
                limit,
                DecodePolicy::Canonical,
            ));
        }
    }
    position
}

fn time(function: fn(&[u8], u64, bool) -> usize, input: &[u8], limit: u64, record: bool) -> f64 {
    let start = Instant::now();
    for _ in 0..ROUNDS {
        black_box(function(
            black_box(input),
            black_box(limit),
            black_box(record),
        ));
    }
    start.elapsed().as_nanos() as f64 / (ROUNDS * ATTEMPTS) as f64
}

fn main() {
    let mut results = Vec::new();
    for record in [false, true] {
        let mut datasets = Vec::new();
        for length in [0usize, 8, 127, 128, 1024] {
            let mut input = Vec::new();
            for i in 0..ATTEMPTS {
                if record {
                    input.push(i as u8);
                }
                input.extend_from_slice(encode_u64(length as u64).as_bytes());
                input.resize(input.len() + length, 0x55);
            }
            datasets.push((format!("payload-{length}"), input, 1024));
        }
        for (name, bytes, limit) in [
            ("truncated-header", vec![0x80; 9], u64::MAX),
            ("overflow", vec![0xff; 10], u64::MAX),
            ("noncanonical-header", vec![0x80, 0], u64::MAX),
            ("limit-exceeded", vec![0x80, 1], 127),
            ("truncated-payload", vec![0x80, 1], 128),
        ] {
            let mut input = if record { vec![42] } else { vec![] };
            input.extend(bytes);
            datasets.push((name.into(), input, limit));
        }
        for (name, input, limit) in datasets {
            assert_eq!(
                composed(&input, limit, record),
                offset(&input, limit, record)
            );
            let mut composed_ns = Vec::new();
            let mut offset_ns = Vec::new();
            for repeat in 0..REPEATS {
                let (c, m) = if repeat % 2 == 0 {
                    (
                        time(composed, &input, limit, record),
                        time(offset, &input, limit, record),
                    )
                } else {
                    let m = time(offset, &input, limit, record);
                    (time(composed, &input, limit, record), m)
                };
                composed_ns.push(c);
                offset_ns.push(m);
            }
            let mut ratios: Vec<_> = composed_ns
                .iter()
                .zip(&offset_ns)
                .map(|(c, m)| c / m)
                .collect();
            ratios.sort_by(f64::total_cmp);
            results.push(
                json!({"parser":if record {"record"} else {"frame"}, "dataset":name,
                "input_bytes":input.len(),"limit":limit,"composed_ns_per_attempt":composed_ns,
                "manual_ns_per_attempt":offset_ns,"paired_ratio_median":ratios[REPEATS/2],
                "paired_ratio_min":ratios[0],"paired_ratio_max":ratios[REPEATS-1]}),
            );
        }
    }
    println!(
        "{}",
        json!({"schema":"bited-composition-pilot/0.1","attempts_per_round":ATTEMPTS,
        "rounds_per_sample":ROUNDS,"repeats":REPEATS,"results":results,
        "scope":"Full borrowed frame/record results, metadata and errors; shared bited decoder, canonical policy, atomic rollback. Failures retry unchanged state. Both parser and manual helpers use inline(always).",
        "limitations":"Local hot-input pilot with uncontrolled system noise. Manual baseline shares the verified codec; this is not the preregistered A-D cost experiment, a conventional-library comparison, or a held-out transfer study."})
    );
}
