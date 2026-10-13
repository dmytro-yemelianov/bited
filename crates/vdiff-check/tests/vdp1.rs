use vdiff_check::apply;
use vdiff_check::vdp1::{
    applier, apply_event, apply_patch, header_bytes, stream, stream_finish, stream_next, written,
};
use vdiff_contracts::patch::{Op, PatchProgram};
use vdiff_contracts::span::Kind;
use vdiff_contracts::vdp1::{ApplyError, DecodeError, Event, Limits, PatchError};

fn error(e: DecodeError) -> &'static str {
    match e {
        DecodeError::BadMagic => "badMagic",
        DecodeError::UnsupportedVersion => "unsupportedVersion",
        DecodeError::UnsupportedFlags => "unsupportedFlags",
        DecodeError::UnsupportedDigest => "unsupportedDigest",
        DecodeError::ReservedNonzero => "reservedNonzero",
        DecodeError::LimitExceeded => "limitExceeded",
        DecodeError::PayloadOverrun => "payloadOverrun",
        DecodeError::OperationCount => "operationCount",
        DecodeError::UnknownOpcode => "unknownOpcode",
        DecodeError::AdjacentKind => "adjacentKind",
        DecodeError::ZeroLength => "zeroLength",
        DecodeError::SourceOverrun => "sourceOverrun",
        DecodeError::TargetOverrun => "targetOverrun",
        DecodeError::Truncated => "truncated",
        DecodeError::SourceLength => "sourceLength",
        DecodeError::TargetLength => "targetLength",
    }
}

fn hex(s: &str) -> Vec<u8> {
    if s == "-" {
        return vec![];
    }
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

type Decoded = (Vec<String>, Vec<u8>, Vec<u8>);

/// Feeds `bytes` in the given chunks through the streaming API and
/// reassembles the spans, literals and digest fields from the events.
fn decode(bytes: &[u8], limits: Limits, cuts: &[usize]) -> Result<Decoded, DecodeError> {
    let mut d = stream(limits);
    let mut spans = vec![];
    let mut literals = vec![];
    let mut headers = 0;
    let mut begin = 0;
    for &end in cuts.iter().chain([bytes.len()].iter()) {
        let mut rest = &bytes[begin..end.max(begin)];
        while !rest.is_empty() {
            let (k, ev) = stream_next(&mut d, rest)?;
            assert!(k > 0 && k <= rest.len(), "progress");
            match ev {
                Some(Event::Header(h)) => {
                    headers += 1;
                    let bytes = header_bytes(d.decoder());
                    let field =
                        |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
                    assert_eq!(h.source_length, field(16));
                    assert_eq!(h.target_length, field(24));
                    assert_eq!(h.operations, field(32));
                    assert_eq!(h.payload_length, field(40));
                }
                Some(Event::Span(s)) => {
                    let kind = match s.kind {
                        Kind::Keep => "K",
                        Kind::Delete => "D",
                        Kind::Insert => "I",
                    };
                    spans.push(format!("{kind}:{}", s.len));
                }
                Some(Event::Literal { start, len }) => {
                    literals.extend_from_slice(&rest[start..start + len])
                }
                None => assert_eq!(k, rest.len(), "no event means the chunk was consumed"),
            }
            rest = &rest[k..];
        }
        begin = end.max(begin);
    }
    stream_finish(&d)?;
    assert_eq!(headers, 1);
    Ok((spans, literals, header_bytes(d.decoder())[48..].to_vec()))
}

fn rows() -> Vec<Vec<&'static str>> {
    include_str!("../../../conformance/vdp1.tsv")
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(|l| l.split('\t').collect())
        .collect()
}

fn limits(s: &str) -> Limits {
    let v: Vec<usize> = s.split(',').map(|x| x.parse().unwrap()).collect();
    Limits {
        source: v[0],
        target: v[1],
        operations: v[2],
        payload: v[3],
    }
}

fn check(row: &[&str], cuts: &[usize]) {
    let bytes = hex(row[2]);
    match decode(&bytes, limits(row[1]), cuts) {
        Ok((spans, literals, digests)) => {
            assert_eq!(row[3], "ok", "{} {cuts:?}", row[0]);
            let expected: Vec<String> = if row[4] == "-" {
                vec![]
            } else {
                row[4].split(',').map(String::from).collect()
            };
            assert_eq!(spans, expected, "{}", row[0]);
            assert_eq!(literals, hex(row[5]), "{}", row[0]);
            assert_eq!(digests, (0..96).collect::<Vec<u8>>(), "{}", row[0]);
        }
        Err(e) => assert_eq!(error(e), row[3], "{} {cuts:?}", row[0]),
    }
}

#[test]
fn shared_fixtures_in_fixed_chunks() {
    for row in rows() {
        let n = hex(row[2]).len();
        for size in [1, 2, 3, 7, 64, n.max(1)] {
            let cuts: Vec<usize> = (1..).map(|i| i * size).take_while(|&c| c < n).collect();
            check(&row, &cuts);
        }
    }
}

#[test]
fn shared_fixtures_split_everywhere() {
    for row in rows() {
        let n = hex(row[2]).len();
        for cut in 0..=n {
            check(&row, &[cut]);
        }
    }
}

/// Applies the fixture's expected program with the verified M0 executor.
fn reference(source: &[u8], spans: &str, literals: &[u8]) -> Vec<u8> {
    let mut offset = 0;
    let operations: Vec<Op> = if spans == "-" {
        vec![]
    } else {
        spans
            .split(',')
            .map(|s| {
                let (k, n) = s.split_once(':').unwrap();
                let n: usize = n.parse().unwrap();
                match k {
                    "K" => Op::Keep(n),
                    "D" => Op::Delete(n),
                    _ => {
                        offset += n;
                        Op::Insert {
                            offset: offset - n,
                            len: n,
                        }
                    }
                }
            })
            .collect()
    };
    let mut out = vec![0; source.len() + literals.len()];
    let program = PatchProgram {
        operations: &operations,
        literals,
    };
    let Ok(n) = apply(source, program, &mut out) else {
        panic!("reference program rejected");
    };
    out.truncate(n);
    out
}

fn declared(bytes: &[u8], at: usize) -> usize {
    u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap()) as usize
}

fn apply_error(e: PatchError) -> String {
    match e {
        PatchError::Decode(e) => error(e).to_string(),
        PatchError::Apply(ApplyError::SourceLength) => "sourceLengthMismatch".to_string(),
        PatchError::Apply(ApplyError::OutputCapacity) => "outputCapacity".to_string(),
        PatchError::Apply(ApplyError::Range) => "range".to_string(),
    }
}

/// The streaming API driven by hand over fixed-size chunks.
fn apply_streamed(
    source: &[u8],
    patch: &[u8],
    out: &mut [u8],
    limits: Limits,
    size: usize,
) -> Result<usize, PatchError> {
    let mut d = stream(limits);
    let mut a = applier();
    for chunk in patch.chunks(size.max(1)) {
        let mut at = 0;
        while at < chunk.len() {
            let (k, ev) = stream_next(&mut d, &chunk[at..]).map_err(PatchError::Decode)?;
            if let Some(ev) = ev {
                apply_event(&mut a, d.decoder(), source, out, &chunk[at..], ev)
                    .map_err(PatchError::Apply)?;
            }
            at += k;
        }
    }
    stream_finish(&d).map_err(PatchError::Decode)?;
    Ok(written(&a))
}

#[test]
fn shared_fixtures_apply() {
    for row in rows() {
        let patch = hex(row[2]);
        let limits = limits(row[1]);
        if row[3] != "ok" {
            let mut out = vec![0; 64];
            let r = apply_patch(&[], &patch, &mut out, limits);
            // Decode errors that precede the header check are reported as such.
            if let Err(PatchError::Decode(e)) = r {
                assert_eq!(error(e), row[3], "{}", row[0]);
            }
            continue;
        }
        let source: Vec<u8> = (0..declared(&patch, 16))
            .map(|i| (i * 7 + 3) as u8)
            .collect();
        let target = reference(&source, row[4], &hex(row[5]));
        assert_eq!(target.len(), declared(&patch, 24), "{}", row[0]);
        for spare in [0, 3] {
            let mut out = vec![0xcc; target.len() + spare];
            let n = apply_patch(&source, &patch, &mut out, limits)
                .unwrap_or_else(|e| panic!("{}: {}", row[0], apply_error(e)));
            assert_eq!(&out[..n], &target[..], "{}", row[0]);
            assert!(out[n..].iter().all(|b| *b == 0xcc), "{} frame", row[0]);
            for size in [1, 2, 5, 64] {
                let mut streamed = vec![0xcc; target.len() + spare];
                let m = apply_streamed(&source, &patch, &mut streamed, limits, size)
                    .unwrap_or_else(|e| panic!("{} stream: {}", row[0], apply_error(e)));
                assert_eq!(m, n, "{}", row[0]);
                assert_eq!(streamed, out, "{} stream", row[0]);
            }
        }
        if !target.is_empty() {
            let mut short = vec![0; target.len() - 1];
            let r = apply_patch(&source, &patch, &mut short, limits);
            assert!(
                matches!(r, Err(PatchError::Apply(ApplyError::OutputCapacity))),
                "{}",
                row[0]
            );
        }
        let mut longer = source.clone();
        longer.push(0);
        let mut out = vec![0; target.len()];
        let r = apply_patch(&longer, &patch, &mut out, limits);
        assert!(
            matches!(r, Err(PatchError::Apply(ApplyError::SourceLength))),
            "{}",
            row[0]
        );
    }
}

/// With a header-time application defect and a later payload defect, the
/// error first in stream order is reported. `OutputCapacity` therefore does
/// not imply that a larger buffer would succeed.
#[test]
fn error_precedence_follows_stream_order() {
    let row = rows().into_iter().find(|r| r[0] == "zero_length").unwrap();
    let patch = hex(row[2]);
    let mut out = vec![0; 8];
    let r = apply_patch(&[1, 2, 3], &patch, &mut out, limits(row[1]));
    assert!(matches!(
        r,
        Err(PatchError::Apply(ApplyError::SourceLength))
    ));
    let r = apply_patch(&[], &patch, &mut [], limits(row[1]));
    assert!(matches!(
        r,
        Err(PatchError::Decode(DecodeError::ZeroLength))
    ));
}

/// A rejected header latches its error: `stream_finish` reports the limit,
/// not truncation, and the bytes that follow are not decoded.
#[test]
fn limit_rejection_does_not_complete_the_header() {
    let row = rows().into_iter().find(|r| r[0] == "axc").unwrap();
    let patch = hex(row[2]);
    let mut d = stream(limits("2,100,100,1000"));
    let mut rest = &patch[..];
    loop {
        match stream_next(&mut d, rest) {
            Ok((k, _)) => rest = &rest[k..],
            Err(e) => {
                assert!(matches!(e, DecodeError::LimitExceeded));
                break;
            }
        }
    }
    assert!(matches!(
        stream_next(&mut d, &patch),
        Err(DecodeError::LimitExceeded)
    ));
    assert!(matches!(stream_finish(&d), Err(DecodeError::LimitExceeded)));
}

/// Every failing fixture latches its first error. Later calls report that
/// error again, consume nothing and report no event, even for the whole patch
/// again, which may be valid on its own; `stream_finish` reports it too. A
/// fixture that fails only at the end of input is reported by `stream_finish`.
#[test]
fn latched_errors_repeat() {
    for row in rows().into_iter().filter(|r| r[3] != "ok") {
        let patch = hex(row[2]);
        let mut d = stream(limits(row[1]));
        let mut at = 0;
        let mut latched = None;
        while at < patch.len() {
            match stream_next(&mut d, &patch[at..]) {
                Ok((k, _)) => at += k,
                Err(e) => {
                    latched = Some(e);
                    break;
                }
            }
        }
        let Some(e) = latched else {
            assert_eq!(error(stream_finish(&d).unwrap_err()), row[3], "{}", row[0]);
            continue;
        };
        assert_eq!(error(e), row[3], "{}", row[0]);
        for _ in 0..2 {
            match stream_next(&mut d, &patch) {
                Err(again) => assert_eq!(error(again), row[3], "{}", row[0]),
                Ok(_) => panic!("{}: a latched stream made progress", row[0]),
            }
        }
        assert_eq!(error(stream_finish(&d).unwrap_err()), row[3], "{}", row[0]);
    }
}
