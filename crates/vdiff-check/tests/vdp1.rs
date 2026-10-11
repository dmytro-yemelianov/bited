use vdiff_check::vdp1::{decoder, finish, header_bytes, next};
use vdiff_contracts::span::Kind;
use vdiff_contracts::vdp1::{DecodeError, Event, Limits};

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
    let mut d = decoder(limits);
    let mut spans = vec![];
    let mut literals = vec![];
    let mut headers = 0;
    let mut begin = 0;
    for &end in cuts.iter().chain([bytes.len()].iter()) {
        let mut rest = &bytes[begin..end.max(begin)];
        while !rest.is_empty() {
            let (k, ev) = next(&mut d, rest)?;
            assert!(k > 0 && k <= rest.len(), "progress");
            match ev {
                Some(Event::Header(_)) => headers += 1,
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
    finish(&d)?;
    assert_eq!(headers, 1);
    Ok((spans, literals, header_bytes(&d)[48..].to_vec()))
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
