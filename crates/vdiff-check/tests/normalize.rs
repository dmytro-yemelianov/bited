use vdiff_check::{apply, normalize};
use vdiff_contracts::patch::{Op, PatchProgram};
use vdiff_contracts::span::{Kind, NormalizeError, Span};

/// Accepts exactly `MAX`, `MAX-<digits>` or `<digits>`, like tools/fixtures.py.
fn length(s: &str) -> usize {
    let digits = |d: &str| {
        assert!(
            !d.is_empty() && d.bytes().all(|b| b.is_ascii_digit()),
            "malformed length {s}"
        );
        d.parse::<usize>().unwrap()
    };
    match s.strip_prefix("MAX") {
        Some("") => usize::MAX,
        Some(rest) => usize::MAX - digits(rest.strip_prefix('-').expect("malformed length")),
        None => digits(s),
    }
}

fn parse(s: &str) -> Vec<Span> {
    if s == "-" {
        return vec![];
    }
    s.split(',')
        .map(|span| {
            let (kind, len) = span.split_once(':').unwrap();
            let kind = match kind {
                "K" => Kind::Keep,
                "D" => Kind::Delete,
                "I" => Kind::Insert,
                _ => panic!("unknown fixture kind"),
            };
            Span {
                kind,
                len: length(len),
            }
        })
        .collect()
}

/// The production types derive no comparison traits, so tests compare keys.
fn key(span: &Span) -> (u8, usize) {
    let kind = match span.kind {
        Kind::Keep => 0,
        Kind::Delete => 1,
        Kind::Insert => 2,
    };
    (kind, span.len)
}

fn keys(spans: &[Span]) -> Vec<(u8, usize)> {
    spans.iter().map(key).collect()
}

fn error(e: NormalizeError) -> &'static str {
    match e {
        NormalizeError::ZeroLength => "zeroLength",
        NormalizeError::LengthOverflow => "lengthOverflow",
    }
}

#[test]
fn shared_fixtures() {
    for line in include_str!("../../../conformance/normalize.tsv").lines() {
        if line.starts_with('#') || line.is_empty() {
            continue;
        }
        let f: Vec<_> = line.split_whitespace().collect();
        assert_eq!(f.len(), 4);
        let input = parse(f[1]);
        let mut spans = input.clone();
        match normalize(&mut spans) {
            Ok(start) => {
                assert_eq!(f[2], "ok", "{}", f[0]);
                assert_eq!(keys(&spans[start..]), keys(&parse(f[3])), "{}", f[0]);
                assert_eq!(
                    keys(&spans[..start]),
                    keys(&input[..start]),
                    "{} frame",
                    f[0]
                );
            }
            Err(e) => assert_eq!(error(e), f[2], "{}", f[0]),
        }
    }
}

/// Independent oracle: expand to one kind per symbol, then run-length encode.
fn reference(spans: &[Span]) -> Option<Vec<(u8, usize)>> {
    let mut runs: Vec<(u8, usize)> = vec![];
    for span in spans {
        if span.len == 0 {
            return None;
        }
        for _ in 0..span.len {
            match runs.last_mut() {
                Some((kind, len)) if *kind == key(span).0 => *len += 1,
                _ => runs.push((key(span).0, 1)),
            }
        }
    }
    Some(runs)
}

/// Applies spans with the verified M0 executor, reading inserts in order from
/// one literal stream.
fn run(spans: &[Span], source: &[u8], literals: &[u8]) -> Vec<u8> {
    let mut offset = 0;
    let operations: Vec<Op> = spans
        .iter()
        .map(|span| match span.kind {
            Kind::Keep => Op::Keep(span.len),
            Kind::Delete => Op::Delete(span.len),
            Kind::Insert => {
                offset += span.len;
                Op::Insert {
                    offset: offset - span.len,
                    len: span.len,
                }
            }
        })
        .collect();
    let mut out = vec![0; source.len() + literals.len()];
    let program = PatchProgram {
        operations: &operations,
        literals,
    };
    let Ok(n) = apply(source, program, &mut out) else {
        panic!("valid span program was rejected");
    };
    out.truncate(n);
    out
}

fn programs(depth: usize, prefix: &mut Vec<Span>, all: &mut Vec<Vec<Span>>) {
    all.push(prefix.clone());
    if depth == 0 {
        return;
    }
    for kind in [Kind::Keep, Kind::Delete, Kind::Insert] {
        for len in 0..3 {
            prefix.push(Span { kind, len });
            programs(depth - 1, prefix, all);
            prefix.pop();
        }
    }
}

#[test]
fn exhaustive_small_programs() {
    let mut all = vec![];
    programs(5, &mut vec![], &mut all);
    assert_eq!(all.len(), 66430);
    for input in all {
        let mut spans = input.clone();
        let result = normalize(&mut spans);
        let Some(expected) = reference(&input) else {
            assert!(matches!(result, Err(NormalizeError::ZeroLength)));
            continue;
        };
        let start = result.unwrap_or_else(|_| panic!("unexpected error"));
        assert_eq!(keys(&spans[start..]), expected);
        assert_eq!(keys(&spans[..start]), keys(&input[..start]));

        let consumed: usize = input
            .iter()
            .filter(|s| !matches!(s.kind, Kind::Insert))
            .map(|s| s.len)
            .sum();
        let inserted: usize = input
            .iter()
            .filter(|s| matches!(s.kind, Kind::Insert))
            .map(|s| s.len)
            .sum();
        let source: Vec<u8> = (0..consumed as u8).collect();
        let literals: Vec<u8> = (100..100 + inserted as u8).collect();
        assert_eq!(
            run(&spans[start..], &source, &literals),
            run(&input, &source, &literals)
        );

        let canonical = keys(&spans[start..]);
        let mut again = spans[start..].to_vec();
        assert_eq!(normalize(&mut again).ok(), Some(0));
        assert_eq!(keys(&again), canonical);
    }
}
