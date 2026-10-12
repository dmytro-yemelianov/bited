use vdiff_check::apply;
use vdiff_contracts::diff::DiffError;
use vdiff_contracts::patch::{Op, PatchProgram};
use vdiff_contracts::plan::PolicyId;
use vdiff_contracts::span::{Kind, Span};
use vdiff_engine::{cells, diff};

fn hex(s: &str) -> Vec<u8> {
    if s == "-" {
        return vec![];
    }
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn render(spans: &[Span]) -> String {
    if spans.is_empty() {
        return "-".to_string();
    }
    spans
        .iter()
        .map(|s| {
            let k = match s.kind {
                Kind::Keep => "K",
                Kind::Delete => "D",
                Kind::Insert => "I",
            };
            format!("{k}:{}", s.len)
        })
        .collect::<Vec<_>>()
        .join(",")
}

const FILL: Span = Span {
    kind: Kind::Keep,
    len: 7,
};

/// Runs the solver with an exact table and `room` output entries.
fn run(source: &[u8], target: &[u8], room: usize) -> (Result<usize, DiffError>, Vec<Span>) {
    let Ok(size) = cells(source.len(), target.len()) else {
        panic!("cell count");
    };
    let mut table = vec![0; size];
    let mut out = vec![FILL; room];
    let r = diff(source, target, &mut table, &mut out);
    (r, out)
}

/// Lowers the spans to an M0 program whose literal pool is the target, and
/// applies it with the verified executor.
fn reconstruct(source: &[u8], target: &[u8], spans: &[Span]) -> Vec<u8> {
    let mut at = 0;
    let operations: Vec<Op> = spans
        .iter()
        .map(|s| match s.kind {
            Kind::Keep => {
                at += s.len;
                Op::Keep(s.len)
            }
            Kind::Delete => Op::Delete(s.len),
            Kind::Insert => {
                at += s.len;
                Op::Insert {
                    offset: at - s.len,
                    len: s.len,
                }
            }
        })
        .collect();
    let mut out = vec![0; target.len()];
    let program = PatchProgram {
        operations: &operations,
        literals: target,
    };
    let n = apply(source, program, &mut out).unwrap_or_else(|_| panic!("script rejected"));
    out.truncate(n);
    out
}

fn cost(spans: &[Span]) -> usize {
    spans
        .iter()
        .filter(|s| !matches!(s.kind, Kind::Keep))
        .map(|s| s.len)
        .sum()
}

fn canonical(spans: &[Span]) -> bool {
    spans.iter().all(|s| s.len > 0)
        && spans
            .windows(2)
            .all(|w| std::mem::discriminant(&w[0].kind) != std::mem::discriminant(&w[1].kind))
}

/// Longest common subsequence by enumerating every subsequence of `a`: an
/// oracle independent of the dynamic program.
fn lcs(a: &[u8], b: &[u8]) -> usize {
    let mut best = 0;
    for mask in 0u32..(1 << a.len()) {
        let sub: Vec<u8> = (0..a.len())
            .filter(|i| mask & (1 << i) != 0)
            .map(|i| a[i])
            .collect();
        let mut rest = b.iter();
        if sub.len() > best && sub.iter().all(|x| rest.any(|y| y == x)) {
            best = sub.len();
        }
    }
    best
}

fn rows() -> Vec<Vec<&'static str>> {
    include_str!("../../../conformance/diff.tsv")
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(|l| l.split('\t').collect())
        .collect()
}

#[test]
fn golden_scripts() {
    for row in rows() {
        let (source, target) = (hex(row[1]), hex(row[2]));
        for spare in [0, 1, source.len() + target.len()] {
            let expected = if row[3] == "-" {
                0
            } else {
                row[3].split(',').count()
            };
            let (r, out) = run(&source, &target, expected + spare);
            let k = r.unwrap_or_else(|_| panic!("{} rejected", row[0]));
            assert_eq!(render(&out[..k]), row[3], "{}", row[0]);
            assert!(out[k..].iter().all(|s| s.len == 7), "{} frame", row[0]);
            assert_eq!(
                reconstruct(&source, &target, &out[..k]),
                target,
                "{}",
                row[0]
            );
        }
    }
}

/// Every pair of binary sequences of length at most seven (65,025 pairs).
#[test]
fn exhaustive_binary_pairs() {
    let sequences: Vec<Vec<u8>> = (0..=7)
        .flat_map(|n| (0u32..(1 << n)).map(move |m| (0..n).map(|i| (m >> i & 1) as u8).collect()))
        .collect();
    assert_eq!(sequences.len() * sequences.len(), 65_025);
    for source in &sequences {
        for target in &sequences {
            let (r, out) = run(source, target, source.len() + target.len());
            let Ok(k) = r else {
                panic!("{source:?} -> {target:?} rejected");
            };
            let spans = &out[..k];
            assert!(
                vdiff_check::plan::validate(source, target, spans, PolicyId::DpDeleteFirstV1)
                    .is_ok()
            );
            assert!(canonical(spans), "{source:?} -> {target:?}");
            assert_eq!(reconstruct(source, target, spans), *target);
            let lcs = lcs(source, target);
            assert_eq!(cost(spans), source.len() + target.len() - 2 * lcs);
        }
    }
}

#[test]
fn workspace_is_checked_first() {
    let (source, target) = (b"ab".as_slice(), b"bb".as_slice());
    assert_eq!(cells(2, 2).ok(), Some(9));
    assert!(matches!(cells(usize::MAX, 0), Err(DiffError::Workspace)));
    assert!(matches!(cells(1 << 32, 1 << 32), Err(DiffError::Workspace)));
    assert_eq!(cells((1 << 32) - 2, 1 << 32).ok(), Some(usize::MAX));
    assert!(matches!(
        cells((1 << 32) - 1, 1 << 32),
        Err(DiffError::Workspace)
    ));
    let mut table = vec![0; 8];
    let mut out = vec![FILL; 0];
    let r = diff(source, target, &mut table, &mut out);
    assert!(matches!(r, Err(DiffError::Workspace)));
    let mut out = vec![FILL; 3];
    let r = diff(source, target, &mut table, &mut out);
    assert!(matches!(r, Err(DiffError::Workspace)));
    assert!(out.iter().all(|s| s.len == 7), "no work before the check");
}

#[test]
fn output_capacity_is_exact() {
    for row in rows() {
        let (source, target) = (hex(row[1]), hex(row[2]));
        let expected = if row[3] == "-" {
            0
        } else {
            row[3].split(',').count()
        };
        if expected > 0 {
            let (r, _) = run(&source, &target, expected - 1);
            assert!(matches!(r, Err(DiffError::OutputCapacity)), "{}", row[0]);
        }
    }
}
