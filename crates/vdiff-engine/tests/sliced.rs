use vdiff_contracts::diff::DiffError;
use vdiff_contracts::slicing::DiffOutcome;
use vdiff_contracts::span::{Kind, Span};
use vdiff_engine::{dp, sliced};

fn outcome(o: DiffOutcome) -> (u8, usize) {
    match o {
        DiffOutcome::Yield => (0, 0),
        DiffOutcome::Complete(n) => (1, n),
        DiffOutcome::Failed(DiffError::OutputCapacity) => (2, 0),
        DiffOutcome::Failed(DiffError::Workspace) => (3, 0),
    }
}

fn spans(s: &[Span]) -> Vec<(u8, usize)> {
    s.iter()
        .map(|s| {
            (
                match s.kind {
                    Kind::Keep => 0,
                    Kind::Delete => 1,
                    Kind::Insert => 2,
                },
                s.len,
            )
        })
        .collect()
}

const EMPTY: Span = Span {
    kind: Kind::Insert,
    len: 777,
};

fn run(
    a: &[u8],
    b: &[u8],
    capacity: usize,
    grants: &[usize],
) -> ((u8, usize), usize, Vec<(u8, usize)>) {
    let cells = dp::cells(a.len(), b.len()).ok().unwrap();
    let mut table = vec![999; cells + 3];
    let mut out = vec![EMPTY; capacity];
    let mut session = sliced::start(a, b, &mut table, &mut out).ok().unwrap();
    let mut total = 0;
    let mut calls = 0;
    let final_outcome;
    let mut previous = (0, 0);
    loop {
        let grant = grants[calls % grants.len()];
        let before = previous;
        let (report, next) = sliced::advance(session, grant);
        session = next;
        let state = outcome(report.outcome);
        assert!(report.work_used <= grant);
        if grant == 0 {
            assert_eq!(report.work_used, 0);
            assert_eq!(state, before);
        } else if before.0 == 0 {
            assert!(report.work_used > 0);
        }
        previous = state;
        total += report.work_used;
        calls += 1;
        assert!(calls <= (cells + a.len() + b.len() + 1) * grants.len());
        if state.0 != 0 {
            final_outcome = state;
            break;
        }
    }
    for grant in [0, 1, usize::MAX] {
        let (report, next) = sliced::advance(session, grant);
        session = next;
        assert_eq!(report.work_used, 0);
        assert_eq!(outcome(report.outcome), final_outcome);
    }
    let complete = sliced::into_output(session);
    match final_outcome {
        (1, n) => assert_eq!(complete.unwrap().len(), n),
        _ => assert!(complete.is_none()),
    }
    assert_eq!(&table[cells..], &[999; 3]);
    (final_outcome, total, spans(&out))
}

#[test]
fn zero_fuel_and_workspace_errors_do_not_write() {
    let mut table = [999; 9];
    let mut out = [EMPTY; 4];
    let session = sliced::start(b"ab", b"bb", &mut table, &mut out)
        .ok()
        .unwrap();
    let (report, session) = sliced::advance(session, 0);
    assert_eq!((report.work_used, outcome(report.outcome)), (0, (0, 0)));
    assert!(sliced::into_output(session).is_none());
    assert_eq!(table, [999; 9]);
    assert_eq!(spans(&out), vec![(2, 777); 4]);
    assert!(matches!(
        sliced::start(b"ab", b"bb", &mut table[..8], &mut out),
        Err(DiffError::Workspace)
    ));
    assert_eq!(table, [999; 9]);
    assert_eq!(spans(&out), vec![(2, 777); 4]);
}

#[test]
fn boundary_work_and_latched_outcomes() {
    assert_eq!(run(b"", b"", 0, &[0, 1]), ((1, 0), 1, vec![]));
    assert_eq!(
        run(b"ab", b"bb", 4, &[1]),
        ((1, 3), 12, vec![(1, 1), (0, 1), (2, 1), (2, 777)])
    );
    assert_eq!(run(b"ab", b"bb", 1, &[0, 2, 7]), ((2, 0), 11, vec![(1, 1)]));
    assert_eq!(run(b"a", b"b", 0, &[usize::MAX]), ((2, 0), 5, vec![]));
    assert_eq!(run(b"", b"abc", 1, &[2]), ((1, 1), 7, vec![(2, 3)]));
}

fn words() -> Vec<Vec<u8>> {
    let mut words = Vec::new();
    for len in 0..=7 {
        for bits in 0..(1 << len) {
            words.push((0..len).map(|i| b'a' + ((bits >> i) & 1) as u8).collect());
        }
    }
    words
}

#[test]
fn exhaustive_policy_and_partition_comparison() {
    let words = words();
    for a in &words {
        for b in &words {
            let cells = dp::cells(a.len(), b.len()).ok().unwrap();
            let mut table = vec![0; cells];
            let mut out = vec![EMPTY; a.len() + b.len()];
            let count = dp::diff(a, b, &mut table, &mut out).ok().unwrap();
            let reference = spans(&out);
            let work = cells + out[..count].iter().map(|s| s.len).sum::<usize>();
            for grants in [&[1][..], &[0, 2, 7][..], &[usize::MAX][..]] {
                let result = run(a, b, a.len() + b.len(), grants);
                assert_eq!(
                    result,
                    ((1, count), work, reference.clone()),
                    "{a:?} {b:?} {grants:?}"
                );
            }
            if count > 0 {
                let a_result = run(a, b, count - 1, &[1]);
                let b_result = run(a, b, count - 1, &[0, 3, usize::MAX]);
                assert_eq!(a_result, b_result, "capacity failure partition {a:?} {b:?}");
                assert_eq!(a_result.0, (2, 0));
            }
        }
    }
}

#[test]
fn shared_sliced_traces() {
    fn bytes(s: &str) -> Vec<u8> {
        if s == "-" {
            return vec![];
        }
        (0..s.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
            .collect()
    }
    for line in include_str!("../../../conformance/sliced.tsv").lines() {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let f: Vec<_> = line.split_whitespace().collect();
        assert_eq!(f.len(), 8);
        let (a, b) = (bytes(f[1]), bytes(f[2]));
        let mut table = vec![999; f[3].parse().unwrap()];
        let mut out = vec![EMPTY; f[4].parse().unwrap()];
        let initial_table = table.clone();
        let initial_out = spans(&out);
        let started = sliced::start(&a, &b, &mut table, &mut out);
        if f[6] == "workspace" {
            assert!(matches!(started, Err(DiffError::Workspace)), "{}", f[0]);
            assert_eq!(table, initial_table);
            assert_eq!(spans(&out), initial_out);
            continue;
        }
        let mut session = started.ok().unwrap();
        let grants: Vec<usize> = f[5].split(',').map(|v| v.parse().unwrap()).collect();
        let expected: Vec<_> = f[6].split(',').collect();
        assert_eq!(grants.len(), expected.len());
        for (grant, expected) in grants.into_iter().zip(&expected) {
            let (report, next) = sliced::advance(session, grant);
            session = next;
            let status = match report.outcome {
                DiffOutcome::Yield => "Y".to_owned(),
                DiffOutcome::Complete(n) => format!("C:{n}"),
                DiffOutcome::Failed(DiffError::OutputCapacity) => "E".to_owned(),
                DiffOutcome::Failed(DiffError::Workspace) => panic!("late workspace error"),
            };
            assert_eq!(
                format!("{}:{status}", report.work_used),
                *expected,
                "{}",
                f[0]
            );
        }
        let result = sliced::into_output(session);
        if expected.last().unwrap().contains(":C:") {
            let expected_spans: Vec<_> = if f[7] == "-" {
                vec![]
            } else {
                f[7].split(',')
                    .map(|v| {
                        let (k, n) = v.split_once(':').unwrap();
                        (
                            match k {
                                "K" => 0,
                                "D" => 1,
                                "I" => 2,
                                _ => panic!(),
                            },
                            n.parse().unwrap(),
                        )
                    })
                    .collect()
            };
            assert_eq!(spans(result.unwrap()), expected_spans, "{}", f[0]);
        } else {
            assert!(result.is_none(), "{}", f[0]);
        }
    }
}
