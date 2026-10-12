use vdiff_contracts::initialization::{InitOutcome, InitializationSink};
use vdiff_kernel::initialization;

#[derive(Default)]
struct Sink {
    attempts: Vec<u8>,
    cells: usize,
    spans: usize,
    fail_after: Option<usize>,
}

impl Sink {
    fn push(&mut self, action: u8) -> bool {
        let accepted = self.fail_after != Some(self.attempts.len());
        self.attempts.push(action);
        if accepted {
            if action == 0 {
                self.cells += 1;
            } else {
                self.spans += 1;
            }
        }
        accepted
    }
}

impl InitializationSink for Sink {
    fn push_cell(&mut self) -> bool {
        self.push(0)
    }
    fn push_span(&mut self) -> bool {
        self.push(1)
    }
}

fn outcome(o: InitOutcome) -> char {
    match o {
        InitOutcome::Yield => 'Y',
        InitOutcome::Complete => 'C',
        InitOutcome::Failed => 'F',
    }
}

#[test]
fn shared_initialization_traces() {
    for line in include_str!("../../../conformance/initialization.tsv").lines() {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let f: Vec<_> = line.split_whitespace().collect();
        assert_eq!(f.len(), 8);
        let cells: usize = f[1].parse().unwrap();
        let spans: usize = f[2].parse().unwrap();
        let mut state = initialization::start(cells, spans);
        let mut sink = Sink {
            fail_after: if f[3] == "-" {
                None
            } else {
                Some(f[3].parse().unwrap())
            },
            ..Sink::default()
        };
        let grants: Vec<usize> = f[4].split(',').map(|v| v.parse().unwrap()).collect();
        let reports: Vec<_> = f[5].split(',').collect();
        assert_eq!(grants.len(), reports.len());
        let mut work = 0;
        for (grant, expected) in grants.into_iter().zip(reports) {
            let report = initialization::advance(&mut state, &mut sink, grant);
            work += report.work_used;
            assert_eq!(
                format!("{}:{}", report.work_used, outcome(report.outcome)),
                expected,
                "{}",
                f[0]
            );
        }
        assert_eq!(sink.cells, f[6].parse().unwrap(), "{}", f[0]);
        assert_eq!(sink.spans, f[7].parse().unwrap(), "{}", f[0]);
        assert_eq!(work, sink.attempts.len(), "{}", f[0]);
        for (i, &action) in sink.attempts.iter().enumerate() {
            assert_eq!(action, u8::from(i >= cells), "{}", f[0]);
        }
    }
}

#[test]
fn exhaustive_prefixes_match_closed_form_work_and_failures() {
    let mut traces = 0;
    for cells in 0..=5 {
        for spans in 0..=5 {
            let total = cells + spans;
            for fail in 0..=total + 1 {
                for encoded in 0..81 {
                    let mut digits = encoded;
                    let mut state = initialization::start(cells, spans);
                    let mut sink = Sink {
                        fail_after: Some(fail),
                        ..Sink::default()
                    };
                    let failure = fail < total;
                    let required = if failure { fail + 1 } else { total };
                    let mut used = 0;
                    for _ in 0..4 {
                        let grant = digits % 3;
                        digits /= 3;
                        let expected_used = grant.min(required - used);
                        let report = initialization::advance(&mut state, &mut sink, grant);
                        assert_eq!(report.work_used, expected_used);
                        used += expected_used;
                        let expected_status = if used < required {
                            'Y'
                        } else if failure {
                            'F'
                        } else {
                            'C'
                        };
                        assert_eq!(outcome(report.outcome), expected_status);
                        let successful = used - usize::from(failure && used == required);
                        assert_eq!(sink.cells, successful.min(cells));
                        assert_eq!(sink.spans, successful.saturating_sub(cells));
                        assert_eq!(sink.attempts.len(), used);
                    }
                    for (i, &action) in sink.attempts.iter().enumerate() {
                        assert_eq!(action, u8::from(i >= cells));
                    }
                    traces += 1;
                }
            }
        }
    }
    assert_eq!(traces, 20412);
}

#[test]
fn native_max_counts_do_not_require_aggregate_arithmetic_or_allocation() {
    let mut state = initialization::start(usize::MAX, usize::MAX);
    let mut sink = Sink {
        fail_after: Some(0),
        ..Sink::default()
    };
    let zero = initialization::advance(&mut state, &mut sink, 0);
    assert_eq!((zero.work_used, outcome(zero.outcome)), (0, 'Y'));
    assert!(sink.attempts.is_empty());
    let failed = initialization::advance(&mut state, &mut sink, 1);
    assert_eq!((failed.work_used, outcome(failed.outcome)), (1, 'F'));
    for grant in [0, 1, usize::MAX] {
        let report = initialization::advance(&mut state, &mut sink, grant);
        assert_eq!((report.work_used, outcome(report.outcome)), (0, 'F'));
    }
    assert_eq!(sink.attempts, [0]);
    assert_eq!((sink.cells, sink.spans), (0, 0));
}
