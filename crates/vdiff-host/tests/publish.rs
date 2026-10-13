use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};

use vdiff_host::publish::{publish, Publication, PublishError, StdStorage, Storage};
use vdiff_kernel::lifecycle::{admit, step, Event, State};

#[derive(Clone, Copy, PartialEq)]
enum Op {
    Create,
    Write,
    Sync,
    Link,
    Remove,
    SyncDir,
}

/// An in-memory filesystem. A fault fails one operation; for a link, `effect`
/// says whether the link was created before the error was reported.
#[derive(Default)]
struct Fake {
    files: BTreeMap<PathBuf, Vec<u8>>,
    synced_dirs: Vec<PathBuf>,
    calls: usize,
    fault: Option<(Op, io::ErrorKind, bool)>,
}

impl Fake {
    fn check(&mut self, op: Op) -> io::Result<()> {
        self.calls += 1;
        match self.fault {
            Some((failing, kind, _)) if failing == op => Err(io::Error::from(kind)),
            _ => Ok(()),
        }
    }

    fn link(&mut self, from: &Path, to: &Path) -> io::Result<()> {
        if self.files.contains_key(to) {
            return Err(io::Error::from(io::ErrorKind::AlreadyExists));
        }
        let bytes = match self.files.get(from) {
            Some(bytes) => bytes.clone(),
            None => return Err(io::Error::from(io::ErrorKind::NotFound)),
        };
        self.files.insert(to.to_path_buf(), bytes);
        Ok(())
    }
}

impl Storage for Fake {
    fn create_new(&mut self, path: &Path) -> io::Result<()> {
        self.check(Op::Create)?;
        if self.files.contains_key(path) {
            return Err(io::Error::from(io::ErrorKind::AlreadyExists));
        }
        self.files.insert(path.to_path_buf(), Vec::new());
        Ok(())
    }

    fn write_all(&mut self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        self.check(Op::Write)?;
        match self.files.get_mut(path) {
            Some(file) => {
                *file = bytes.to_vec();
                Ok(())
            }
            None => Err(io::Error::from(io::ErrorKind::NotFound)),
        }
    }

    fn sync(&mut self, path: &Path) -> io::Result<()> {
        self.check(Op::Sync)?;
        if self.files.contains_key(path) {
            Ok(())
        } else {
            Err(io::Error::from(io::ErrorKind::NotFound))
        }
    }

    fn link_new(&mut self, from: &Path, to: &Path) -> io::Result<()> {
        self.calls += 1;
        if let Some((Op::Link, kind, effect)) = self.fault {
            if effect {
                let _ = self.link(from, to);
            }
            return Err(io::Error::from(kind));
        }
        self.link(from, to)
    }

    fn remove(&mut self, path: &Path) -> io::Result<()> {
        self.check(Op::Remove)?;
        self.files
            .remove(path)
            .map(drop)
            .ok_or_else(|| io::Error::from(io::ErrorKind::NotFound))
    }

    fn sync_dir(&mut self, dir: &Path) -> io::Result<()> {
        self.check(Op::SyncDir)?;
        self.synced_dirs.push(dir.to_path_buf());
        Ok(())
    }
}

fn committed() -> State {
    let s = admit(3, 10);
    let s = step(&s, Event::Seal(3)).unwrap_or_else(|_| panic!("seal"));
    let s = step(&s, Event::Validate(true)).unwrap_or_else(|_| panic!("validate"));
    let s = step(&s, Event::Authorize(9)).unwrap_or_else(|_| panic!("authorize"));
    step(&s, Event::Commit(0, 9)).unwrap_or_else(|_| panic!("commit"))
}

fn dest() -> PathBuf {
    PathBuf::from("/out/result.bin")
}

fn staged_names(fake: &Fake) -> Vec<PathBuf> {
    fake.files
        .keys()
        .filter(|p| p.to_string_lossy().contains(".vdiff-stage-"))
        .cloned()
        .collect()
}

/// A committed lifecycle publishes the bytes once; a second publication refuses to
/// clobber the file, and no staged name is left behind.
#[test]
fn publishes_once_then_refuses_to_clobber() {
    let mut fake = Fake::default();
    let first = publish(&mut fake, &dest(), &committed(), b"first");
    assert_eq!(first, Ok(Publication::Published));
    assert_eq!(
        fake.files.get(&dest()).map(Vec::as_slice),
        Some(&b"first"[..])
    );
    assert_eq!(fake.synced_dirs, vec![PathBuf::from("/out")]);
    let second = publish(&mut fake, &dest(), &committed(), b"second");
    assert_eq!(second, Ok(Publication::Exists));
    assert_eq!(
        fake.files.get(&dest()).map(Vec::as_slice),
        Some(&b"first"[..])
    );
    assert!(staged_names(&fake).is_empty(), "no staged name left behind");
}

/// Only a committed lifecycle may publish; a refusal performs no filesystem operation.
#[test]
fn refuses_unless_committed_without_touching_the_filesystem() {
    let mut fake = Fake::default();
    let tentative = admit(3, 10);
    assert_eq!(
        publish(&mut fake, &dest(), &tentative, b"abc"),
        Err(PublishError::NotCommitted)
    );
    let sealed = step(&tentative, Event::Seal(3)).unwrap_or_else(|_| panic!("seal"));
    assert_eq!(
        publish(&mut fake, &dest(), &sealed, b"abc"),
        Err(PublishError::NotCommitted)
    );
    assert_eq!(fake.calls, 0);
}

/// A failure while staging leaves the destination absent and the staged name removed.
#[test]
fn staging_failures_leave_the_destination_untouched() {
    for op in [Op::Create, Op::Write, Op::Sync] {
        let mut fake = Fake {
            fault: Some((op, io::ErrorKind::Other, false)),
            ..Fake::default()
        };
        assert_eq!(
            publish(&mut fake, &dest(), &committed(), b"abc"),
            Ok(Publication::StagingFailed),
            "staging fault"
        );
        assert!(!fake.files.contains_key(&dest()), "destination untouched");
        assert!(staged_names(&fake).is_empty(), "stage removed");
    }
}

/// A link that fails without creating the destination is refused, and a link that
/// creates it before reporting an error is reported as ambiguous, not as success.
#[test]
fn link_failure_is_ambiguous_and_never_silently_published() {
    let mut without = Fake {
        fault: Some((Op::Link, io::ErrorKind::Other, false)),
        ..Fake::default()
    };
    assert_eq!(
        publish(&mut without, &dest(), &committed(), b"abc"),
        Ok(Publication::Ambiguous)
    );
    assert!(!without.files.contains_key(&dest()));
    let mut with = Fake {
        fault: Some((Op::Link, io::ErrorKind::Other, true)),
        ..Fake::default()
    };
    assert_eq!(
        publish(&mut with, &dest(), &committed(), b"abc"),
        Ok(Publication::Ambiguous)
    );
    assert!(with.files.contains_key(&dest()));
}

/// A failed directory sync and a failed stage removal are explicit outcomes.
#[test]
fn durability_and_stage_outcomes_are_explicit() {
    let mut no_sync = Fake {
        fault: Some((Op::SyncDir, io::ErrorKind::Other, false)),
        ..Fake::default()
    };
    assert_eq!(
        publish(&mut no_sync, &dest(), &committed(), b"abc"),
        Ok(Publication::PublishedNotDurable)
    );
    assert!(no_sync.files.contains_key(&dest()));
    let mut no_remove = Fake {
        fault: Some((Op::Remove, io::ErrorKind::Other, false)),
        ..Fake::default()
    };
    assert_eq!(
        publish(&mut no_remove, &dest(), &committed(), b"abc"),
        Ok(Publication::PublishedWithStage)
    );
    assert!(no_remove.files.contains_key(&dest()));
}

/// The standard filesystem publishes into a real directory once and never overwrites.
#[test]
fn standard_filesystem_round_trip_never_overwrites() {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let dir = std::env::temp_dir().join(format!("vdiff-publish-{}-{nanos}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap_or_else(|_| panic!("temp directory"));
    let target = dir.join("result.bin");
    let mut store = StdStorage;
    assert_eq!(
        publish(&mut store, &target, &committed(), b"first"),
        Ok(Publication::Published)
    );
    assert_eq!(std::fs::read(&target).unwrap_or_default(), b"first");
    assert_eq!(
        publish(&mut store, &target, &committed(), b"second"),
        Ok(Publication::Exists)
    );
    assert_eq!(std::fs::read(&target).unwrap_or_default(), b"first");
    let names: Vec<String> = std::fs::read_dir(&dir)
        .map(|entries| {
            entries
                .filter_map(|e| e.ok().map(|e| e.file_name().to_string_lossy().into_owned()))
                .collect()
        })
        .unwrap_or_default();
    assert_eq!(
        names,
        vec!["result.bin".to_string()],
        "only the destination remains"
    );
    let _ = std::fs::remove_dir_all(&dir);
}
