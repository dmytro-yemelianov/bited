use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};

use vdiff_host::publish::{publish, Publication, PublishError, StdStorage, Storage};
use vdiff_host::workflow::{diff, Committed, Policy};

#[derive(Clone, Copy, PartialEq)]
enum Op {
    Create,
    Write,
    Sync,
    Link,
    Remove,
    SyncDir,
}

/// An in-memory filesystem. A fault fails one operation. For a link, `effect` says
/// whether the link was created before the error was reported.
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
    fn stage(&mut self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        self.calls += 1;
        if self.files.contains_key(path) {
            return Err(io::Error::from(io::ErrorKind::AlreadyExists));
        }
        self.files.insert(path.to_path_buf(), Vec::new());
        self.check(Op::Create)?;
        // A failed write leaves a partial stage behind, which publication must remove.
        if let Some((Op::Write, kind, _)) = self.fault {
            self.files
                .insert(path.to_path_buf(), bytes[..bytes.len() / 2].to_vec());
            return Err(io::Error::from(kind));
        }
        self.files.insert(path.to_path_buf(), bytes.to_vec());
        self.check(Op::Sync)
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

const IDENTITY: usize = 3;
const DESTINATION: usize = 9;

fn committed(identity: usize, destination: usize) -> Committed {
    diff(b"abc", b"abd", &Policy::standard(), identity, destination)
        .unwrap_or_else(|e| panic!("diff: {}", e.describe()))
}

/// The VDP1 patch that the committed diff of the fixed inputs produces.
fn patch_bytes() -> Vec<u8> {
    committed(IDENTITY, DESTINATION).bytes().to_vec()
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

/// A committed lifecycle publishes once. A second commit to the same path refuses to
/// clobber the file, and no staged name is left behind.
#[test]
fn publishes_once_then_refuses_to_clobber() {
    let mut fake = Fake::default();
    let first = publish(
        &mut fake,
        &dest(),
        committed(IDENTITY, DESTINATION),
        DESTINATION,
    );
    assert_eq!(first, Ok(Publication::Published));
    assert_eq!(
        fake.files.get(&dest()).map(Vec::as_slice),
        Some(patch_bytes().as_slice())
    );
    assert_eq!(fake.synced_dirs, vec![PathBuf::from("/out")]);
    let second = publish(
        &mut fake,
        &dest(),
        committed(IDENTITY + 1, DESTINATION),
        DESTINATION,
    );
    assert_eq!(second, Ok(Publication::Exists));
    assert_eq!(
        fake.files.get(&dest()).map(Vec::as_slice),
        Some(patch_bytes().as_slice())
    );
    assert!(staged_names(&fake).is_empty(), "no staged name left behind");
}

/// A commit for another destination identity is refused before any filesystem
/// operation, and the artifact is not published there.
#[test]
fn refuses_a_destination_the_commit_did_not_authorize() {
    let mut fake = Fake::default();
    assert_eq!(
        publish(
            &mut fake,
            &dest(),
            committed(IDENTITY, DESTINATION),
            DESTINATION + 1
        ),
        Err(PublishError::Binding)
    );
    assert_eq!(fake.calls, 0, "no filesystem operation");
    assert!(fake.files.is_empty());
}

/// A failure while staging leaves the destination absent and removes the stage,
/// including a partial one left by a failed write.
#[test]
fn staging_failures_leave_the_destination_untouched() {
    for op in [Op::Create, Op::Write, Op::Sync] {
        let mut fake = Fake {
            fault: Some((op, io::ErrorKind::Other, false)),
            ..Fake::default()
        };
        assert_eq!(
            publish(
                &mut fake,
                &dest(),
                committed(IDENTITY, DESTINATION),
                DESTINATION
            ),
            Ok(Publication::StagingFailed),
            "staging fault"
        );
        assert!(!fake.files.contains_key(&dest()), "destination untouched");
        assert!(staged_names(&fake).is_empty(), "stage removed");
    }
}

/// A stage that already exists was not created here, so publication refuses to
/// stage over it and does not remove it.
#[test]
fn an_existing_stage_is_not_removed_by_a_failed_create() {
    let mut fake = Fake::default();
    let stage = PathBuf::from("/out/.result.bin.vdiff-stage-3");
    fake.files.insert(stage.clone(), b"someone else's".to_vec());
    assert_eq!(
        publish(
            &mut fake,
            &dest(),
            committed(IDENTITY, DESTINATION),
            DESTINATION
        ),
        Ok(Publication::StagingFailed)
    );
    assert_eq!(
        fake.files.get(&stage).map(Vec::as_slice),
        Some(&b"someone else's"[..])
    );
}

/// A link that fails without creating the destination, or that creates it before it
/// reports an error, is ambiguous and never a success. Either way the stage is removed.
#[test]
fn link_failure_is_ambiguous_and_removes_the_stage() {
    let mut without = Fake {
        fault: Some((Op::Link, io::ErrorKind::Other, false)),
        ..Fake::default()
    };
    assert_eq!(
        publish(
            &mut without,
            &dest(),
            committed(IDENTITY, DESTINATION),
            DESTINATION
        ),
        Ok(Publication::Ambiguous)
    );
    assert!(!without.files.contains_key(&dest()));
    assert!(
        staged_names(&without).is_empty(),
        "stage removed after a failed link"
    );
    let mut with = Fake {
        fault: Some((Op::Link, io::ErrorKind::Other, true)),
        ..Fake::default()
    };
    assert_eq!(
        publish(
            &mut with,
            &dest(),
            committed(IDENTITY, DESTINATION),
            DESTINATION
        ),
        Ok(Publication::Ambiguous)
    );
    assert!(with.files.contains_key(&dest()));
    assert!(
        staged_names(&with).is_empty(),
        "stage removed after a link that created the name"
    );
}

/// A failed directory sync and a failed stage removal are explicit outcomes.
#[test]
fn durability_and_stage_outcomes_are_explicit() {
    let mut no_sync = Fake {
        fault: Some((Op::SyncDir, io::ErrorKind::Other, false)),
        ..Fake::default()
    };
    assert_eq!(
        publish(
            &mut no_sync,
            &dest(),
            committed(IDENTITY, DESTINATION),
            DESTINATION
        ),
        Ok(Publication::PublishedNotDurable)
    );
    assert!(no_sync.files.contains_key(&dest()));
    let mut no_remove = Fake {
        fault: Some((Op::Remove, io::ErrorKind::Other, false)),
        ..Fake::default()
    };
    assert_eq!(
        publish(
            &mut no_remove,
            &dest(),
            committed(IDENTITY, DESTINATION),
            DESTINATION
        ),
        Ok(Publication::PublishedWithStage)
    );
    assert!(no_remove.files.contains_key(&dest()));
}

/// A bare file name lives in the current directory, so its directory sync targets
/// `.` and reports a durable publication.
#[test]
fn a_bare_name_syncs_the_current_directory() {
    let mut fake = Fake::default();
    assert_eq!(
        publish(
            &mut fake,
            Path::new("result.bin"),
            committed(IDENTITY, DESTINATION),
            DESTINATION
        ),
        Ok(Publication::Published)
    );
    assert_eq!(fake.synced_dirs, vec![PathBuf::from(".")]);
}

/// The staged name must fit the filesystem's name limit; a longer one is refused up
/// front, with no filesystem operation.
#[test]
fn an_over_long_name_is_refused_before_any_operation() {
    let mut fake = Fake::default();
    let long = format!("{}", "a".repeat(254));
    assert_eq!(
        publish(
            &mut fake,
            Path::new(&long),
            committed(IDENTITY, DESTINATION),
            DESTINATION
        ),
        Err(PublishError::NameTooLong)
    );
    assert_eq!(fake.calls, 0);
    let fits = "b".repeat(200);
    assert_eq!(
        publish(
            &mut fake,
            Path::new(&fits),
            committed(IDENTITY, DESTINATION),
            DESTINATION
        ),
        Ok(Publication::Published)
    );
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
        publish(
            &mut store,
            &target,
            committed(IDENTITY, DESTINATION),
            DESTINATION
        ),
        Ok(Publication::Published)
    );
    assert_eq!(std::fs::read(&target).unwrap_or_default(), patch_bytes());
    assert_eq!(
        publish(
            &mut store,
            &target,
            committed(IDENTITY + 1, DESTINATION),
            DESTINATION
        ),
        Ok(Publication::Exists)
    );
    assert_eq!(std::fs::read(&target).unwrap_or_default(), patch_bytes());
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
