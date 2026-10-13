//! Native no-clobber publication of a committed artifact (ADR 0022). The bytes are
//! staged under a private name beside the destination, made durable, and published
//! by a hard link, which fails rather than replacing an existing file. Each step's
//! failure maps to one explicit outcome; no step overwrites a file.

use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};

use vdiff_kernel::lifecycle::{Phase, State};

/// Filesystem operations the publication uses. The standard implementation is
/// `StdStorage`; tests inject faults through another implementation.
pub trait Storage {
    fn create_new(&mut self, path: &Path) -> io::Result<()>;
    fn write_all(&mut self, path: &Path, bytes: &[u8]) -> io::Result<()>;
    fn sync(&mut self, path: &Path) -> io::Result<()>;
    /// Creates `to` as a second name for `from`; fails if `to` already exists.
    fn link_new(&mut self, from: &Path, to: &Path) -> io::Result<()>;
    fn remove(&mut self, path: &Path) -> io::Result<()>;
    fn sync_dir(&mut self, dir: &Path) -> io::Result<()>;
}

/// The result of a publication that reached the link step or was refused first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Publication {
    /// The destination was created, the staged name removed and the directory synced.
    Published,
    /// The destination was created, but the directory sync failed: a crash may lose it.
    PublishedNotDurable,
    /// The destination was created, but the staged name could not be removed.
    PublishedWithStage,
    /// The destination already existed. Nothing was published or overwritten.
    Exists,
    /// Staging failed before the link step. The destination was not touched.
    StagingFailed,
    /// The link failed for another reason. The destination may or may not exist.
    Ambiguous,
}

/// A publication refused before any filesystem operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PublishError {
    /// Only a committed lifecycle may publish.
    NotCommitted,
    /// The destination has no file name to stage beside.
    NoFileName,
}

/// The private staged name for an artifact: the destination's file name, the
/// artifact identity and a fixed marker, all in the destination's directory.
fn staged_path(dest: &Path, artifact: usize) -> Result<PathBuf, PublishError> {
    let name = dest.file_name().ok_or(PublishError::NoFileName)?;
    let staged = format!(".{}.vdiff-stage-{}", name.to_string_lossy(), artifact);
    Ok(dest.with_file_name(staged))
}

/// Publishes `bytes` as `dest` if and only if the lifecycle is committed. The
/// staged name is derived from the committed artifact identity, so a commit for
/// one artifact cannot publish another.
pub fn publish<S: Storage>(
    store: &mut S,
    dest: &Path,
    committed: &State,
    bytes: &[u8],
) -> Result<Publication, PublishError> {
    if !matches!(committed.phase, Phase::Committed) {
        return Err(PublishError::NotCommitted);
    }
    let staged = staged_path(dest, committed.artifact)?;
    let dir = dest.parent().unwrap_or_else(|| Path::new("."));
    if store.create_new(&staged).is_err() {
        return Ok(Publication::StagingFailed);
    }
    if store.write_all(&staged, bytes).is_err() || store.sync(&staged).is_err() {
        let _ = store.remove(&staged);
        return Ok(Publication::StagingFailed);
    }
    match store.link_new(&staged, dest) {
        Ok(()) => {}
        Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
            let _ = store.remove(&staged);
            return Ok(Publication::Exists);
        }
        Err(_) => return Ok(Publication::Ambiguous),
    }
    let staged_removed = store.remove(&staged).is_ok();
    let dir_synced = store.sync_dir(dir).is_ok();
    Ok(match (staged_removed, dir_synced) {
        (true, true) => Publication::Published,
        (true, false) => Publication::PublishedNotDurable,
        (false, _) => Publication::PublishedWithStage,
    })
}

/// The standard filesystem. Its operations are the ones the publication needs and
/// nothing more: exclusive create, write, file sync, hard link, remove and directory sync.
pub struct StdStorage;

impl Storage for StdStorage {
    fn create_new(&mut self, path: &Path) -> io::Result<()> {
        OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(path)
            .map(drop)
    }

    fn write_all(&mut self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        OpenOptions::new().write(true).open(path)?.write_all(bytes)
    }

    fn sync(&mut self, path: &Path) -> io::Result<()> {
        File::open(path)?.sync_all()
    }

    fn link_new(&mut self, from: &Path, to: &Path) -> io::Result<()> {
        fs::hard_link(from, to)
    }

    fn remove(&mut self, path: &Path) -> io::Result<()> {
        fs::remove_file(path)
    }

    fn sync_dir(&mut self, dir: &Path) -> io::Result<()> {
        File::open(dir)?.sync_all()
    }
}
