//! Native no-clobber publication of a committed artifact (ADR 0022). `publish` takes
//! the `Committed` token, which it consumes, so one commit publishes at most once. It
//! refuses a destination identity the commit did not authorize, before any filesystem
//! operation. The bytes are staged under a private name beside the destination through
//! one exclusive handle, which is written and synced; the stage is then published by a
//! hard link, which fails rather than replacing an existing file. Every outcome is
//! explicit, and the stage is removed on every outcome that does not publish it.

use std::ffi::OsString;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};

use crate::workflow::Committed;

/// The longest file name a common filesystem accepts.
const NAME_MAX: usize = 255;

/// Filesystem operations the publication uses. The standard implementation is
/// `StdStorage`; tests inject faults through another implementation.
pub trait Storage {
    /// Creates `path` exclusively, then writes and syncs `bytes` through that same
    /// handle, so the bytes never pass through a second name. An `AlreadyExists`
    /// error means the path was not created here.
    fn stage(&mut self, path: &Path, bytes: &[u8]) -> io::Result<()>;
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
    /// The commit authorized another destination identity.
    Binding,
    /// The destination has no file name to stage beside.
    NoFileName,
    /// The private staged name would exceed the filesystem's name limit.
    NameTooLong,
}

/// The directory a destination lives in. A bare name lives in the current directory.
fn parent_dir(dest: &Path) -> &Path {
    match dest.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        _ => Path::new("."),
    }
}

/// The private staged path for an artifact: a dot, the destination's file name, and
/// the artifact identity, all in the destination's directory.
fn staged_path(dest: &Path, identity: usize) -> Result<PathBuf, PublishError> {
    let name = dest.file_name().ok_or(PublishError::NoFileName)?;
    let mut staged = OsString::from(".");
    staged.push(name);
    staged.push(format!(".vdiff-stage-{identity}"));
    if staged.as_encoded_bytes().len() > NAME_MAX {
        return Err(PublishError::NameTooLong);
    }
    Ok(parent_dir(dest).join(staged))
}

/// Publishes the committed bytes as `dest`, for the destination identity the commit
/// authorized. The staged name is derived from the committed artifact identity, so a
/// commit for one artifact cannot publish another.
pub fn publish<S: Storage>(
    store: &mut S,
    dest: &Path,
    committed: Committed,
    destination: usize,
) -> Result<Publication, PublishError> {
    let lifecycle = committed.lifecycle();
    if lifecycle.destination() != destination {
        return Err(PublishError::Binding);
    }
    let staged = staged_path(dest, lifecycle.identity())?;
    let dir = parent_dir(dest);
    let (bytes, _) = committed.into_parts();
    if let Err(error) = store.stage(&staged, &bytes) {
        if error.kind() != io::ErrorKind::AlreadyExists {
            let _ = store.remove(&staged);
        }
        return Ok(Publication::StagingFailed);
    }
    match store.link_new(&staged, dest) {
        Ok(()) => {}
        Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
            let _ = store.remove(&staged);
            return Ok(Publication::Exists);
        }
        Err(_) => {
            let _ = store.remove(&staged);
            return Ok(Publication::Ambiguous);
        }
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
/// nothing more: an exclusive create that writes and syncs through its own handle, a
/// hard link, a remove and a directory sync.
pub struct StdStorage;

impl Storage for StdStorage {
    fn stage(&mut self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        let mut file = OpenOptions::new().write(true).create_new(true).open(path)?;
        file.write_all(bytes)?;
        file.sync_all()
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
