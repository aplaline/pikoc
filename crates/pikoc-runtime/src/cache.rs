//! The compiler's cache in the temporary directory, `$TMPDIR/pikoc-cache`. It holds
//! executables that `pikoc run` runs and objects that are linked into programs, at names that
//! can be guessed, and on Linux `/tmp` is everyone's: a directory that someone else made, or
//! can write to, must not be used.

use std::path::{Path, PathBuf};

/// The cache directory: `$TMPDIR/pikoc-cache`, made for the user alone. When that name is
/// another user's, `pikoc-cache-<uid>`; when that is too, a new directory for this process.
pub fn cache_dir() -> PathBuf {
    let tmp = std::env::temp_dir();
    #[cfg(unix)]
    {
        private_in(&tmp, unsafe { libc::geteuid() })
    }
    // (Windows' temporary directory is in the user's profile.)
    #[cfg(not(unix))]
    tmp.join("pikoc-cache")
}

#[cfg(unix)]
fn private_in(tmp: &Path, uid: u32) -> PathBuf {
    let shared = tmp.join("pikoc-cache");
    let own = tmp.join(format!("pikoc-cache-{uid}"));
    for dir in [shared, own] {
        if make_private(&dir, uid) {
            return dir;
        }
    }
    static FRESH: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    FRESH
        .get_or_init(|| {
            for n in 0..1000 {
                let dir = tmp.join(format!("pikoc-cache-{uid}-{}-{n}", std::process::id()));
                // (Made here, or it isn't ours.)
                if create(&dir).is_ok() {
                    return dir;
                }
            }
            // Nothing can be made here: a name whose use fails, never someone else's directory.
            tmp.join("pikoc-cache-unavailable/\0")
        })
        .clone()
}

/// Makes `dir` for its owner alone; an error if there's anything at that name.
#[cfg(unix)]
fn create(dir: &Path) -> std::io::Result<()> {
    use std::os::unix::fs::DirBuilderExt;
    std::fs::DirBuilder::new().mode(0o700).create(dir)
}

/// Whether `dir` is (now) a directory of user `uid` that nobody else can write to.
#[cfg(unix)]
fn make_private(dir: &Path, uid: u32) -> bool {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    // (A temporary directory that doesn't exist yet, as `create_dir_all` made it.)
    if let Some(parent) = dir.parent() {
        let _ = std::fs::create_dir_all(parent);
    }
    let _ = create(dir);
    // (Not following a link, which could be anyone's.)
    let Ok(m) = std::fs::symlink_metadata(dir) else {
        return false;
    };
    if !m.is_dir() || m.uid() != uid {
        return false;
    }
    // One that an earlier version made under a umask that lets a group write.
    m.mode() & 0o022 == 0
        || std::fs::set_permissions(dir, std::fs::Permissions::from_mode(0o700)).is_ok()
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::os::unix::fs::{MetadataExt, PermissionsExt};

    #[test]
    fn only_a_private_directory_is_used() {
        let tmp = std::env::temp_dir().join(format!("pikoc-cache-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        let uid = std::fs::metadata(&tmp).unwrap().uid();
        let mode = |p: &Path| std::fs::metadata(p).unwrap().mode() & 0o777;
        let shared = tmp.join("pikoc-cache");

        // Made for the user alone, and used again.
        assert_eq!(private_in(&tmp, uid), shared);
        assert_eq!(mode(&shared), 0o700);
        assert_eq!(private_in(&tmp, uid), shared);
        // Others could write to it: closed.
        std::fs::set_permissions(&shared, std::fs::Permissions::from_mode(0o775)).unwrap();
        assert_eq!(private_in(&tmp, uid), shared);
        assert_eq!(mode(&shared), 0o700);

        // A link, even to a directory of the user's.
        std::fs::remove_dir(&shared).unwrap();
        std::fs::create_dir(tmp.join("elsewhere")).unwrap();
        std::os::unix::fs::symlink("elsewhere", &shared).unwrap();
        let own = tmp.join(format!("pikoc-cache-{uid}"));
        assert_eq!(private_in(&tmp, uid), own);

        // Another user's directories (these are, for the user after this one).
        std::fs::create_dir(tmp.join(format!("pikoc-cache-{}", uid + 1))).unwrap();
        std::fs::remove_file(&shared).unwrap();
        std::fs::create_dir(&shared).unwrap();
        let fresh = private_in(&tmp, uid + 1);
        assert_eq!(
            fresh,
            tmp.join(format!("pikoc-cache-{}-{}-0", uid + 1, std::process::id()))
        );
        assert_eq!(mode(&fresh), 0o700);
        let _ = std::fs::remove_dir_all(&tmp);
    }
}
