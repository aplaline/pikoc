//! Git sources of packages (spec §8.3, decision 285), through the system `git`: a mirror of
//! each repository in the cache (`<cache>/pikoc/git/<url hash>/mirror`), and one checkout of
//! each commit used (`…/<commit>`, plain files, no `.git`). A package's content hash is
//! `sha256:` over its files sorted by path (each path, a NUL, the length, the bytes).

use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::process::Command;

fn git(args: &[&str]) -> Result<String, String> {
    let out = Command::new("git")
        .args(args)
        .env("GIT_TERMINAL_PROMPT", "0")
        .output()
        .map_err(|e| format!("cannot run git: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "git {} failed: {}",
            args.join(" "),
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
}

/// The cache directory of a repository.
fn repo_dir(url: &str) -> PathBuf {
    let h = Sha256::digest(url.as_bytes());
    let short: String = h.iter().take(8).map(|b| format!("{b:02x}")).collect();
    crate::fingerprint::cache_dir()
        .join("pikoc")
        .join("git")
        .join(short)
}

/// Runs `f` holding an exclusive lock on `url`'s cache directory: `pikoc lint` and `pikoc test`
/// resolve dependencies from parallel workers (and processes), which must not clone, fetch or
/// check out the same repository at once (#195).
fn locked<T>(url: &str, f: impl FnOnce() -> Result<T, String>) -> Result<T, String> {
    let dir = repo_dir(url);
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let lock = std::fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(dir.join(".lock"))
        .map_err(|e| format!("cannot lock the cache of {url}: {e}"))?;
    lock.lock()
        .map_err(|e| format!("cannot lock the cache of {url}: {e}"))?;
    let out = f();
    drop(lock);
    out
}

/// The mirror of `url` in the cache, cloned or updated (`update`: fetch new refs; needs the
/// network).
fn mirror(url: &str, update: bool) -> Result<PathBuf, String> {
    // (A manifest's URL must not be read as an option of git's, `--upload-pack=…`.)
    if url.starts_with('-') {
        return Err(format!("`{url}` isn't a git URL"));
    }
    let dir = repo_dir(url).join("mirror");
    if !dir.join("HEAD").exists() {
        std::fs::create_dir_all(dir.parent().expect("parent")).map_err(|e| e.to_string())?;
        git(&[
            "clone",
            "--quiet",
            "--mirror",
            "--",
            url,
            &dir.display().to_string(),
        ])?;
    } else if update {
        git(&[
            "--git-dir",
            &dir.display().to_string(),
            "fetch",
            "--quiet",
            "--prune",
            "origin",
        ])?;
    }
    Ok(dir)
}

/// The commit a tag, branch or revision names (fetching the repository first).
pub fn resolve(url: &str, pin: &crate::packages::GitPin) -> Result<String, String> {
    locked(url, || resolve_unlocked(url, pin))
}

fn resolve_unlocked(url: &str, pin: &crate::packages::GitPin) -> Result<String, String> {
    use crate::packages::GitPin;
    let m = mirror(url, true)
        .map_err(|e| format!("cannot fetch {url} (for its {}): {e}", describe(pin)))?;
    let spec = match pin {
        GitPin::Tag(t) => format!("refs/tags/{t}^{{commit}}"),
        GitPin::Branch(b) => format!("refs/heads/{b}^{{commit}}"),
        GitPin::Rev(r) => format!("{r}^{{commit}}"),
        GitPin::Default => "HEAD^{commit}".into(),
    };
    git(&[
        "--git-dir",
        &m.display().to_string(),
        "rev-parse",
        "--verify",
        "--quiet",
        &spec,
    ])
    .map_err(|_| format!("{url} has no {}", describe(pin)))
}

/// The repository's tags (fetching it first).
pub fn tags(url: &str) -> Result<Vec<String>, String> {
    locked(url, || tags_unlocked(url))
}

fn tags_unlocked(url: &str) -> Result<Vec<String>, String> {
    let m = mirror(url, true).map_err(|e| format!("cannot fetch {url}: {e}"))?;
    let out = git(&["--git-dir", &m.display().to_string(), "tag", "--list"])?;
    Ok(out
        .lines()
        .map(str::to_string)
        .filter(|t| !t.is_empty())
        .collect())
}

pub fn describe(pin: &crate::packages::GitPin) -> String {
    use crate::packages::GitPin;
    match pin {
        GitPin::Tag(t) => format!("tag `{t}`"),
        GitPin::Branch(b) => format!("branch `{b}`"),
        GitPin::Rev(r) => format!("revision `{r}`"),
        GitPin::Default => "default branch".into(),
    }
}

/// Whether `s` is a full commit ID (SHA-1 or SHA-256, in hex).
fn is_commit(s: &str) -> bool {
    matches!(s.len(), 40 | 64) && s.bytes().all(|b| b.is_ascii_hexdigit())
}

/// The checkout of `commit` in the cache: made from the mirror (cloning it if `fetch` allows,
/// when the cache has neither), or `None` when it isn't cached and fetching isn't allowed.
pub fn checkout(url: &str, commit: &str, fetch: bool) -> Result<Option<PathBuf>, String> {
    // It names a directory in the cache and comes from `project.lock`, which may be anyone's:
    // a path in its place would check out over (and first remove) a directory elsewhere.
    if !is_commit(commit) {
        return Err(format!(
            "`{commit}` (the commit of {url} in project.lock) isn't a commit ID"
        ));
    }
    let dir = repo_dir(url).join(commit);
    if dir.join(".pikoc-checkout").exists() {
        return Ok(Some(dir));
    }
    locked(url, || checkout_unlocked(url, commit, fetch))
}

fn checkout_unlocked(url: &str, commit: &str, fetch: bool) -> Result<Option<PathBuf>, String> {
    let dir = repo_dir(url).join(commit);
    // Another worker may have made it while this one waited for the lock.
    if dir.join(".pikoc-checkout").exists() {
        return Ok(Some(dir));
    }
    let m = repo_dir(url).join("mirror");
    if !m.join("HEAD").exists() {
        if !fetch {
            return Ok(None);
        }
        mirror(url, false)?;
    }
    let has = git(&[
        "--git-dir",
        &m.display().to_string(),
        "cat-file",
        "-e",
        &format!("{commit}^{{commit}}"),
    ])
    .is_ok();
    if !has {
        if !fetch {
            return Ok(None);
        }
        mirror(url, true)?;
    }
    // (Written next to the final place, then renamed: an interrupted checkout leaves nothing.)
    let tmp = repo_dir(url).join(format!("{commit}.tmp"));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).map_err(|e| e.to_string())?;
    git(&[
        "--git-dir",
        &m.display().to_string(),
        "--work-tree",
        &tmp.display().to_string(),
        "checkout",
        "--quiet",
        "--force",
        commit,
        "--",
        ".",
    ])?;
    std::fs::write(tmp.join(".pikoc-checkout"), commit).map_err(|e| e.to_string())?;
    std::fs::rename(&tmp, &dir).map_err(|e| e.to_string())?;
    Ok(Some(dir))
}

/// A package directory's content hash (`sha256:…`): its files sorted by path, without `.git`,
/// the cache's marker and the lockfile. A symbolic link counts as a file holding its target's
/// path (what git stores, and checks out where there are no links): following it could leave the
/// package or never end.
pub fn content_hash(dir: &Path) -> Result<String, String> {
    let mut files = Vec::new();
    collect(dir, dir, &mut files).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    files.sort();
    let mut h = Sha256::new();
    for rel in files {
        let path = dir.join(&rel);
        let bytes = if path.is_symlink() {
            let target = std::fs::read_link(&path).map_err(|e| e.to_string())?;
            target.to_string_lossy().replace('\\', "/").into_bytes()
        } else {
            std::fs::read(&path).map_err(|e| e.to_string())?
        };
        h.update(rel.as_bytes());
        h.update([0]);
        h.update((bytes.len() as u64).to_le_bytes());
        h.update(&bytes);
    }
    let digest: String = h.finalize().iter().map(|b| format!("{b:02x}")).collect();
    Ok(format!("sha256:{digest}"))
}

fn collect(root: &Path, dir: &Path, out: &mut Vec<String>) -> std::io::Result<()> {
    for e in std::fs::read_dir(dir)? {
        let e = e?;
        let p = e.path();
        let name = p
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .to_string();
        if name == ".git" || name == ".pikoc-checkout" || name == "project.lock" {
            continue;
        }
        if e.file_type()?.is_dir() {
            collect(root, &p, out)?;
        } else {
            let rel = p
                .strip_prefix(root)
                .expect("inside")
                .to_string_lossy()
                .replace('\\', "/");
            out.push(rel);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_url_is_not_an_option() {
        let e = mirror("--upload-pack=false", true).unwrap_err();
        assert!(e.contains("isn't a git URL"), "{e}");
    }

    #[cfg(unix)]
    #[test]
    fn a_hash_does_not_follow_links() {
        let dir = std::env::temp_dir().join(format!("pikoc-hash-links-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let (links, files) = (dir.join("links"), dir.join("files"));
        std::fs::create_dir_all(&links).unwrap();
        std::fs::create_dir_all(&files).unwrap();
        // Links to the package itself (followed, they multiply without end) and to nothing.
        for (name, target) in [("a", "."), ("b", "."), ("gone", "no/such")] {
            std::os::unix::fs::symlink(target, links.join(name)).unwrap();
            // The same package, checked out without symbolic links.
            std::fs::write(files.join(name), target).unwrap();
        }
        assert_eq!(content_hash(&links).unwrap(), content_hash(&files).unwrap());
        let _ = std::fs::remove_dir_all(&dir);
    }
}
