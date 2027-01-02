use std::{
    fs::{File, OpenOptions},
    io,
    path::Path,
};

/// Process- and thread-safe exclusive OS file lock (`flock` on Unix, `LockFileEx` on Windows).
///
/// The kernel automatically releases this lock if the owning process exits or is killed
/// (`SIGKILL` / `TerminateProcess`), eliminating stale `.lock` stalls. The lock file is
/// intentionally kept on disk on drop to avoid the POSIX unlink-inode race and Windows
/// delete-pending sharing errors.
pub(crate) struct FileLock(File);

impl FileLock {
    pub(crate) fn acquire(path: &Path) -> io::Result<Self> {
        let file = OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .truncate(false)
            .open(path)?;
        loop {
            match file.lock() {
                Ok(()) => return Ok(Self(file)),
                Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
                Err(err) => return Err(err),
            }
        }
    }
}

impl Drop for FileLock {
    fn drop(&mut self) {
        let _ = self.0.unlock();
    }
}

#[cfg(test)]
mod tests {
    use std::sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    };

    use super::FileLock;

    #[test]
    fn exclusive_lock_serializes_concurrent_threads_and_reacquires() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let lock_path = tmp.path().join("build.lock");

        let active = Arc::new(AtomicUsize::new(0));
        let max_active = Arc::new(AtomicUsize::new(0));
        let completed = Arc::new(AtomicUsize::new(0));

        let mut handles = Vec::new();
        for _ in 0..8 {
            let p = lock_path.clone();
            let active = Arc::clone(&active);
            let max_active = Arc::clone(&max_active);
            let completed = Arc::clone(&completed);
            handles.push(std::thread::spawn(move || {
                for _ in 0..4 {
                    let _guard = FileLock::acquire(&p).expect("acquire lock");
                    let cur = active.fetch_add(1, Ordering::SeqCst) + 1;
                    max_active.fetch_max(cur, Ordering::SeqCst);
                    std::thread::sleep(std::time::Duration::from_millis(2));
                    active.fetch_sub(1, Ordering::SeqCst);
                    completed.fetch_add(1, Ordering::SeqCst);
                }
            }));
        }
        for h in handles {
            h.join().expect("thread join");
        }
        assert_eq!(max_active.load(Ordering::SeqCst), 1);
        assert_eq!(completed.load(Ordering::SeqCst), 32);

        // Sequential re-acquisition succeeds cleanly with the persistent lock file on disk.
        let _again = FileLock::acquire(&lock_path).expect("re-acquire lock");
    }
}
