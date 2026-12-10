//! The mutants the schema cannot hold (a function returning `impl Trait`, a `const fn`, one inside
//! another mutated function): each applied alone to a copy of the tree and built. Several build
//! at once, each worker in a tree and target directory of its own under `TMPDIR`, as many as
//! `-j` and the disk allow; each then runs its selected tests as an arm does.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::compile::{self, Profile};
use crate::out::Outcome;
use crate::run;
use crate::suite::Env;

/// The profile a standalone mutant is built in: five caught ones at c4792a4df cost 284 CPU-s
/// each judged in `Debug` (incremental rebuilds, tests 5.2 times slower) and 1,067 in `Gate`.
pub const PROFILE: Profile = Profile::Debug;

/// How many workers build standalone mutants: one per mutant up to `jobs`, as many as the free
/// space under `scratch` holds (`Profile::footprint` each), and at least one.
pub fn slots(scratch: &Path, jobs: usize, wanted: usize) -> Result<usize, String> {
    if wanted == 0 {
        return Ok(0);
    }
    let room = free_bytes(scratch)? / PROFILE.footprint();
    Ok(jobs
        .min(wanted)
        .min(usize::try_from(room).unwrap_or(usize::MAX))
        .max(1))
}

fn free_bytes(dir: &Path) -> Result<u64, String> {
    use std::os::unix::ffi::OsStrExt;
    let path = std::ffi::CString::new(dir.as_os_str().as_bytes()).map_err(|e| e.to_string())?;
    // SAFETY: `path` is NUL-terminated; a zeroed `statvfs` is a valid out-parameter.
    let mut s: libc::statvfs = unsafe { std::mem::zeroed() };
    if unsafe { libc::statvfs(path.as_ptr(), &mut s) } != 0 {
        return Err(format!(
            "statvfs {}: {}",
            dir.display(),
            std::io::Error::last_os_error()
        ));
    }
    Ok(s.f_bavail * s.f_frsize)
}

/// A worker's copy of the tree and its target directory.
pub struct Slot {
    tree: PathBuf,
    target_dir: PathBuf,
}

impl Slot {
    /// Slot `i` under `scratch`, a fresh copy of `root`.
    pub fn new(root: &Path, scratch: &Path, i: usize) -> Result<Slot, String> {
        let dir = scratch.join(format!("standalone-{i}"));
        let tree = dir.join("tree");
        crate::sync_tree(root, &tree, &Default::default())?;
        Ok(Slot {
            tree,
            target_dir: dir.join("target"),
        })
    }

    /// Builds `targets` with `replacement` over bytes `at` of the file `path` (whose text is
    /// `text`), then puts the file back; the outcome and its CPU seconds.
    pub fn build(
        &self,
        (path, text): (&str, &str),
        at: (usize, usize),
        replacement: &str,
        targets: &[&'static str],
        log: &Path,
    ) -> Result<(compile::Outcome, f64), String> {
        let file = self.tree.join(path);
        let mutated = format!("{}{replacement}{}", &text[..at.0], &text[at.1..]);
        std::fs::write(&file, mutated).map_err(|e| format!("{}: {e}", file.display()))?;
        let built = compile::build(&self.tree, &self.target_dir, PROFILE, targets, log);
        std::fs::write(&file, text).map_err(|e| format!("{}: {e}", file.display()))?;
        built
    }

    /// `like`, run in this tree: its test binaries read the tree they were built from
    /// (`CARGO_MANIFEST_DIR`).
    pub fn env(&self, like: &Env) -> Env {
        Env {
            vars: like.vars.clone(),
            cwd: self.tree.clone(),
            cache: like.cache.clone(),
            cap: like.cap.clone(),
        }
    }
}

/// Worker `i`'s share of the mutants `list`, taken through `next` until none is left; its slot
/// is made on its first mutant.
pub fn run(
    work: &crate::Work,
    root: &Path,
    scratch: &Path,
    i: usize,
    list: &[usize],
    next: &AtomicUsize,
) -> Result<(), String> {
    let mut slot: Option<(Slot, Env)> = None;
    let targets: Vec<&'static str> = work.ctx.suite.targets.iter().map(|t| t.name).collect();
    loop {
        let n = next.fetch_add(1, Ordering::Relaxed);
        let Some(&m) = list.get(n) else {
            return Ok(());
        };
        work.judge(m, "standalone", || {
            let (slot, env) = match &mut slot {
                Some(s) => s,
                s => {
                    let made = Slot::new(root, scratch, i)?;
                    let env = made.env(work.ctx.env);
                    s.insert((made, env))
                }
            };
            let plan = work.plan;
            let file = &plan.files[plan.file_of[m]];
            let log = scratch.join(format!("standalone-{}.log", work.tag(m)));
            let (built, build_cpu) = slot.build(
                (&file.path, &file.text),
                plan.at[m],
                &work.mutants[m].replacement,
                &targets,
                &log,
            )?;
            match built {
                compile::Outcome::Errors(errors) => {
                    let why = errors.first().map_or(String::new(), |e| e.message.clone());
                    Ok((Outcome::Unviable { why }, 0, build_cpu))
                }
                compile::Outcome::Built(b) => {
                    let ctx = run::Ctx {
                        env,
                        profile: PROFILE,
                        logs: work.ctx.logs.clone(),
                        ..*work.ctx
                    };
                    let t = run::test(
                        &ctx,
                        &b.exes,
                        None,
                        &[&work.mutants[m].site_key(), work.mutants[m].fn_key()],
                        &(work.select)(m),
                        &work.tag(m),
                    )?;
                    Ok((t.outcome, t.tests, build_cpu + t.cpu))
                }
            }
        })?;
    }
}
