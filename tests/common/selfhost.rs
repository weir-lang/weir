//! The programs of selfhost/ the suites run, compiled by selfhost/asm.weir, which `weir build` compiles
//! first and which then compiles itself: the Rust compiler with clang takes a quarter of an hour over
//! the largest of them, and this one a minute.
//!
//! They are kept in target/, by what they are made of, so that the suites one after another build each
//! once.

use std::fs::File;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::LazyLock;
use std::time::Duration;

use weir::native;

use crate::common::Scratch;

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

/// The compiler, and what it links: the runtime's objects, beside it, and the system's C library.
pub struct Asm {
    dir: PathBuf,
    libraries: Vec<PathBuf>,
}

pub static ASM: LazyLock<Asm> = LazyLock::new(Asm::new);

/// Adds the text of every `.weir` file under `dir`.
fn read(dir: &Path, h: &mut DefaultHasher) {
    let entries = std::fs::read_dir(dir).expect("a directory");
    let mut paths: Vec<PathBuf> = entries.map(|e| e.expect("an entry").path()).collect();
    paths.sort();
    for p in paths {
        if p.is_dir() {
            read(&p, h);
        } else if p.extension().is_some_and(|x| x == "weir") {
            p.hash(h);
            std::fs::read(&p).expect("read a module").hash(h);
        }
    }
}

/// The sample a suite judges of its programs: `(first, step)`, for `skip` and `step_by`. Every
/// twentieth, or every one where `WEIR_SELFHOST_STEP` is 1, as in `just background`; a landing's,
/// which `WEIR_NATIVE_SINCE` gives the commit it lands on, starts at another place each time.
#[allow(dead_code, reason = "not every suite samples")]
pub fn sample() -> (usize, usize) {
    let number = |s: &str| s.trim().parse::<usize>().ok();
    let step = std::env::var("WEIR_SELFHOST_STEP").ok();
    let step = step.map_or(20, |s| number(&s).expect("WEIR_SELFHOST_STEP is a number"));
    let step = step.max(1);
    let first = std::env::var("WEIR_NATIVE_SINCE").map_or(0, |since| {
        // The maintainers' checkout grafts an older history under the root, which a clone has not:
        // GitHub's gate and the landing drew other samples of one commit.
        let out = Command::new("git")
            .current_dir(root())
            .env("GIT_NO_REPLACE_OBJECTS", "1")
            .args(["rev-list", "--count", "--first-parent", &since])
            .output()
            .expect("run git");
        number(&String::from_utf8_lossy(&out.stdout)).expect("a count of landings")
    });
    (first % step, step)
}

/// Held while a build is made or looked for: a landing starts the suites side by side, each a
/// process that would write the file another one runs.
fn alone() -> File {
    let at = Path::new(env!("CARGO_TARGET_TMPDIR")).join("selfhost.lock");
    let f = File::create(at).expect("a file in target/");
    f.lock().expect("lock the builds");
    f
}

impl Asm {
    fn new() -> Asm {
        let mut h = DefaultHasher::new();
        let weir = env!("CARGO_BIN_EXE_weir");
        std::fs::read(weir).expect("read weir").hash(&mut h);
        read(&root().join("selfhost"), &mut h);
        read(&root().join("std"), &mut h);
        let _alone = alone();
        let kept = Path::new(env!("CARGO_TARGET_TMPDIR"));
        let name = format!("selfhost-{:016x}", h.finish());
        for e in std::fs::read_dir(kept).expect("target/tmp") {
            let e = e.expect("an entry");
            let other =
                e.file_name().to_string_lossy().starts_with("selfhost-") && *e.file_name() != *name;
            // A younger one may be in use by a suite that started before the sources changed.
            let made = e.metadata().and_then(|m| m.modified()).ok();
            let age = made.and_then(|at| at.elapsed().ok());
            if other && age.is_some_and(|a| Duration::from_secs(24 * 3600) < a) {
                std::fs::remove_dir_all(e.path()).expect("remove an older build");
            }
        }
        let dir = kept.join(name);
        std::fs::create_dir_all(&dir).expect("a directory in target/");
        let places = ["/usr/lib64", "/usr/lib/x86_64-linux-gnu", "/usr/lib"];
        let libraries = ["libc.so.6", "libm.so.6"].map(|l| {
            let found = places.iter().map(|p| Path::new(p).join(l));
            found.into_iter().find(|p| p.exists()).expect(l)
        });
        let asm = Asm {
            dir,
            libraries: libraries.to_vec(),
        };
        if asm.exe().exists() {
            return asm;
        }
        for (name, text) in [
            ("rt.c", native::RT_C),
            ("rt_dev.c", native::RT_DEV_C),
            ("rt_dev.h", native::RT_DEV_H),
        ] {
            std::fs::write(asm.dir.join(name), text).expect("write the runtime");
        }
        let objects = Command::new(native::clang())
            .current_dir(&asm.dir)
            .args(["-O1", "-w", "-pthread", "-c", "rt.c", "rt_dev.c"])
            .status();
        assert!(objects.expect("clang").success(), "the runtime");
        let (first, made) = (asm.new_file("asm.first"), asm.new_file("asm"));
        let built = Command::new(weir)
            .current_dir(root())
            .args(["build", "selfhost/asm.weir", "-o"])
            .arg(&first)
            .output()
            .expect("run weir");
        assert!(built.status.success(), "selfhost/asm.weir: {built:?}");
        let main = Path::new("selfhost/asm.weir");
        let built = asm.build(&first, &["-O"], main, &made);
        assert!(built.status.success(), "asm.weir by itself: {built:?}");
        std::fs::rename(made, asm.exe()).expect("keep the compiler");
        std::fs::remove_file(first).expect("remove the first build");
        asm
    }

    /// Where this process makes `name`, before it is renamed.
    fn new_file(&self, name: &str) -> PathBuf {
        self.dir.join(format!("{name}.{}", std::process::id()))
    }

    pub fn exe(&self) -> PathBuf {
        self.dir.join("asm")
    }

    /// Compiles and links the program at `path` into `to`, by `exe`, under `flags`.
    pub fn build(&self, exe: &Path, flags: &[&str], path: &Path, to: &Path) -> Output {
        Command::new(exe)
            .current_dir(root())
            .args(flags)
            .arg(path)
            .args(["rt.o", "rt_dev.o"].map(|o| self.dir.join(o)))
            .args(&self.libraries)
            .arg("-o")
            .arg(to)
            .output()
            .expect("run asm")
    }

    /// `selfhost/<name>.weir`, compiled with its optimiser.
    #[allow(dead_code, reason = "tests/selfhost_x86.rs builds programs of its own")]
    pub fn program(&self, name: &str) -> PathBuf {
        let _alone = alone();
        let exe = self.dir.join(name);
        if !exe.exists() {
            let made = self.new_file(name);
            let main = format!("selfhost/{name}.weir");
            let built = self.build(&self.exe(), &["-O"], Path::new(&main), &made);
            assert!(built.status.success(), "{main}: {built:?}");
            std::fs::rename(&made, &exe).expect("keep the program");
        }
        exe
    }
}

/// The self-hosted `weir`.
#[allow(dead_code, reason = "of the suites that run a script of theirs")]
pub fn ours() -> String {
    let weir = ASM.program("weir");
    weir.to_str().expect("a UTF-8 path").to_string()
}

/// Runs `script` with `args`, its output the test's; it lists what differs on `DRIFT` lines.
#[allow(dead_code, reason = "of the suites that run a script of theirs")]
pub fn judged(script: &str, args: &mut dyn Iterator<Item = String>) {
    let dir = Scratch::new("selfhost-tool");
    let mut cmd = Command::new("python3");
    cmd.current_dir(root())
        .env("TMPDIR", dir.path())
        .arg(script)
        .args(args);
    let status = cmd.status().expect("run python3");
    assert!(status.success(), "{script}: {status}");
}
