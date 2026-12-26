//! What the command line does that no file of command lines can hold (tests/cases.rs has the rest): a
//! search a signal stops between two paths, `--confine` where nothing confines, `weir explore` over
//! links the test makes, and a library call that renders a note in another file.
//! `cost` (`tests/cli/cost.rs`): checking array literals costs instructions linear in their length,
//! and the front end's passes (parse, diagnostics, kernel export, printing) linear in the items.
//! `kept_check` (`tests/cli/kept_check.rs`): what a check leaves on disk for the next command.
//! `host_map` (`tests/cli/host_map.rs`): `Dir::map`'s refusals under a cgroup limit.
//! `skill` (`tests/cli/skill.rs`): the skill's pages are short, and the std items they name exist.

mod common;

use std::ffi::OsStr;
use std::path::Path;
use std::process::Command;

use common::{OutputWithin, Scratch};
use weir::Analysis;

const ROOT: &str = env!("CARGO_MANIFEST_DIR");

/// `weir <args>` run in `cwd`: (exit code, stdout, stderr).
fn weir_in<S: AsRef<OsStr>>(cwd: &Path, args: &[S]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(cwd)
        .args(args)
        .output_within(common::RUN_LIMIT)
        .expect("run weir");
    (
        out.status.code().expect("exit code"),
        String::from_utf8(out.stdout).expect("utf-8 stdout"),
        String::from_utf8(out.stderr).expect("utf-8 stderr"),
    )
}

/// 2^48 paths, a loop before each coin paying for a checkpoint: no exploration ends them.
const ENDLESS: &str = "fn spin(n: usize) -> Unit { for _ in 0usize..n { } }
fn main() -> Int {
    let n = 0;
    for _ in 0usize..48usize {
        spin(200usize);
        if coin() { n +%= 1 } else { n +%= 2 }
    };
    n
}
";

/// The numbers of `line` after `before` and up to `after`, each: `explore: 5 paths in 1 s`
/// read with `("explore: ", " paths")`, `(" in ", " s")`.
fn number_in(line: &str, before: &str, after: &str) -> usize {
    let rest = &line[line
        .find(before)
        .unwrap_or_else(|| panic!("{before:?} in {line:?}"))
        + before.len()..];
    let end = rest
        .find(after)
        .unwrap_or_else(|| panic!("{after:?} in {rest:?}"));
    rest[..end]
        .parse()
        .unwrap_or_else(|_| panic!("a number in {line:?}"))
}

/// A held count and its MiB, `<n> … held (<m> MiB)` or `<n> held, <m> MiB`, agree: none hold no
/// bytes, and any hold some (`div_ceil`).
fn held_agrees(held: usize, mib: usize, line: &str) {
    assert_eq!(held == 0, mib == 0, "{line}");
}

/// `weir explore` stopped by SIGTERM or SIGINT (decision 6770) stops between two paths and
/// prints what it reached: the paths run, `interrupted by` the signal, how deep it got (with
/// `--stop-on-failure`, the level every shallower path of which ran) and the checkpoints held,
/// then exits 128 plus the signal. Before it, `--progress 1` prints a line on standard error
/// once a second has passed, not sooner: the signal is sent once the first is read. SIGTERM
/// stops a search on one thread between two paths, SIGINT one on two workers while it waits
/// for a result; a watchdog kills a run the signal does not stop.
#[cfg(unix)]
#[test]
fn explore_stopped_by_a_signal_reports_what_it_reached() {
    use std::io::{BufRead, BufReader, Read};
    use std::process::Stdio;
    unsafe extern "C" {
        // POSIX `kill(2)`, from the C library std links.
        fn kill(pid: i32, sig: i32) -> i32;
    }
    let dir = Scratch::new("cli");
    std::fs::write(dir.join("endless.weir"), ENDLESS).expect("write program");
    let runs: [(i32, &str, &[&str]); 2] = [
        (15, "SIGTERM", &["--jobs", "1"]),
        (2, "SIGINT", &["--jobs", "2", "--stop-on-failure"]),
    ];
    for (signal, name, flags) in runs {
        let mut child = Command::new(env!("CARGO_BIN_EXE_weir"))
            .current_dir(dir.path())
            .args(["explore", "--progress", "1", "--max-paths", "100000000"])
            .args(flags)
            .arg("endless.weir")
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("run weir");
        let pid = child.id() as i32;
        let (done, watched) = std::sync::mpsc::channel::<()>();
        let watchdog = std::thread::spawn(move || {
            if watched.recv_timeout(common::RUN_LIMIT).is_err() {
                // SAFETY: `kill` reads only its two integers.
                unsafe { kill(pid, 9) };
            }
        });
        let mut err = BufReader::new(child.stderr.take().expect("stderr"));
        let mut line = String::new();
        err.read_line(&mut line).expect("read stderr");
        assert!(line.starts_with("explore: "), "{name}: {line:?}");
        // A second has passed: the report is due once `--progress` seconds have.
        assert!(number_in(&line, " in ", " s,") >= 1, "{line}");
        let held = number_in(&line, "inconclusive, ", " checkpoints held");
        held_agrees(held, number_in(&line, "held (", " MiB)"), &line);
        // SAFETY: as above.
        assert_eq!(unsafe { kill(pid, signal) }, 0, "{name}");
        let mut out = String::new();
        (child.stdout.take().expect("stdout"))
            .read_to_string(&mut out)
            .expect("read stdout");
        let status = child.wait().expect("wait for weir");
        let _ = done.send(());
        watchdog.join().expect("the watchdog");
        assert_eq!(
            status.code(),
            Some(128 + signal),
            "{name}: {status:?}\n{out}"
        );
        // The head, the depth, the checkpoints, then the tally of the paths run, every one of
        // which ended in a value.
        let lines: Vec<&str> = out.lines().collect();
        assert!(lines.len() > 4, "{name}:\n{out}");
        let paths = number_in(lines[0], "paths: ", " (");
        assert!(paths > 0, "{out}");
        let head = format!("paths: {paths} (interrupted by {name}), inconclusive: 0");
        assert_eq!(lines[0], head, "{out}");
        let partial = format!("partial: {paths} of {paths} paths end in an outcome");
        assert_eq!(lines[3], partial, "{out}");
        assert!(
            lines[4..].iter().all(|l| l.starts_with("  value ")),
            "{out}"
        );
        let deep = number_in(lines[1], "depth: at most ", " deviations on a path");
        assert!(deep > 0, "{out}");
        match flags.contains(&"--stop-on-failure") {
            true => {
                // Fewest deviations first: the level it got to is the deepest any path reached.
                let tail = format!(", every path with fewer than {deep} run");
                assert!(lines[1].ends_with(&tail), "{out}");
            }
            false => assert!(lines[1].ends_with(" deviations on a path"), "{out}"),
        }
        let held = number_in(lines[2], "checkpoints: ", " held,");
        held_agrees(held, number_in(lines[2], "held, ", " MiB"), lines[2]);
        assert!(lines[2].ends_with(" MiB"), "{out}");
        assert!(held > 0, "a search this long holds checkpoints:\n{out}");
    }
}

#[path = "cli/cost.rs"]
mod cost;

#[path = "cli/kept_check.rs"]
mod kept_check;

#[path = "cli/host_map.rs"]
mod host_map;

#[path = "cli/skill.rs"]
mod skill;

/// Off Linux on x86_64 and aarch64 the runtime installs no confinement, so `weir build --confine`
/// is refused before anything compiles rather than linking a binary that runs unconfined.
#[cfg(not(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
)))]
#[test]
fn build_confine_is_refused_where_nothing_confines() {
    let (code, _, err) = run(
        "confine.w",
        "fn main() -> Int { 0 }\n",
        &["build", "--confine"],
    );
    assert_ne!(code, 0, "{err}");
    assert!(err.contains(weir::native::confine::UNSUPPORTED), "{err}");
}

/// The playground's hover (`query::hover`) of a std effect named only in a `use` line: the
/// demand-driven elaboration the playground checks with left the effect out, so the lookup
/// misses on it as left out, and the hover answers from the whole-std analysis of the same text,
/// as an analysis loaded with the whole of std does.
#[test]
fn hover_of_a_left_out_std_item_is_the_whole_std_loads() {
    let src = "use std::rand::{Random};\nfn main() {}\n";
    let demand = Analysis::new_surface("main.weir", src, &weir::surface::NoFiles);
    let opts = weir::surface::LoadOptions {
        std: weir::surface::StdLoad::Whole,
        ..Default::default()
    };
    let whole = Analysis::load("main.weir", src, &weir::surface::NoFiles, opts);
    let file = weir::syntax::FileId::ENTRY;
    let at = u32::try_from(src.find("Random").expect("named")).expect("small");
    let left = weir::query::decl_at(&demand, file, at).expect_err("left out on demand");
    assert_eq!(left.name(), "Random__std__rand");
    let shown = weir::query::hover(&whole, &weir::surface::NoFiles, file, at);
    assert_eq!(
        shown.as_deref(),
        Some("effect std::rand::Random {\n    tail op next() -> Int;\n}")
    );
    assert_eq!(
        weir::query::hover(&demand, &weir::surface::NoFiles, file, at),
        shown
    );
}

/// The same host files under `weir explore`'s overlay (`tests/cli/overlay_links.w`), which
/// follows links as `beneath` does: a chain of 40 links resolves, one of 41 is `ELOOP`; a
/// 100 000-byte file loaded from the snapshot counts its bytes against the run's memory once
/// (one byte read, no memory limit).
#[cfg(unix)]
#[test]
fn explore_follows_host_links_and_loads_host_files_through_the_overlay() {
    use std::os::unix::fs::symlink;
    let dir = Scratch::new("cli-overlay-links");
    std::fs::write(dir.join("f"), "f").expect("write f");
    std::fs::write(dir.join("big"), vec![0u8; 100_000]).expect("write big");
    for i in 0..40 {
        let to = if i < 39 {
            format!("c{}", i + 1)
        } else {
            "f".into()
        };
        symlink(to, dir.join(format!("c{i}"))).expect("link");
    }
    symlink("c0", dir.join("x")).expect("link x");
    std::fs::copy(
        Path::new(ROOT).join("tests/cli/overlay_links.w"),
        dir.join("overlay_links.w"),
    )
    .expect("copy");
    let (code, out, err) = weir_in(dir.path(), &["explore", "overlay_links.w"]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "paths: 1 (all), inconclusive: 0\noutcome: every path ends in an outcome\n  value 41: 1 paths\n"
        ),
        "{err}"
    );
}

/// A note in a file other than the diagnostic's, here a std module, shows that file's line: the
/// renderer reads every file the program loaded. No reject case puts a note in std, so the note
/// is added to a real diagnostic.
#[test]
fn check_human_format_shows_a_note_in_another_file() {
    use weir::diagnostics::{Layout, Location, Note, Scope};
    let src = "use std::buf::{Buf};\nfn main() { let b: Buf<Int> = 1; }\n";
    let opts = weir::cli::Command::Check { explain: None }.load_options(false);
    let an = Analysis::load("main.weir", src, &weir::surface::NoFiles, opts);
    let sm = an.sources();
    let buf = (sm.files())
        .find(|&f| sm.name(f).ends_with("/buf.weir"))
        .expect("std::buf is loaded");
    let text = sm.text(buf).expect("std::buf's text");
    let (k, line) = (text.lines().enumerate())
        .find(|(_, l)| l.starts_with("pub struct Buf<"))
        .expect("`Buf`'s declaration");
    let at = |col: u32, end_col: u32| Location {
        file_id: buf,
        file: sm.name(buf).to_string(),
        line: k as u32 + 1,
        col,
        end_line: k as u32 + 1,
        end_col,
    };
    let mut ds = weir::diagnostics::collect(&an, Scope::Check);
    ds.retain(weir::diagnostics::Diagnostic::is_error);
    ds.truncate(1);
    ds[0].notes.push(Note {
        location: at(12, 15),
        message: "`Buf` is declared here".into(),
    });
    let shown = weir::diagnostics::render(&ds, Layout::Human, sm);
    let note = format!(
        "note: `Buf` is declared here\n  --> {}:{}:12\n   |\n{:>2} | {line}\n   |            ^^^\n\n",
        sm.name(buf),
        k + 1,
        k + 1
    );
    assert!(shown.ends_with(&note), "{shown}");
}
