//! A native binary's standard streams when they fail (decision 14690): a `print` that meets a
//! pipe nobody reads ends the process by SIGPIPE, plain and with `--report`, on each real
//! backend; `std::io::StdoutWrite` answers the stream's error through the root's `try_write`; a
//! failure nothing answered fails a run that would end 0 as a halt naming it, while any other
//! status stands; a closed stderr neither recurses nor masks the program's status; and
//! `examples/wc.weir` and `wgrep` stop with coreutils' and ripgrep's statuses. And when stdout is
//! a terminal: the root's `Terminal` says so, and `wgrep` prints for a reader as ripgrep does.

use std::ffi::{CStr, c_char, c_int};
use std::fs::File;
use std::io::Read;
use std::os::fd::{AsRawFd, FromRawFd};
use std::os::unix::process::ExitStatusExt;
use std::path::Path;
use std::process::{Child, Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

use super::common::{OutputWithin, RUN_LIMIT, Scratch, TOOL_LIMIT};
use super::{
    Bin, BuildOpts, Device, O0, O2, O2_TSAN, REAL_BACKENDS, RtFlags, file_analysis, refused,
    tsan_skipped,
};

/// The surface program `src` built with `opts`.
fn surface(src: &str, opts: BuildOpts) -> Bin {
    Bin::of(&file_analysis(Path::new("main.weir"), src), opts)
}

const SIGPIPE: i32 = 13;

/// Prints numbered lines forever.
const PRINT_LOOP: &str = "use std::string::{println};

fn main() with Stdout {
    let i = 0;
    loop {
        println(f\"line {i}\");
        i +%= 1
    }
}
";

/// The status `main` ends with: 10, 11 or 12 for the errors a stream fails with, 0 for none.
const CODE: &str = "use std::error::{ErrorKind};
use std::io::{StdoutWrite, Write, write_all};
use std::string::{println};

fn code(r: Result<Unit, ErrorKind>) -> ExitCode {
    match r {
        Ok(()) => ExitCode { code: 0 },
        Err(BrokenPipe) => ExitCode { code: 10 },
        Err(StorageFull) => ExitCode { code: 11 },
        Err(BadDescriptor) => ExitCode { code: 12 },
        Err(_) => ExitCode { code: 13 },
    }
}

fn fill() -> Result<Unit, ErrorKind> with Write {
    loop { write_all(b\"0123456789012345678901234567890123456789\\n\")? }
}
";

/// Waits for `child` until `limit`, killing it and failing past it.
fn ended(child: &mut Child, limit: Duration, what: &str) -> ExitStatus {
    let start = Instant::now();
    loop {
        if let Some(status) = child.try_wait().expect("wait") {
            return status;
        }
        if start.elapsed() >= limit {
            let _ = child.kill();
            let _ = child.wait();
            panic!("{what}: the process did not end within {limit:?}");
        }
        std::thread::sleep(Duration::from_millis(5));
    }
}

/// Runs `cmd` with its stdout a pipe whose reader goes once it has read a line: the status, and
/// what the process wrote to stderr.
fn into_closed_pipe(cmd: &mut Command, what: &str) -> (ExitStatus, String) {
    let mut child = (cmd.stdin(Stdio::null()))
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn");
    let mut out = child.stdout.take().expect("piped stdout");
    let mut byte = [0u8; 1];
    while out.read(&mut byte).expect("read stdout") == 1 && byte[0] != b'\n' {}
    drop(out);
    let status = ended(&mut child, RUN_LIMIT, what);
    let mut err = String::new();
    (child.stderr.take().expect("piped stderr"))
        .read_to_string(&mut err)
        .expect("read stderr");
    (status, err)
}

/// Runs `cmd` with its stdout `/dev/full`: the status, and what it wrote to stderr.
fn into_full_disk(cmd: &mut Command) -> (Option<i32>, String) {
    let full = File::options()
        .write(true)
        .open("/dev/full")
        .expect("open /dev/full");
    let mut child = (cmd.stdin(Stdio::null()).stdout(full).stderr(Stdio::piped()))
        .spawn()
        .expect("spawn");
    let mut pipe = child.stderr.take().expect("piped stderr");
    let reader = std::thread::spawn(move || {
        let mut err = String::new();
        let _ = pipe.read_to_string(&mut err);
        err
    });
    let status = ended(&mut child, RUN_LIMIT, "a run into /dev/full");
    (status.code(), reader.join().expect("stderr reader"))
}

/// Runs `bin args` on `device` from `dir` through a shell, its stdout a pipe whose reader is gone
/// before it starts, with SIGPIPE ignored when `ignored` (`trap '' PIPE`, which `exec` keeps):
/// the status, and what it wrote to stderr.
fn into_gone_pipe(
    bin: &Path,
    args: &[&str],
    dir: &Path,
    device: Device,
    ignored: bool,
) -> (ExitStatus, String) {
    let (reader, writer) = std::io::pipe().expect("pipe");
    drop(reader);
    let script = if ignored {
        "trap '' PIPE; exec \"$@\""
    } else {
        "exec \"$@\""
    };
    let mut child = (Command::new("sh"))
        .args(["-c", script, "sh"])
        .arg(bin)
        .args(args)
        .current_dir(dir)
        .env("WEIR_DEVICE", device.name())
        .stdin(Stdio::null())
        .stdout(writer)
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn");
    let status = ended(&mut child, RUN_LIMIT, "a run into a gone pipe");
    let mut err = String::new();
    (child.stderr.take().expect("piped stderr"))
        .read_to_string(&mut err)
        .expect("read stderr");
    (status, err)
}

/// A binary started with SIGPIPE ignored (decision 14697) meets a pipe nobody reads as any other
/// failure, on each real backend: a print nothing answered fails a run that would end 0 as a halt
/// naming it, status 9 and no signal, and `StdoutWrite` answers `BrokenPipe`; inherited at its
/// default, the same print ends the process by SIGPIPE.
#[test]
fn sigpipe_ignored_at_start_keeps_a_gone_pipe_as_a_failure_real_backends() {
    let hello = surface(
        "use std::string::{println};\n\nfn main() with Stdout { println(&\"hello\") }\n",
        O0,
    );
    let answer = surface(
        &format!(
            "{CODE}\nfn main() -> ExitCode with Stdout {{ code(with StdoutWrite {{ fill() }}) }}\n"
        ),
        O0,
    );
    let dir = Scratch::new("native-sigpipe-ignored");
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        let (status, err) = into_gone_pipe(&hello.path, &[], dir.path(), device, true);
        assert_eq!(
            (status.code(), status.signal(), err.as_str()),
            (Some(9), None, "halt \"standard output: Broken pipe\"\n"),
            "{device:?}"
        );
        let (status, err) = into_gone_pipe(&hello.path, &[], dir.path(), device, false);
        assert_eq!(
            (status.signal(), err.as_str()),
            (Some(SIGPIPE), ""),
            "{device:?}"
        );
        let (status, err) = into_gone_pipe(&answer.path, &[], dir.path(), device, true);
        assert_eq!((status.code(), err.as_str()), (Some(10), ""), "{device:?}");
    }
}

/// The binary on `device`, plain or with `--report`.
fn on(bin: &Bin, device: Device, report: bool) -> Command {
    let mut c = Command::new(&bin.path);
    c.env("WEIR_DEVICE", device.name());
    if report {
        c.rt(&["--report"]);
    }
    c
}

/// The spin decision 14690 removes: an endless `println` into a pipe whose reader has gone ends
/// promptly by SIGPIPE, plain and with `--report`, on io_uring and epoll, at -O0 and -O2, writing
/// nothing to stderr. Before it, every write failed `EPIPE` unseen and the loop ran until killed.
#[test]
fn stdout_closed_pipe_ends_a_print_loop_by_sigpipe_real_backends() {
    for opts in [O0, O2] {
        let bin = surface(PRINT_LOOP, opts);
        for device in REAL_BACKENDS {
            if refused(device) {
                continue;
            }
            for report in [false, true] {
                let what = format!("{:?} {device:?} report {report}", opts.opt);
                let (status, err) = into_closed_pipe(&mut on(&bin, device, report), &what);
                assert_eq!(
                    (status.signal(), err.as_str()),
                    (Some(SIGPIPE), ""),
                    "{what}"
                );
            }
        }
    }
}

/// `StdoutWrite` answers the error the stream failed with: `BrokenPipe` once the pipe's reader
/// has gone, `StorageFull` into `/dev/full`, `BadDescriptor` with fd 1 closed; the program
/// answered it, so its own status stands and nothing more is printed.
#[test]
fn stdout_write_answers_the_streams_error_real_backends() {
    let src = format!(
        "{CODE}\nfn main() -> ExitCode with Stdout {{ code(with StdoutWrite {{ fill() }}) }}\n"
    );
    let bin = surface(&src, O0);
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        let (status, err) = into_closed_pipe(&mut on(&bin, device, false), "closed pipe");
        assert_eq!((status.code(), err.as_str()), (Some(10), ""), "{device:?}");
        let full = into_full_disk(&mut on(&bin, device, false));
        assert_eq!(full, (Some(11), String::new()), "{device:?}");
        let closed = (Command::new("sh"))
            .args(["-c", "exec \"$0\" >&-"])
            .arg(&bin.path)
            .env("WEIR_DEVICE", device.name())
            .output_within(RUN_LIMIT)
            .expect("run");
        assert_eq!(closed.status.code(), Some(12), "{device:?}");
    }
}

/// A failure the root's buffer meets only when it is pushed: a `println` that fits the buffer
/// fails at `StdoutWrite`'s `flush`, which answers it, so the run ends with the program's status
/// and no halt.
#[test]
fn stdout_write_flush_answers_a_buffered_print() {
    let src = format!(
        "{CODE}\nfn main() -> ExitCode with Stdout {{\n    println(&\"buffered\");\n    code(with StdoutWrite {{ Write.flush() }})\n}}\n"
    );
    let bin = surface(&src, O0);
    assert_eq!(
        into_full_disk(&mut on(&bin, Device::Sim, false)),
        (Some(11), String::new())
    );
}

/// A failure no `try_write` answered fails a run that would end 0, as a halt naming it, plain and
/// with `--report`; a run ending with another status keeps it: an `ExitCode` of 3, the root
/// `Process.abort` and a root panic, each with its own line.
#[test]
fn stdout_unanswered_failure_fails_only_a_run_ending_0() {
    let print = "use std::string::{println};\n";
    let cases: [(&str, i32, &str); 4] = [
        (
            "fn main() with Stdout { println(&\"hello\") }",
            9,
            "halt \"standard output: No space left on device\"\n",
        ),
        (
            "fn main() -> ExitCode with Stdout { println(&\"hello\"); ExitCode { code: 3 } }",
            3,
            "",
        ),
        (
            "fn main() with Stdout, Process { println(&\"hello\"); Process.abort() }",
            9,
            "halt \"abort\"\n",
        ),
        (
            "fn main() with Stdout, Panic {\n    println(&\"hello\");\n    Panic.panic(\"boom\")\n}",
            9,
            "halt \"boom\" at 4:5\n",
        ),
    ];
    for (main, status, line) in cases {
        let bin = surface(&format!("{print}{main}\n"), O0);
        let got = into_full_disk(&mut on(&bin, Device::Sim, false));
        assert_eq!(got, (Some(status), line.to_string()), "{main}");
    }
    let bin = surface(&format!("{print}{}\n", cases[0].0), O0);
    let got = into_full_disk(&mut on(&bin, Device::Sim, true));
    assert_eq!(got.0, Some(9), "--report: {}", got.1);
}

/// Stderr: an endless `eprintln` into a pipe whose reader has gone ends by SIGPIPE; a warning
/// written to a closed stderr, or to `/dev/full`, fails a run that would end 0, while an
/// `ExitCode` of 3 stands; a panic's halt line written to a pipe whose reader has gone ends the
/// run with the halt's status, no signal and no second attempt.
#[test]
fn stderr_failures_end_without_masking_the_status() {
    let eloop = "use std::string::{eprintln};\n\nfn main() with Stderr {\n    let i = 0;\n    loop {\n        eprintln(f\"line {i}\");\n        i +%= 1\n    }\n}\n";
    let bin = surface(eloop, O0);
    let mut child = (on(&bin, Device::Sim, false).stdin(Stdio::null()))
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn");
    let mut err = child.stderr.take().expect("piped stderr");
    let mut byte = [0u8; 1];
    while err.read(&mut byte).expect("read stderr") == 1 && byte[0] != b'\n' {}
    drop(err);
    assert_eq!(
        ended(&mut child, RUN_LIMIT, "eprintln loop").signal(),
        Some(SIGPIPE)
    );

    let shell = |bin: &Bin, redirect: &str| {
        (Command::new("sh"))
            .args(["-c", &format!("exec \"$0\" {redirect}")])
            .arg(&bin.path)
            .env("WEIR_DEVICE", "sim")
            .output_within(RUN_LIMIT)
            .expect("run")
            .status
            .code()
    };
    let warn = surface(
        "use std::string::{eprintln};\n\nfn main() with Stderr { eprintln(&\"warning\") }\n",
        O0,
    );
    assert_eq!(shell(&warn, "2>&-"), Some(9));
    assert_eq!(shell(&warn, "2>/dev/full"), Some(9));
    let three = surface(
        "use std::string::{eprintln};\n\nfn main() -> ExitCode with Stderr { eprintln(&\"warning\"); ExitCode { code: 3 } }\n",
        O0,
    );
    assert_eq!(shell(&three, "2>&-"), Some(3));

    let panic = surface("fn main() with Panic { Panic.panic(\"boom\") }\n", O0);
    // The reader is gone before the process starts.
    let (reader, writer) = std::io::pipe().expect("pipe");
    drop(reader);
    let mut child = (on(&panic, Device::Sim, false).stdin(Stdio::null()))
        .stdout(Stdio::null())
        .stderr(writer)
        .spawn()
        .expect("spawn");
    let status = ended(&mut child, RUN_LIMIT, "a panic into a closed stderr");
    assert_eq!((status.code(), status.signal()), (Some(9), None));
}

/// Two threads print into a pipe whose reader has gone, one of them holding the runtime's lock or
/// stdout's while the other dies, and a third waits on standard input outside the runtime: the
/// process ends by SIGPIPE on each real backend, and under ThreadSanitizer with no report.
const TWO_WRITERS: &str = r#"
effect Go { tail op go() -> Int; }
handler Two[th: Threads, o: Stdout, i: Stdin]() for Go shared cross {
    tail go() {
        par[th] k in 0..3 {
            if k == 2 {
                let b: Array[8] u8 = array_repeat(0u8, 8);
                let r = i.read(array_view_mut(&mut b));
                ()
            } else {
                loop { o.write("0123456789012345678901234567890123456789012345678901234567890123\n"); () }
            }
        };
        0
    }
}
fn main[th: Threads, o: Stdout, i: Stdin]() -> Int {
    with g = Two[th, o, i]() { g.go() }
}
"#;

#[test]
fn stdout_closed_pipe_ends_two_writer_threads_real_backends() {
    for (opts, devices) in [(O2, &REAL_BACKENDS[..]), (O2_TSAN, &[Device::Sim][..])] {
        if opts.sanitizer.is_some() && tsan_skipped() {
            continue;
        }
        let bin = Bin::build(TWO_WRITERS, opts);
        for &device in devices {
            if refused(device) {
                continue;
            }
            let what = format!("{:?} {device:?}", opts.sanitizer);
            let mut cmd = on(&bin, device, false);
            cmd.env("TSAN_OPTIONS", "halt_on_error=1");
            let mut child = (cmd.stdin(Stdio::piped()))
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .expect("spawn");
            // Held open, so the reading thread waits for the whole run.
            let _input = child.stdin.take();
            let mut out = child.stdout.take().expect("piped stdout");
            let mut byte = [0u8; 1];
            while out.read(&mut byte).expect("read stdout") == 1 && byte[0] != b'\n' {}
            drop(out);
            let status = ended(&mut child, RUN_LIMIT, &what);
            let mut err = String::new();
            (child.stderr.take().expect("piped stderr"))
                .read_to_string(&mut err)
                .expect("read stderr");
            assert_eq!(
                (status.signal(), err.as_str()),
                (Some(SIGPIPE), ""),
                "{what}"
            );
        }
    }
}

/// `examples/wc.weir` and `wgrep`, built as `weir build` builds them, stop on a failed stdout as
/// coreutils' `wc` and ripgrep 16 do: into `/dev/full` wc prints `wc: write error: No space left
/// on device` and exits 1, and wgrep prints `wgrep: No space left on device` and exits 2
/// (ripgrep's status; its words add the file's path and `(os error 28)`); wgrep's matches into a
/// pipe whose reader has gone stop it quietly with status 1, the file's output unfinished, as
/// they stop ripgrep. wc into a pipe whose reader is gone ends by SIGPIPE, as coreutils' does,
/// and, started with SIGPIPE ignored, as the root's halt naming the error (decision 14695).
#[test]
fn wc_and_wgrep_stop_on_a_failed_stdout_real_backends() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let dir = Scratch::new("native-stdout-tools");
    let line = "a line of text to count and to match\n";
    std::fs::write(dir.join("big.txt"), line.repeat(20_000)).expect("write big.txt");
    let build = |src: &str, name: &str| {
        let out = Command::new(env!("CARGO_BIN_EXE_weir"))
            .args(["build", root.join(src).to_str().expect("UTF-8"), "-o"])
            .arg(dir.join(name))
            .output_within(TOOL_LIMIT)
            .expect("weir build");
        assert!(
            out.status.success(),
            "{src}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        dir.join(name)
    };
    let wc = build("examples/wc.weir", "wc");
    let wgrep = build("wgrep/main.weir", "wgrep");
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        let run = |bin: &Path, args: &[&str]| {
            let mut c = Command::new(bin);
            c.current_dir(dir.path())
                .env("WEIR_DEVICE", device.name())
                .args(args);
            c
        };
        let full = into_full_disk(&mut run(&wc, &["big.txt"]));
        assert_eq!(
            full,
            (
                Some(1),
                "wc: write error: No space left on device\n".to_string()
            ),
            "{device:?}"
        );
        let full = into_full_disk(&mut run(&wgrep, &["line", "big.txt"]));
        assert_eq!(
            full,
            (Some(2), "wgrep: No space left on device\n".to_string()),
            "{device:?}"
        );
        let (status, err) = into_gone_pipe(&wc, &["big.txt"], dir.path(), device, false);
        assert_eq!(
            (status.signal(), err.as_str()),
            (Some(SIGPIPE), ""),
            "{device:?}"
        );
        let (status, err) = into_gone_pipe(&wc, &["big.txt"], dir.path(), device, true);
        assert_eq!(
            (status.code(), err.as_str()),
            (Some(9), "halt \"standard output: Broken pipe\"\n"),
            "{device:?}"
        );
        let what = format!("wgrep {device:?}");
        let (status, err) = into_closed_pipe(&mut run(&wgrep, &["line", "big.txt"]), &what);
        assert_eq!((status.code(), err.as_str()), (Some(1), ""), "{what}");
    }
}

/// Runs `cmd` with its stdout a new terminal, stdin and stderr none: the status, and what the
/// terminal was sent, its line ends as the program wrote them.
fn into_terminal(cmd: &mut Command, what: &str) -> (Option<i32>, String) {
    unsafe extern "C" {
        fn posix_openpt(flags: c_int) -> c_int;
        fn grantpt(fd: c_int) -> c_int;
        fn unlockpt(fd: c_int) -> c_int;
        fn ptsname(fd: c_int) -> *const c_char;
    }
    const O_RDWR: c_int = 2;
    // SAFETY: the descriptor is new and owned by `master` alone; `ptsname`'s static buffer is
    // copied before any other call, and this is the only caller in the process.
    let (mut master, name) = unsafe {
        let fd = posix_openpt(O_RDWR);
        assert!(fd >= 0, "posix_openpt: {}", std::io::Error::last_os_error());
        let master = File::from_raw_fd(fd);
        assert_eq!((grantpt(fd), unlockpt(fd)), (0, 0), "grantpt, unlockpt");
        let name = CStr::from_ptr(ptsname(master.as_raw_fd()));
        (master, name.to_str().expect("UTF-8").to_owned())
    };
    let slave = (File::options().read(true).write(true).open(&name)).expect("open the terminal");
    let mut child = (cmd.stdin(Stdio::null()).stdout(slave).stderr(Stdio::null()))
        .spawn()
        .expect("spawn");
    // The command holds the slave: a read of the master ends once every holder has gone.
    cmd.stdout(Stdio::null());
    let reader = std::thread::spawn(move || {
        let (mut sent, mut buf) = (Vec::new(), [0u8; 4096]);
        while let Ok(n @ 1..) = master.read(&mut buf) {
            sent.extend_from_slice(&buf[..n]);
        }
        sent
    });
    let status = ended(&mut child, RUN_LIMIT, what);
    let sent = String::from_utf8(reader.join().expect("terminal reader")).expect("UTF-8");
    (status.code(), sent.replace("\r\n", "\n"))
}

/// The root's `Terminal` answers for each stream apart, and not under `--report`, whose streams
/// are the interpreter's; `wgrep` on a terminal colours, numbers and groups its lines byte for
/// byte as ripgrep 16 does, without colour where `NO_COLOR` or `TERM=dumb` asks, and into a pipe
/// prints none of it.
#[test]
fn a_terminal_is_told_from_a_pipe() {
    let src = "fn main() -> ExitCode with Terminal {
    let (i, o, e) = (Terminal.stdin(), Terminal.stdout(), Terminal.stderr());
    ExitCode { code: if i { 1 } else { 0 } +% if o { 2 } else { 0 } +% if e { 4 } else { 0 } }
}
";
    let bin = surface(src, O2);
    let (code, _) = into_terminal(&mut Command::new(&bin.path), "Terminal");
    assert_eq!(code, Some(2));
    let (code, _) = into_terminal(
        Command::new(&bin.path).env("WEIR_RT", "--report"),
        "Terminal --report",
    );
    assert_eq!(code, Some(0));

    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let dir = Scratch::new("native-terminal");
    std::fs::write(dir.join("a"), "fn x fn\nno\nfn\n").expect("write a");
    std::fs::write(dir.join("b"), "no\nfn\n").expect("write b");
    let wgrep = dir.join("wgrep");
    let out = Command::new(env!("CARGO_BIN_EXE_weir"))
        .args([
            "build",
            root.join("wgrep/main.weir").to_str().expect("UTF-8"),
            "-o",
        ])
        .arg(&wgrep)
        .output_within(TOOL_LIMIT)
        .expect("weir build");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let run = |term: &str| {
        let mut c = Command::new(&wgrep);
        (c.current_dir(dir.path()).args(["fn", "a", "b"]))
            .env_remove("NO_COLOR")
            .env("TERM", term);
        c
    };
    let plain = "a\n1:fn x fn\n3:fn\n\nb\n2:fn\n";
    let fun = "\x1b[0m\x1b[1m\x1b[31mfn\x1b[0m";
    let number = |n: u32| format!("\x1b[0m\x1b[32m{n}\x1b[0m:");
    let path = |p: &str| format!("\x1b[0m\x1b[35m{p}\x1b[0m\n");
    let coloured = format!(
        "{}{}{fun} x {fun}\n{}{fun}\n\n{}{}{fun}\n",
        path("a"),
        number(1),
        number(3),
        path("b"),
        number(2)
    );
    let got = into_terminal(&mut run("xterm"), "wgrep");
    assert_eq!(got, (Some(0), coloured));
    let got = into_terminal(&mut run("dumb"), "wgrep TERM=dumb");
    assert_eq!(got, (Some(0), plain.to_string()));
    let got = into_terminal(run("xterm").env("NO_COLOR", "1"), "wgrep NO_COLOR");
    assert_eq!(got, (Some(0), plain.to_string()));
    let piped = run("xterm").output_within(RUN_LIMIT).expect("run wgrep");
    assert_eq!(
        String::from_utf8_lossy(&piped.stdout),
        "a:fn x fn\na:fn\nb:fn\n"
    );
}
