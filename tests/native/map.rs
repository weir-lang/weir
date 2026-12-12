//! `std::fs::Dir::map` (R-Path clauses 6 to 8) on the host's files: a mapped file's view keeps
//! the bytes of the map while another process truncates and rewrites the file and while the
//! program itself does, on io_uring and epoll natively and under `weir run` alike; and a map of a
//! file open for writing, of a directory, of a FIFO, past the live mappings' limit and of a file
//! whose copy the process could not pay for is refused alike.

use std::io::Write;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use super::common::{OutputWithin, RUN_LIMIT, Scratch};
use super::{Bin, Device, O0, O2_TSAN, REAL_BACKENDS, file_analysis, refused, tsan_skipped};

const PROGRAM: &str = r#"use std::buf::{Buf};
use std::error::{ErrorKind};
use std::fs::{Blocking, Dir, Fs, cwd};
use std::io::{read_line};
use std::string::{print};

// Maps `f.txt`, says so by making `ready` (the interpreter prints only at the end) and waits for
// a line, while the test truncates and rewrites the file; then prints the view, rewrites the file
// itself and prints the view and the file.
fn kept(dir: &Dir) -> Result<Unit, ErrorKind> with Fs, Stdin, Stdout, Alloc {
    let m = dir.map(b"f.txt")?;
    dir.write_all(b"ready", b"")?;
    Stdout.write("mapped\n");
    let line: Buf<u8> = Buf::new();
    let _ = read_line(&mut line);
    Stdout.write_bytes(m.bytes());
    dir.write_all(b"f.txt", b"own\n")?;
    Stdout.write_bytes(m.bytes());
    Stdout.write_bytes(dir.read_all(b"f.txt")?.as_bytes());
    Ok(())
}

// What `map` answers for `path`.
fn said(dir: &Dir, what: Str, path: &[u8]) with Fs, Stdout {
    match dir.map(path) {
        Ok(_) => print(&f"{what}: mapped\n"),
        Err(e) => print(&f"{what}: {e}\n"),
    }
}

fn main() -> Int with Sys, Stdin, Stdout, Alloc {
    with Blocking {
        match cwd() {
            Ok(dir) => {
                if let Err(e) = kept(&dir) { print(&f"refused: {e}\n") };
                match dir.create(b"w.txt") {
                    Ok(w) => {
                        said(&dir, "open for writing", b"w.txt");
                        let _ = w.close();
                    },
                    Err(_) => Stdout.write("no w.txt\n"),
                };
                said(&dir, "a directory", b".");
                0
            },
            Err(_) => 1,
        }
    }
}
"#;

/// The longest a writer of a mapped file waits for the copy that releases the lease: the copy of
/// a few bytes takes microseconds, the kernel's `lease-break-time` 45 s by default.
const WRITER_WAITS: Duration = Duration::from_secs(10);

/// Runs `cmd` in `dir`, whose `f.txt` it maps: once it has made `ready`, the file is truncated
/// and rewritten from this process, which waits on the program's lease until the program has
/// copied its mapping aside (the interpreter's lease ends with its copy, before `ready`), at
/// most `WRITER_WAITS`, far below the kernel's `lease-break-time`; then the program is let go. A
/// program that does not map (it prints `refused`, and makes no `ready`) is let go at its end.
/// Its stdout.
fn rewritten_while_mapped(cmd: &mut Command, dir: &Scratch) -> String {
    std::fs::write(dir.join("f.txt"), "hello, old contents\n").expect("write f.txt");
    let _ = std::fs::remove_file(dir.join("w.txt"));
    let _ = std::fs::remove_file(dir.join("ready"));
    let mut child = (cmd.current_dir(dir.path()))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn");
    let mut stdin = child.stdin.take().expect("piped stdin");
    let started = Instant::now();
    let mapped = loop {
        if dir.join("ready").exists() {
            break true;
        }
        if started.elapsed() > Duration::from_secs(20) || child.try_wait().ok().flatten().is_some()
        {
            break false;
        }
        std::thread::sleep(Duration::from_millis(5));
    };
    if mapped {
        let writing = Instant::now();
        std::fs::write(dir.join("f.txt"), "new\n").expect("rewrite f.txt");
        assert!(
            writing.elapsed() < WRITER_WAITS,
            "the writer waited {:?}",
            writing.elapsed()
        );
    }
    let _ = stdin.write_all(b"go\n");
    drop(stdin);
    let out = child.wait_with_output().expect("wait");
    assert!(
        out.status.code().is_some(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// Decision 14225: the defined outcome of a file truncated and rewritten while mapped is the
/// bytes of the map, by another process and by the program itself, on every backend, the
/// interpreter's included; a map that a file system without leases refuses is refused alike.
#[test]
fn mapped_file_rewritten_real_backends() {
    let dir = Scratch::new("native-map");
    let path = dir.join("map.weir");
    std::fs::write(&path, PROGRAM).expect("write map.weir");
    let bin = Bin::of(&file_analysis(&path, PROGRAM), O0);
    let interpreted = rewritten_while_mapped(
        Command::new(env!("CARGO_BIN_EXE_weir"))
            .arg("run")
            .arg(&path),
        &dir,
    );
    if interpreted.starts_with("mapped\n") {
        let kept = "mapped\nhello, old contents\nhello, old contents\nown\nopen for writing: ";
        assert!(interpreted.starts_with(kept), "{interpreted}");
    }
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        let native = rewritten_while_mapped(&mut bin.command(device, None), &dir);
        assert_eq!(native, interpreted, "{}", device.name());
    }
    // The simulated tree starts empty, so there `f.txt` is not found, alike.
    let sim_interpreted = rewritten_while_mapped(
        (Command::new(env!("CARGO_BIN_EXE_weir")).env("WEIR_DEVICE", "sim"))
            .arg("run")
            .arg(&path),
        &dir,
    );
    let sim = rewritten_while_mapped(&mut bin.command(Device::Sim, None), &dir);
    assert!(sim.starts_with("refused: "), "{sim}");
    assert_eq!(sim, sim_interpreted, "sim");
}

const LIMITS: &str = r#"use std::fs::{Blocking, Dir, Fs, cwd};
use std::string::{print};

// Maps `f` `n` more times, each mapping held while the deeper ones are taken: how many it took.
fn deep(dir: &Dir, n: Int) -> Int with Fs, Stdout, Alloc {
    if n == 0 { return 0 };
    match dir.map(b"f") {
        Ok(m) => {
            let k = deep(dir, n -% 1);
            if m.bytes().len() == 3 { k +% 1 } else { k }
        },
        Err(e) => {
            print(&f"refused at depth {n}: {e}\n");
            0
        },
    }
}

// What `map` answers for `path`.
fn said(dir: &Dir, what: Str, path: &[u8]) with Fs, Stdout {
    match dir.map(path) {
        Ok(_) => print(&f"{what}: mapped\n"),
        Err(e) => print(&f"{what}: {e}\n"),
    }
}

fn main() -> Int with Sys, Stdout, Alloc {
    with Blocking {
        match cwd() {
            Ok(dir) => {
                print(&f"mapped {deep(&dir, 300)}\n");
                said(&dir, "a FIFO", b"q");
                said(&dir, "64 MiB", b"mid");
                said(&dir, "6 GiB", b"big");
                0
            },
            Err(_) => 1,
        }
    }
}
"#;

/// What a run of `LIMITS` is confined by: each leaves room for the 64 MiB file's mapping and
/// copy, not the 6 GiB one's.
#[derive(Clone, Copy)]
enum Confined {
    /// Nothing.
    Not,
    /// `RLIMIT_AS` of `AS_KIB`, set by the shell that runs it.
    AddressSpace,
    /// A systemd scope of the user's manager with `memory.max` of `CGROUP_MAX`, and no swap.
    Cgroup,
}

const AS_KIB: u64 = 8 << 20;
const CGROUP_MAX: &str = "512M";

/// `cmd` run in `dir` as `how` confines it: its stdout.
fn stdout_in(cmd: &Command, dir: &Scratch, how: Confined) -> String {
    let mut sh = match how {
        Confined::Not | Confined::AddressSpace => Command::new("sh"),
        Confined::Cgroup => {
            let mut c = Command::new("systemd-run");
            c.args(["--user", "--scope", "-q", "-p", "MemorySwapMax=0", "-p"])
                .arg(format!("MemoryMax={CGROUP_MAX}"))
                .arg("sh");
            c
        }
    };
    let limit = match how {
        Confined::AddressSpace => format!("ulimit -v {AS_KIB} && "),
        Confined::Not | Confined::Cgroup => String::new(),
    };
    sh.arg("-c")
        .arg(format!("{limit}exec \"$0\" \"$@\""))
        .arg(cmd.get_program())
        .args(cmd.get_args())
        .current_dir(dir.path());
    for (k, v) in cmd.get_envs() {
        match v {
            Some(v) => sh.env(k, v),
            None => sh.env_remove(k),
        };
    }
    let out = sh.output_within(RUN_LIMIT).expect("run");
    assert!(
        out.status.code().is_some(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// Whether the user's systemd manager makes a memory-limited scope here; a host without one
/// (a container, no user session) cannot run the cgroup half.
fn user_scopes() -> bool {
    (Command::new("systemd-run"))
        .args(["--user", "--scope", "-q", "-p", "MemoryMax=512M", "true"])
        .output_within(RUN_LIMIT)
        .is_ok_and(|o| o.status.success())
}

/// Decisions 14232, 14234, 14250 and 14251: past `MAP_SLOTS` live mappings the next map is
/// `EMFILE`, a FIFO is refused without waiting for a writer, and a file whose copy would not fit
/// the process's `RLIMIT_AS`, or its cgroup's `memory.max`, is `ENOMEM` while one whose copy fits
/// maps, alike under `weir run` and natively on every real backend; built with ThreadSanitizer no
/// file maps (`EOPNOTSUPP`).
#[test]
fn map_limits_real_backends() {
    let dir = Scratch::new("native-map-limits");
    let path = dir.join("limits.weir");
    std::fs::write(&path, LIMITS).expect("write limits.weir");
    std::fs::write(dir.join("f"), "abc").expect("write f");
    let st = Command::new("mkfifo")
        .arg(dir.join("q"))
        .output_within(RUN_LIMIT)
        .expect("mkfifo");
    assert!(st.status.success(), "mkfifo");
    for (name, len) in [("mid", 64u64 << 20), ("big", 6 << 30)] {
        (std::fs::File::create(dir.join(name)).and_then(|f| f.set_len(len))).expect("sparse file");
    }
    let mut run = Command::new(env!("CARGO_BIN_EXE_weir"));
    run.arg("run").arg(&path);
    let an = file_analysis(&path, LIMITS);
    let bin = Bin::of(&an, O0);
    let scopes = user_scopes();
    if !scopes {
        eprintln!("skipped the cgroup half: systemd-run --user makes no memory-limited scope here");
    }
    for how in [Confined::AddressSpace, Confined::Cgroup] {
        if matches!(how, Confined::Cgroup) && !scopes {
            continue;
        }
        let interpreted = stdout_in(&run, &dir, how);
        if !interpreted.starts_with("refused at depth 300:") {
            let want = "refused at depth 44: Too many open files\nmapped 256\n\
                        a FIFO: Operation not supported\n64 MiB: mapped\n\
                        6 GiB: Cannot allocate memory\noutcome: value 0\ntrace: \n";
            assert_eq!(interpreted, want);
        }
        for device in REAL_BACKENDS {
            if refused(device) {
                continue;
            }
            let native = stdout_in(&bin.command(device, None), &dir, how);
            assert_eq!(native, interpreted, "{}", device.name());
        }
    }
    if tsan_skipped() {
        return;
    }
    let tsan = Bin::of(&an, O2_TSAN);
    let out = stdout_in(&tsan.command(Device::Epoll, None), &dir, Confined::Not);
    assert!(
        out.starts_with("refused at depth 300: Operation not supported\nmapped 0\n"),
        "{out}"
    );
}
