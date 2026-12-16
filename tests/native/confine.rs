//! `weir build --confine` (systems.md §26): the kernel refuses what the program's root authority
//! lacks, to its linked C as to its Weir code, and a confined program holding an authority still
//! uses it. Built at -O0: what is measured is the kernel's answer, not the code.

use std::io::{Read, Write};
use std::net::TcpStream;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use super::common::{OutputWithin, RUN_LIMIT, Scratch, skip_or_fail};
use super::{Bin, Device, RtFlags, analysis, file_analysis, reserve_port, with_port};
use weir::native::BuildOpts;

/// The opt-out for a kernel without Landlock ABI 2, which a confined program holding files needs.
const ALLOW_NO_LANDLOCK: &str = "WEIR_ALLOW_NO_LANDLOCK";

const CONFINED: BuildOpts = BuildOpts {
    confine: true,
    ..BuildOpts::O0
};

/// Whether this kernel has Landlock ABI 2 or newer (`landlock_create_ruleset`'s version query,
/// syscall 444 on every architecture); a skip noted on stderr under `WEIR_ALLOW_NO_LANDLOCK=1`,
/// else the test fails naming the variable (docs/process.md §8 item 5).
fn landlock_or_skip() -> bool {
    use std::ffi::c_long;
    unsafe extern "C" {
        fn syscall(n: c_long, ...) -> c_long;
    }
    // SAFETY: the version query reads no memory (a null attribute of size 0).
    let abi = unsafe { syscall(444, std::ptr::null::<u8>(), 0 as c_long, 1 as c_long) };
    if abi >= 2 {
        return true;
    }
    skip_or_fail(
        ALLOW_NO_LANDLOCK,
        &format!("this kernel has no Landlock ABI 2 (version query: {abi})"),
    );
    false
}

/// The binary's stdout run with `--report` on `device` in `dir`.
fn report(bin: &Bin, device: Device, dir: &Path) -> String {
    let out = (bin.command(device, None).current_dir(dir))
        .output_within(RUN_LIMIT)
        .expect("run");
    String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr)
}

/// `main` holds no device authority, and linked externs' `with {}` rows let C's `socket` and
/// `system` be called anyway: unconfined the socket opens (1) and the shell runs (10); confined
/// seccomp refuses both (0). The unconfined binary does not even link the confinement code.
#[test]
fn confine_refuses_a_socket_and_a_process_to_a_program_without_them() {
    let src = include_str!("confine_socket.weir");
    let an = file_analysis(Path::new("confine_socket.weir"), src);
    let dir = Scratch::new("confine-socket");
    let plain = Bin::of(&an, BuildOpts::O0);
    let confined = Bin::of(&an, CONFINED);
    let got = report(&plain, Device::Epoll, dir.path());
    assert!(got.starts_with("outcome: value 11\n"), "{got}");
    let got = report(&confined, Device::Epoll, dir.path());
    assert!(got.starts_with("outcome: value 0\n"), "{got}");
    let linked = |b: &Bin| {
        let bytes = std::fs::read(&b.path).expect("the binary");
        bytes.windows(16).any(|w| w == b"weir_dev_confine")
    };
    assert!(!linked(&plain) && linked(&confined));
}

/// A program holding files reads `data.txt` beneath its working directory through std's `Fs`
/// (its size, 5, times 10), then tries `/etc/hostname` through a linked `open` (+1 when it
/// opens): unconfined both succeed (51); confined Landlock refuses the C open (50).
#[test]
fn confine_keeps_files_beneath_the_working_directory() {
    if !landlock_or_skip() {
        return;
    }
    let src = include_str!("confine_files.weir");
    let an = file_analysis(Path::new("confine_files.weir"), src);
    let dir = Scratch::new("confine-files");
    std::fs::write(dir.join("data.txt"), "hello").expect("write data.txt");
    let plain = report(&Bin::of(&an, BuildOpts::O0), Device::Epoll, dir.path());
    assert!(plain.starts_with("outcome: value 51\n"), "{plain}");
    let confined = Bin::of(&an, CONFINED);
    let got = report(&confined, Device::Epoll, dir.path());
    assert!(got.starts_with("outcome: value 50\n"), "{got}");
}

/// Decision 390 (c)'s server, which holds the network, serves two TCP clients confined on the
/// epoll backend; forced onto io_uring, whose ring ops seccomp cannot see, it halts at start
/// naming why, before it listens.
#[test]
fn confine_serves_tcp_holding_network_and_refuses_io_uring() {
    let port = reserve_port();
    let src = with_port(include_str!("serve_external.w"), "8082", &port);
    let bin = Bin::of(&analysis(&src), CONFINED);
    let mut cmd = bin.command(Device::Epoll, None);
    let server = std::thread::spawn(move || cmd.output_within(RUN_LIMIT));
    let talked = super::echo_two_clients(port.n, &server);
    let out = server.join().expect("server thread").expect("run");
    let got = String::from_utf8_lossy(&out.stdout);
    assert!(
        talked.is_ok() && out.status.success() && got.starts_with("outcome: value 0\n"),
        "clients {:?}, server {}:\n{got}{}",
        talked.err(),
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    let dir = Scratch::new("confine-uring");
    let got = report(&bin, Device::Uring, dir.path());
    assert!(
        got.starts_with("outcome: halt \"--confine: io_uring's operations bypass seccomp"),
        "{got}"
    );
}

/// `examples/kvd.weir` (two workers over the simulated device, `--sequential-par`) prints the
/// same outcome and trace confined as unconfined.
#[test]
fn confine_runs_kvd_example_with_equal_output() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/kvd.weir");
    let src = std::fs::read_to_string(&path).expect("examples/kvd.weir");
    let an = file_analysis(&path, &src);
    let dir = Scratch::new("confine-kvd");
    let run = |opts| {
        let bin = Bin::of(&an, opts);
        let out = (bin.command(Device::Sim, None).rt(&["--sequential-par"]))
            .current_dir(dir.path())
            .output_within(RUN_LIMIT)
            .expect("run");
        (
            out.status.code(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
        )
    };
    let plain = run(BuildOpts::O0);
    assert!(plain.1.starts_with("outcome: value 9\n"), "{plain:?}");
    assert_eq!(run(CONFINED), plain);
}

/// `examples/echo.weir`, a plain binary on the real network that holds only the network and
/// serves each connection on a thread of its own, echoes a line and prints the same confined as
/// unconfined.
#[test]
fn confine_runs_echo_example_with_equal_output() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/echo.weir");
    let src = std::fs::read_to_string(&path).expect("examples/echo.weir");
    let an = file_analysis(&path, &src);
    let dir = Scratch::new("confine-echo");
    let serve = |opts| {
        let bin = Bin::of(&an, opts);
        let port = reserve_port();
        let mut child = Command::new(&bin.path)
            .arg(port.n.to_string())
            .current_dir(dir.path())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("start echo");
        let start = Instant::now();
        let mut s = loop {
            match TcpStream::connect(("127.0.0.1", port.n)) {
                Ok(s) => break s,
                Err(e) if start.elapsed() > Duration::from_secs(20) => {
                    let _ = child.kill();
                    panic!("echo never listened: {e}");
                }
                Err(_) => std::thread::sleep(Duration::from_millis(20)),
            }
        };
        s.set_read_timeout(Some(Duration::from_secs(10)))
            .expect("timeout");
        s.write_all(b"hi\n").expect("send");
        let mut back = [0u8; 3];
        let echoed = s.read_exact(&mut back).map(|()| back.to_vec());
        let _ = child.kill();
        let out = child.wait_with_output().expect("echo's output");
        let printed = String::from_utf8_lossy(&out.stdout).replace(&port.n.to_string(), "PORT");
        (
            echoed.ok(),
            printed,
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };
    let plain = serve(BuildOpts::O0);
    assert_eq!(
        plain,
        (
            Some(b"hi\n".to_vec()),
            "listening on 127.0.0.1:PORT\n".to_string(),
            String::new()
        )
    );
    assert_eq!(serve(CONFINED), plain);
}

/// Systems.md §27.3, §27.4: `op_statat`, `op_fstat`, `op_readlinkat` and `op_symlinkat` are the
/// files class. Held, `native/metadata.w` (which makes, reads, follows and removes links beneath
/// its working directory) prints the same confined as unconfined on epoll; not held, a linked
/// `symlink` makes a link unconfined (1) and is refused confined (0).
#[test]
fn confine_holds_files_for_metadata_and_links() {
    if !landlock_or_skip() {
        return;
    }
    let dir = Scratch::new("confine-links");
    let an = file_analysis(Path::new("metadata.w"), include_str!("metadata.w"));
    let plain = report(&Bin::of(&an, BuildOpts::O0), Device::Epoll, dir.path());
    assert!(
        plain.starts_with("outcome: value 0\n") && !plain.contains("wrong"),
        "{plain}"
    );
    assert_eq!(
        report(&Bin::of(&an, CONFINED), Device::Epoll, dir.path()),
        plain
    );
    let src = include_str!("confine_symlink.weir");
    let an = file_analysis(Path::new("confine_symlink.weir"), src);
    let got = report(&Bin::of(&an, BuildOpts::O0), Device::Epoll, dir.path());
    assert!(got.starts_with("outcome: value 1\n"), "{got}");
    let got = report(&Bin::of(&an, CONFINED), Device::Epoll, dir.path());
    assert!(got.starts_with("outcome: value 0\n"), "{got}");
}

/// Systems.md §27.5, §27.6, §27.8: the wall clock, a timed park and the environment's listing
/// belong to no class (clocks are never confined, §26.5; a park's timer is the device's own; `Env`
/// is the root's start-time snapshot), so a program holding no device authority reads both
/// confined as unconfined: past the simulated epoch (1), a variable listed (10), its own name
/// (100); and 20 rounds of `native/park_stress.w`'s raced timed parks each complete, confined.
#[test]
fn confine_holds_no_class_for_the_wall_clock_and_the_environment() {
    let src = "fn main[sy: Sys, e: Env]() -> Int {
        let b: Array[1] u8 = array_repeat(0u8, 1);
        let late = if sys_run[sy](op_realtime()) > 1000000000000000000 { 1 } else { 0 };
        let listed = match e.var_at(0usize, array_view_mut(&mut b)) { Ok(len) => 10, Err(err) => 0 };
        let named = match e.program(array_view_mut(&mut b)) { Ok(len) => 100, Err(err) => 0 };
        late +% listed +% named
    }";
    let an = analysis(src);
    let dir = Scratch::new("confine-clock");
    for opts in [BuildOpts::O0, CONFINED] {
        let got = report(&Bin::of(&an, opts), Device::Epoll, dir.path());
        assert!(got.starts_with("outcome: value 111\n"), "{got}");
    }
    let rounds = "fn rounds() -> Int { 500 }";
    let park = include_str!("park_stress.w");
    assert!(park.contains(rounds), "park_stress.w names its rounds");
    let park = park.replace(rounds, "fn rounds() -> Int { 20 }");
    let got = report(
        &Bin::of(&analysis(&park), CONFINED),
        Device::Epoll,
        dir.path(),
    );
    let v: u64 = (got.strip_prefix("outcome: value "))
        .and_then(|r| r.lines().next()?.parse().ok())
        .unwrap_or_else(|| panic!("{got}"));
    // No bad round, and the three good counts add up to the 20 rounds.
    let counts = [v / 100_000_000 % 10_000, v / 10_000 % 10_000, v % 10_000];
    assert!(
        v < 1_000_000_000_000 && counts.iter().sum::<u64>() == 20,
        "{got}"
    );
}
