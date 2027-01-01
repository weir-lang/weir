//! `std::signal` with signals that come from outside (docs/systems.md §28.3): signals.weir, by both
//! backends.

use std::io::{BufRead, BufReader, Read};
use std::os::unix::process::ExitStatusExt;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::Duration;

use super::{Bin, O2, REAL_BACKENDS, file_analysis, refused};

/// What a program does by its first argument, the signals it is sent with the wait before each once it
/// is ready, whether it is started with INT and HUP ignored, what it writes then, and the signal it
/// dies of.
struct Case {
    how: &'static str,
    ignores: bool,
    sent: &'static [(u64, &'static str)],
    writes: &'static str,
    dies: Option<i32>,
}

const CASES: [Case; 8] = [
    // A wait on the reactor beside other tasks.
    Case {
        how: "works",
        ignores: false,
        sent: &[(0, "INT")],
        writes: "ends with 130\n",
        dies: None,
    },
    // Two that one key press may be, while it cleans up.
    Case {
        how: "cleans up",
        ignores: false,
        sent: &[(0, "INT"), (1, "INT"), (100, "INT")],
        writes: "SIGINT\ncleaning up\nclean\n",
        dies: None,
    },
    // Given back, the next ends the program.
    Case {
        how: "gives back",
        ignores: false,
        sent: &[(0, "INT"), (500, "INT")],
        writes: "SIGINT\ngiven back\n",
        dies: Some(2),
    },
    // One that nobody was told of is not lost as the signals are given back.
    Case {
        how: "never reads",
        ignores: false,
        sent: &[(0, "WINCH"), (0, "INT")],
        writes: "",
        dies: Some(2),
    },
    // Another is.
    Case {
        how: "forgets",
        ignores: false,
        sent: &[(0, "USR1")],
        writes: "goes on\n",
        dies: None,
    },
    // A signal nobody asked for does what it does.
    Case {
        how: "has others",
        ignores: false,
        sent: &[(0, "INT")],
        writes: "",
        dies: Some(2),
    },
    Case {
        how: "waits",
        ignores: false,
        sent: &[(0, "HUP")],
        writes: "SIGHUP\n",
        dies: None,
    },
    // What it was started ignoring never comes.
    Case {
        how: "waits",
        ignores: true,
        sent: &[(0, "HUP"), (0, "INT"), (100, "TERM")],
        writes: "SIGTERM\n",
        dies: None,
    },
];

fn plays(run: &Command) {
    for c in &CASES {
        let first = if c.ignores { "trap '' INT HUP; " } else { "" };
        let mut child = Command::new("sh")
            .args(["-c", &format!("{first}exec \"$@\""), "sh"])
            .arg(run.get_program())
            .args(run.get_args())
            .arg(c.how)
            .envs(run.get_envs().filter_map(|(k, v)| Some((k, v?))))
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("start");
        let pid = child.id().to_string();
        let mut out = BufReader::new(child.stdout.take().expect("its output"));
        let mut line = String::new();
        out.read_line(&mut line).expect("a line");
        for (ms, signal) in c.sent {
            std::thread::sleep(Duration::from_millis(*ms));
            let sent = Command::new("kill").args(["-s", signal, &pid]).status();
            assert!(sent.expect("kill").success(), "{}: {signal}", c.how);
        }
        let mut rest = String::new();
        out.read_to_string(&mut rest).expect("the rest");
        let end = child.wait_with_output().expect("its end");
        let errors = String::from_utf8_lossy(&end.stderr);
        assert_eq!(line, "ready\n", "{}: {errors}", c.how);
        assert_eq!(rest, c.writes, "{}: {errors}", c.how);
        assert_eq!(end.status.signal(), c.dies, "{}: {:?}", c.how, end.status);
    }
}

#[test]
fn signals_come_as_they_were_sent() {
    let at = Path::new("tests/native/signals.weir");
    let bin = Bin::of(&file_analysis(at, include_str!("signals.weir")), O2);
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        plays(Command::new(&bin.path).env("WEIR_DEVICE", device.name()));
    }
}
