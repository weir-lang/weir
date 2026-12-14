//! The status a `weir` process exits with: one contract the CLI, `weir run`'s outcome and a
//! native binary's runtime share (decision 4211), so it sits below all three.

/// Every exit code of `weir`, in order: a test run exits with its worst test's.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum Exit {
    Ok = 0,
    /// The program does not parse or has diagnostics.
    Diagnostics = 1,
    /// A usage error, an unreadable file or manifest, a missing package, or a program outside
    /// what the command takes (the kernel fragment, the native slice, an unknown query target).
    Refused = 2,
    /// A run ended in a violation.
    Violation = 3,
    /// A run or a path ran out of fuel or deadlocked, or an exploration's budget ran out.
    Inconclusive = 4,
    /// An unchecked run reached an ill-formed construct.
    IllFormed = 5,
    /// The `pub` interface differs from the committed one (`interface --check`), a change is
    /// breaking to callers (`interface --diff`, `--since`), or a file is not formatted.
    Differs = 6,
    /// clang is missing or failed, the output could not be written, or a scratch or cache file
    /// could not be made, read or trusted.
    Toolchain = 7,
    /// `explore --conform`: a path ran code where the check never checked it (`crate::conform`).
    Unconformed = 8,
    /// `weir run` (and a native binary): the run ended in an unwind or a halt; `weir test`: a
    /// test did (and none in a violation); `weir explore --stop-on-failure`: a path did.
    Failed = 9,
    /// `weir explore`: a SIGINT or SIGTERM stopped it between two paths; 128 plus the signal,
    /// as a shell reports a process the signal ended (130, 143).
    Interrupted(u8) = 10,
    /// `weir run`: the run's output went to a pipe nobody reads; the process ends by SIGPIPE, as a
    /// C program does, which a shell reports as 141 (decision 14690).
    BrokenPipe = 11,
    /// weir panicked: its own bug, reported by the CLI's panic hook. Rust's code for a panic
    /// that ends a process, which a panic of `weir lsp`'s request loop does.
    Internal = 101,
    /// `weir run`: the run ended `exit <code>`, the program's own status (W-Root clause 4).
    Program(u8) = 102,
}

impl Exit {
    /// The process status: the code's number, or the program's own.
    pub fn code(self) -> u8 {
        match self {
            Exit::Program(c) => c,
            Exit::Ok => 0,
            Exit::Diagnostics => 1,
            Exit::Refused => 2,
            Exit::Violation => 3,
            Exit::Inconclusive => 4,
            Exit::IllFormed => 5,
            Exit::Differs => 6,
            Exit::Toolchain => 7,
            Exit::Unconformed => 8,
            Exit::Failed => 9,
            Exit::Interrupted(c) => c,
            Exit::BrokenPipe => 141,
            Exit::Internal => 101,
        }
    }
}

impl From<Exit> for std::process::ExitCode {
    fn from(e: Exit) -> Self {
        Self::from(e.code())
    }
}
