//! `weir build --confine` (systems.md §26): the program's root authority, computed from the
//! device ops its lowering reaches, which the runtime's `weir_rt_confine` (rt_dev.c) has the
//! kernel enforce before `main`'s body runs.
//!
//! The authority is an over-approximation by construction: an op lowered in any instance reachable
//! from `main` counts, on a path that never runs or under the simulated `Loopback` too, so the
//! kernel never refuses what the program's Weir code may do. Process creation, io_uring and
//! metadata writes are never held (no root capability grants them); threads, clocks, entropy and
//! inherited descriptors are never confined (research/confine.md §3).

use std::fmt;

use crate::syntax::DeviceOp;

/// Whether this host's kernel has the confinement `weir_rt_confine` installs: seccomp and
/// Landlock, on Linux for x86_64 and aarch64.
pub const SUPPORTED: bool = cfg!(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
));

/// Why `--confine` is refused where it is not [`SUPPORTED`].
pub const UNSUPPORTED: &str =
    "`--confine` builds for Linux on x86_64 and aarch64 only (seccomp and Landlock)";

/// The classes of root authority a confined binary keeps; `Default` is none.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Authority {
    /// TCP: sockets, bind, listen, connect, accept.
    pub net: bool,
    /// Files beneath the working directory and the `--dir` preopens.
    pub files: bool,
}

/// `weir_rt_confine`'s `held` bit for the network (rt_dev.c `CONFINE_NET`).
const NET: i64 = 1;
/// `weir_rt_confine`'s `held` bit for files (rt_dev.c `CONFINE_FILES`).
const FILES: i64 = 2;

impl Authority {
    /// Adds the class `op` needs; an op of neither class adds nothing: a clock or entropy read, an
    /// op on a descriptor whatever made it (`op_close`, `op_poll`, `op_recv`, `op_send`: a socket
    /// is made only by an op that needs the network), and a child's, whose start is refused
    /// (`EPERM`) in a confined program whatever it holds.
    pub fn add(&mut self, op: DeviceOp) {
        match op {
            DeviceOp::Listen
            | DeviceOp::Connect
            | DeviceOp::Accept
            | DeviceOp::Shutdown
            | DeviceOp::Bind
            | DeviceOp::SendTo
            | DeviceOp::RecvFrom
            | DeviceOp::SetOption
            | DeviceOp::GetOption
            | DeviceOp::Resolve
            | DeviceOp::Sockname => self.net = true,
            DeviceOp::Cwd
            | DeviceOp::Preopen
            | DeviceOp::Openat
            | DeviceOp::Mkdirat
            | DeviceOp::Removeat
            | DeviceOp::Renameat
            | DeviceOp::Size
            | DeviceOp::List
            | DeviceOp::ReadAt
            | DeviceOp::WriteAt
            | DeviceOp::Sync
            | DeviceOp::Statat
            | DeviceOp::Fstat
            | DeviceOp::Readlinkat
            | DeviceOp::Symlinkat
            | DeviceOp::Linkat
            | DeviceOp::SetSize
            | DeviceOp::Lock => self.files = true,
            DeviceOp::Close
            | DeviceOp::Poll
            | DeviceOp::Recv
            | DeviceOp::Send
            | DeviceOp::Spawn
            | DeviceOp::ChildPipe
            | DeviceOp::Kill
            | DeviceOp::SearchPath
            | DeviceOp::FindProgram
            | DeviceOp::Signals
            | DeviceOp::Timeout
            | DeviceOp::ParkTimeout
            | DeviceOp::Now
            | DeviceOp::Realtime
            | DeviceOp::Getrandom => {}
        }
    }

    /// The `held` operand of `weir_rt_confine`.
    pub fn bits(self) -> i64 {
        (if self.net { NET } else { 0 }) | (if self.files { FILES } else { 0 })
    }
}

/// What `weir build --confine` reports: which classes the program holds and which the kernel
/// refuses it, `holds files; refused: network, process creation, io_uring, metadata writes`.
impl fmt::Display for Authority {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let classes = [(self.net, "network"), (self.files, "files")];
        let held: Vec<&str> = (classes.iter())
            .filter_map(|&(on, name)| on.then_some(name))
            .collect();
        let refused: Vec<&str> = (classes.iter())
            .filter_map(|&(on, name)| (!on).then_some(name))
            .chain(["process creation", "io_uring", "metadata writes"])
            .collect();
        match held.is_empty() {
            true => f.write_str("holds nothing")?,
            false => write!(f, "holds {}", held.join(", "))?,
        }
        write!(f, "; refused: {}", refused.join(", "))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn classes_and_bits() {
        let mut a = Authority::default();
        assert_eq!(
            (a.bits(), a.to_string().as_str()),
            (
                0,
                "holds nothing; refused: network, files, process creation, io_uring, metadata writes"
            )
        );
        for op in [
            DeviceOp::Close,
            DeviceOp::Poll,
            DeviceOp::Now,
            DeviceOp::Getrandom,
        ] {
            a.add(op);
        }
        assert_eq!(a, Authority::default());
        a.add(DeviceOp::ReadAt);
        assert_eq!(
            (a.bits(), a.to_string().as_str()),
            (
                FILES,
                "holds files; refused: network, process creation, io_uring, metadata writes"
            )
        );
        a.add(DeviceOp::Connect);
        assert_eq!(
            (a.bits(), a.to_string().as_str()),
            (
                NET | FILES,
                "holds network, files; refused: process creation, io_uring, metadata writes"
            )
        );
    }
}
