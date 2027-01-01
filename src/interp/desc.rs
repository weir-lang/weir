//! The simulated device's records (R-Device, R-Path): the descriptors a `Value::Fd` indexes
//! (`Desc`: an open file description, a directory, a listener or one end of a connection), the
//! ops in flight a continuation table queues (`InFlight`), the errnos the device answers with,
//! and the readiness predicate the scheduler reads (`enabled_on`).

use std::collections::VecDeque;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};

use super::child::{self, Proc};
use super::files::{EBADF, ENOENT};
use super::*;

/// The errnos the device answers with, as Linux numbers them.
pub(super) const EIO: i64 = 5;
pub(super) const EINVAL: i64 = 22;
pub(super) const ENOSYS: i64 = 38;
pub(super) const ESPIPE: i64 = 29;
pub(super) const EPIPE: i64 = 32;
pub(super) const EADDRINUSE: i64 = 98;
pub(super) const ECONNREFUSED: i64 = 111;
pub(super) const ENOTSOCK: i64 = 88;
const EACCES: i64 = 13;
const EMSGSIZE: i64 = 90;
const EAFNOSUPPORT: i64 = 97;
pub(super) const EADDRNOTAVAIL: i64 = 99;
pub(super) const ENOTCONN: i64 = 107;
pub(super) const EOPNOTSUPP: i64 = 95;
pub(super) const ECONNRESET: i64 = 104;
pub(super) const ETIMEDOUT: i64 = 110;

/// The events `op_poll` may ask for, `POLLIN` and `POLLOUT` (any other mask is `EINVAL`, decision
/// 560), and those it answers unasked, `POLLERR` and `POLLHUP`.
const POLL_IN: i64 = 0x1;
const POLL_OUT: i64 = 0x4;
const POLL_ERR: i64 = 0x8;
const POLL_HUP: i64 = 0x10;

/// What a device op waits for (R-Device clause 10): its descriptor (its first operand, if it has
/// one), the events a poll asks for, and the instant of the device clock its wait ends at, `None`
/// for none.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Ask {
    pub(super) op: DeviceOp,
    pub(super) fd: Option<usize>,
    /// Of an `op_recv_from`, the room for its sender's record instead.
    pub(super) mask: i64,
    /// It waits for a simulated child, which comes to it by the clock alone (`M::comes`).
    pub(super) child: bool,
    pub(super) until: Option<i64>,
}

/// A socket address, as an address record states it (`AddrField`). A listen on port 0 takes the
/// lowest free port from `EPHEMERAL_PORT` (systems.md §27.7), which `op_sockname` reads back.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct SockAddr {
    ip: IpAddr,
    /// An IPv6 link-local address's scope id; 0 for any other, whose scope Linux does not look at.
    scope: u32,
    pub(super) port: u16,
}

/// The addresses `op_resolve` finds for `name` on the simulated network, whose one host is the
/// program's: an address as text is its own, and `localhost` and the names under it (RFC 6761) are
/// the host's two. A NUL is `EINVAL`, any other name `ENOENT`.
pub(super) fn resolved(name: &[u8]) -> Result<Vec<IpAddr>, i64> {
    if name.contains(&0) {
        return Err(EINVAL);
    }
    let name = String::from_utf8_lossy(name);
    if let Ok(ip) = name.parse() {
        return Ok(vec![ip]);
    }
    let name = name.strip_suffix('.').unwrap_or(&name).to_ascii_lowercase();
    if name.split('.').any(str::is_empty) {
        return Err(ENOENT);
    }
    if name == "localhost" || name.ends_with(".localhost") {
        return Ok(vec![Ipv6Addr::LOCALHOST.into(), Ipv4Addr::LOCALHOST.into()]);
    }
    Err(ENOENT)
}

impl SockAddr {
    /// The address record `b` starts with: `EINVAL` for a family that is none or a record cut
    /// short of its family's length.
    pub(super) fn of(b: &[u8]) -> Result<SockAddr, i64> {
        let port = |b: &[u8]| u16::from_le_bytes([b[2], b[3]]);
        match b {
            [AddrField::IPV4, 0, _, _, a, b1, c, d, ..] => Ok(SockAddr {
                ip: Ipv4Addr::new(*a, *b1, *c, *d).into(),
                scope: 0,
                port: port(b),
            }),
            [AddrField::IPV6, 0, _, _, rest @ ..] => {
                let (Some(ip), Some(scope)) = (rest.first_chunk::<16>(), rest.get(16..20)) else {
                    return Err(EINVAL);
                };
                let ip = Ipv6Addr::from(*ip);
                let scope = scope.iter().rev().fold(0, |s, &o| s << 8 | u32::from(o));
                Ok(SockAddr {
                    ip: ip.into(),
                    scope: if ip.is_unicast_link_local() { scope } else { 0 },
                    port: port(b),
                })
            }
            _ => Err(EINVAL),
        }
    }

    /// Its record, and how many of the bytes that is.
    pub(super) fn record(self) -> ([u8; AddrField::LEN_V6], usize) {
        let mut rec = [0u8; AddrField::LEN_V6];
        let mut put = |f: AddrField, v: &[u8]| {
            let at = f.span().0;
            rec[at..at + v.len()].copy_from_slice(v);
        };
        put(AddrField::Port, &self.port.to_le_bytes());
        let len = match self.ip {
            IpAddr::V4(ip) => {
                put(AddrField::Family, &[AddrField::IPV4]);
                put(AddrField::Ip, &ip.octets());
                AddrField::LEN
            }
            IpAddr::V6(ip) => {
                put(AddrField::Family, &[AddrField::IPV6]);
                put(AddrField::Ip, &ip.octets());
                put(AddrField::Scope, &self.scope.to_le_bytes());
                AddrField::LEN_V6
            }
        };
        (rec, len)
    }

    /// The address record `b` starts with, as one a socket is bound to: an IPv6 one that stands for
    /// an IPv4 one is `EINVAL`, as to a socket of IPv6 alone.
    pub(super) fn bound(b: &[u8]) -> Result<SockAddr, i64> {
        let a = SockAddr::of(b)?;
        match a.ip {
            IpAddr::V6(ip) if ip.to_ipv4_mapped().is_some() => Err(EINVAL),
            _ => Ok(a),
        }
    }

    /// The host at `ip`, at no port.
    pub(super) fn host(ip: IpAddr) -> SockAddr {
        SockAddr {
            ip,
            scope: 0,
            port: 0,
        }
    }

    /// The same address at `port`.
    pub(super) fn at(self, port: u16) -> SockAddr {
        SockAddr { port, ..self }
    }

    /// The host's own address of this one's family at `port`, `127.0.0.1` or `::1`: what a
    /// connect's own end takes.
    pub(super) fn own(self, port: u16) -> SockAddr {
        SockAddr {
            ip: match self.ip {
                IpAddr::V4(_) => Ipv4Addr::LOCALHOST.into(),
                IpAddr::V6(_) => Ipv6Addr::LOCALHOST.into(),
            },
            scope: 0,
            port,
        }
    }

    /// Where what is sent to it arrives: the host itself for `0.0.0.0` or `::`.
    pub(super) fn reached(self) -> SockAddr {
        if self.ip.is_unspecified() {
            self.own(self.port)
        } else {
            self
        }
    }

    /// Whether the two are of one family, which a socket is of for good (`IPV6_V6ONLY`).
    fn is_like(self, a: SockAddr) -> bool {
        self.ip.is_ipv4() == a.ip.is_ipv4()
    }

    /// How well a socket bound here serves what is sent to `to` (`reached`): 2 on that address, 1
    /// on every one of the host, which `to` is one of (`127.0.0.0/8` or `::1`), `None` not.
    fn serves(self, to: SockAddr) -> Option<u8> {
        if self == to {
            return Some(2);
        }
        let any = self.ip.is_unspecified() && to.ip.is_loopback();
        (any && self.is_like(to) && self.port == to.port).then_some(1)
    }

    /// Whether a bind of `a` shares this address (`EADDRINUSE` between sockets that may not
    /// share one): the same port of one family, on the same IP or with either on every address.
    fn overlaps(self, a: SockAddr) -> bool {
        let any = self.ip.is_unspecified() || a.ip.is_unspecified();
        self == a || any && self.is_like(a) && self.port == a.port
    }
}

/// The most bytes a simulated file may grow to in a run.
pub(super) const MAX_FILE_BYTES: usize = 1 << 24;

/// A descriptor of the device; a `Value::Fd` indexes the run's `fds`.
#[derive(Clone)]
pub(super) enum Desc {
    /// `op_listen`: `op_accept` takes the connections queued for its address, up to its backlog.
    Listener(Listener),
    /// A UDP socket (`op_bind`): `op_recv_from` takes the datagrams that reached it.
    Udp(Udp),
    /// One end of a connection (`op_connect`): `op_recv` takes the bytes its peer sent.
    Conn(Conn),
    /// `op_openat` of a file: `op_read_at` and `op_write_at` read and write its bytes.
    File(OpenFile),
    /// A directory of the simulated tree, its node (R-Path), and whether it owes the error of a
    /// failed sync (`OpenFile::failed`).
    Dir {
        node: usize,
        failed: bool,
    },
    /// A directory of the host's file system, held open: what becomes of its name is nothing to it.
    HostDir(files::HeldDir),
    /// A simulated process (`op_spawn`), which no `Value::Fd` names: the next names it.
    Proc(Proc),
    /// The child descriptor of simulated process `.0`, or a pipe's end of it.
    Child(usize, child::Of),
    /// A process of the host's, which its close ends.
    HostChild(child::host::HostChild),
    HostPipe(child::host::HostPipe),
    /// `op_search_path`: what finds programs.
    Search(Programs),
    /// `op_signals`: `op_recv` answers the numbers of the signals that came.
    Signals(super::signals::Signals),
    Closed,
}

/// What `op_set_option` and `op_get_option` name (std/device.weir `OPTION_…`).
const NO_DELAY: i64 = 1;
const KEEP_ALIVE: i64 = 2;
const RECV_BUFFER: i64 = 3;
const SEND_BUFFER: i64 = 4;
const BROADCAST: i64 = 5;

/// Whether `v` is a value of option `opt` (rt_dev.h `weir_dev_option_ok`).
pub(super) fn option_ok(opt: i64, v: i64) -> bool {
    match opt {
        NO_DELAY | BROADCAST => v == 0 || v == 1,
        KEEP_ALIVE => (0..=i64::from(i16::MAX)).contains(&v),
        RECV_BUFFER | SEND_BUFFER => (1..=i64::from(i32::MAX)).contains(&v),
        _ => false,
    }
}

/// A socket's options in the order of their numbers, kept and answered with no effect. An accepted
/// connection has its listener's.
#[derive(Clone, Copy)]
pub(super) struct Options([i64; 5]);

impl Options {
    /// The bytes a socket's buffers are said to have until an option says otherwise.
    const BUFFER: i64 = 65536;

    fn new() -> Self {
        Options([0, 0, Options::BUFFER, Options::BUFFER, 0])
    }
}

impl Desc {
    /// Whether it is a search path or a program that one found, which refuse every op on the
    /// descriptor itself, as the kernel does those of `open`'s `O_PATH`.
    pub(super) fn is_opaque(&self) -> bool {
        match self {
            Desc::Search(_) => true,
            Desc::File(of) => !of.read && !of.write,
            _ => false,
        }
    }

    /// Why it, which is no socket, takes no op of one.
    pub(super) fn no_socket(&self) -> i64 {
        if self.is_opaque() { EBADF } else { ENOTSOCK }
    }

    /// The place of socket option `opt`: `EINVAL` for no option, `ENOTSOCK` for a file or
    /// directory, `EOPNOTSUPP` for an option this socket has not.
    pub(super) fn option(&mut self, opt: i64) -> Result<&mut i64, i64> {
        if !(NO_DELAY..=BROADCAST).contains(&opt) {
            return Err(EINVAL);
        }
        let has = match self {
            Desc::Listener(_) | Desc::Conn(_) => opt <= SEND_BUFFER,
            Desc::Udp(_) => opt >= RECV_BUFFER,
            other => return Err(other.no_socket()),
        };
        let options = match self {
            Desc::Listener(l) if has => &mut l.options,
            Desc::Conn(cn) if has => &mut cn.options,
            Desc::Udp(u) if has => &mut u.options,
            _ => return Err(EOPNOTSUPP),
        };
        Ok(&mut options.0[(opt - NO_DELAY) as usize])
    }
}

/// A socket descriptor's `label` is the label of the `Loopback` completion that made it (R-Device
/// clause 14), -1 for one no `Loopback` completion made; a connection's server half takes its
/// listener's until an `accept` hands it out. The socket ops (`listen`, `connect`, `accept`,
/// `recv`, `send`, `close` in device.rs) go through the records' own operations.
#[derive(Clone)]
pub(super) struct Listener {
    pub(super) addr: SockAddr,
    /// Whether it lets others that do too listen on its address (`SHARE_PORT`).
    shares: bool,
    /// How many connections reached it.
    reached: u64,
    pub(super) options: Options,
    state: Listen,
    pub(super) label: i64,
}

/// Whether a listener still listens (Linux's `TCP_LISTEN`), or a read shutdown stopped it.
#[derive(Clone)]
enum Listen {
    /// Queueing at most `backlog` connections, oldest first.
    On {
        backlog: i64,
        pending: VecDeque<usize>,
    },
    /// `op_shutdown` of its reading stopped it (Linux's `tcp_disconnect`): a connect is refused,
    /// an accept `EINVAL`, and its address is free to another listener (`SO_REUSEADDR`).
    Stopped,
}

impl Listener {
    /// A listener on `addr` queueing at most `backlog` connections, made with `label`.
    pub(super) fn new(addr: SockAddr, shares: bool, backlog: i64, label: i64) -> Self {
        Listener {
            addr,
            shares,
            reached: 0,
            options: Options::new(),
            state: Listen::On {
                backlog,
                pending: VecDeque::new(),
            },
            label,
        }
    }

    /// Whether a listener on `a` would share an address with this one (`EADDRINUSE`): a
    /// listening one whose address overlaps, unless both share theirs (`shares`).
    pub(super) fn overlaps(&self, a: SockAddr, shares: bool) -> bool {
        matches!(self.state, Listen::On { .. }) && !(self.shares && shares) && self.addr.overlaps(a)
    }

    /// How well a connect to `to` reaches this listener (`SockAddr::serves`), `None` for one that
    /// was stopped.
    fn serves(&self, to: SockAddr) -> Option<u8> {
        matches!(self.state, Listen::On { .. }).then(|| self.addr.serves(to))?
    }

    /// A connection's server half, descriptor `c`, waits to be accepted (`serves` said so).
    pub(super) fn queue(&mut self, c: usize) {
        if let Listen::On { pending, .. } = &mut self.state {
            pending.push_back(c);
            self.reached += 1;
        }
    }

    /// The connection that has waited longest, accepted; `EINVAL` once stopped.
    pub(super) fn accept(&mut self) -> Result<Option<usize>, i64> {
        match &mut self.state {
            Listen::On { pending, .. } => Ok(pending.pop_front()),
            Listen::Stopped => Err(EINVAL),
        }
    }

    /// Whether its queue holds `backlog` connections, so a connect is refused.
    fn full(&self) -> bool {
        match &self.state {
            Listen::On { backlog, pending } => pending.len() as i64 >= *backlog,
            Listen::Stopped => true,
        }
    }

    /// Whether an accept completes now: a connection waits, or it was stopped (`EINVAL`).
    fn accepts(&self) -> bool {
        match &self.state {
            Listen::On { pending, .. } => !pending.is_empty(),
            Listen::Stopped => true,
        }
    }

    /// What a poll finds of it (Linux's `inet_csk_listen_poll`; a stopped one is a closed socket).
    fn events(&self) -> i64 {
        match &self.state {
            Listen::On { pending, .. } if pending.is_empty() => 0,
            Listen::On { .. } => POLL_IN,
            Listen::Stopped => POLL_OUT | POLL_HUP,
        }
    }

    /// `op_shutdown`'s `how` on it (Linux's `inet_shutdown` of a listener): a write shutdown
    /// changes nothing, a read one stops it; `ENOTCONN` once stopped. The connections still
    /// waiting, which close with it, as at its close.
    pub(super) fn shut(&mut self, how: Shut) -> Result<VecDeque<usize>, i64> {
        match (&mut self.state, how) {
            (Listen::Stopped, _) => Err(ENOTCONN),
            (Listen::On { .. }, Shut::Write) => Ok(VecDeque::new()),
            (Listen::On { pending, .. }, Shut::Read | Shut::Both) => {
                let left = std::mem::take(pending);
                self.state = Listen::Stopped;
                Ok(left)
            }
        }
    }

    /// It closes: the connections still waiting, which close with it.
    pub(super) fn close(self) -> impl Iterator<Item = usize> {
        match self.state {
            Listen::On { pending, .. } => pending,
            Listen::Stopped => VecDeque::new(),
        }
        .into_iter()
    }
}

/// A socket of datagrams.
#[derive(Clone)]
pub(super) struct Udp {
    pub(super) addr: SockAddr,
    /// Whether it lets others that do too be bound to its address (`SHARE_PORT`).
    shares: bool,
    /// How many datagrams reached it.
    reached: u64,
    options: Options,
    /// The datagrams nobody received yet, each with its sender's address, the oldest first.
    inbox: VecDeque<(SockAddr, Vec<u8>)>,
    /// How many of them, the last, are held back: the next that comes goes before them.
    held: usize,
    pub(super) label: i64,
}

/// What becomes of a datagram on its way: it queues as ever, or a world misplaces it
/// (`slot_short_at`, R-Device clause 12).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Fate {
    Last,
    Lost,
    Twice,
    /// Held back: behind the next that comes (`Udp::held`).
    Held,
}

impl Fate {
    /// The one of a world's that `draw` stands for.
    pub(super) fn drawn(draw: i64) -> Fate {
        match draw.rem_euclid(3) {
            0 => Fate::Lost,
            1 => Fate::Twice,
            _ => Fate::Held,
        }
    }
}

impl Udp {
    pub(super) fn new(addr: SockAddr, shares: bool, label: i64) -> Self {
        Udp {
            addr,
            shares,
            reached: 0,
            options: Options::new(),
            inbox: VecDeque::new(),
            held: 0,
            label,
        }
    }

    /// Whether a bind of `a` takes its address (`EADDRINUSE`), as `Listener::overlaps`.
    pub(super) fn overlaps(&self, a: SockAddr, shares: bool) -> bool {
        !(self.shares && shares) && self.addr.overlaps(a)
    }

    /// The address a datagram of `len` bytes to `to` comes from, or why none may be sent: another
    /// family, more than a packet has room for, or a broadcast no option allowed.
    pub(super) fn sends(&self, to: SockAddr, len: usize) -> Result<SockAddr, i64> {
        let most = if to.ip.is_ipv4() { 65507 } else { 65527 };
        if !self.addr.is_like(to) {
            Err(EAFNOSUPPORT)
        } else if len > most {
            Err(EMSGSIZE)
        } else if to.ip == IpAddr::V4(Ipv4Addr::BROADCAST) && self.options.0[4] == 0 {
            Err(EACCES)
        } else {
            Ok(self.addr.reached())
        }
    }

    /// `bytes` from `from` reach it, misplaced as `fate` says; how many it keeps more.
    pub(super) fn push(&mut self, from: SockAddr, bytes: Vec<u8>, fate: Fate) -> usize {
        if matches!(fate, Fate::Lost) {
            return 0;
        }
        self.reached += 1;
        let n = bytes.len();
        if fate == Fate::Held {
            self.inbox.push_back((from, bytes));
            self.held += 1;
            return n;
        }
        // What was held back joins the queue right behind it.
        let at = self.inbox.len() - self.held;
        self.held = 0;
        let twice = (fate == Fate::Twice).then(|| bytes.clone());
        self.inbox.insert(at, (from, bytes));
        match twice {
            Some(again) => {
                self.inbox.insert(at + 1, (from, again));
                2 * n
            }
            None => n,
        }
    }

    /// Whether datagrams are there and each of them is held back.
    pub(super) fn only_held(&self) -> bool {
        self.held > 0 && self.held == self.inbox.len()
    }

    /// The oldest datagram and its sender, received.
    pub(super) fn take(&mut self) -> Option<(SockAddr, Vec<u8>)> {
        let oldest = self.inbox.pop_front();
        self.held = self.held.min(self.inbox.len());
        oldest
    }

    /// The bytes nobody received.
    pub(super) fn unread(&self) -> usize {
        self.inbox.iter().map(|(_, b)| b.len()).sum()
    }
}

/// Which end of its connection a half is: the connect's own, bound to a port of its own without
/// `SO_REUSEADDR` (rt_dev.c's client socket), or one a listener accepted, which shares its
/// listener's address as the listener's `SO_REUSEADDR` lets it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Side {
    Connected,
    Accepted,
}

/// What its peer did to the bytes it sends this end.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Incoming {
    /// It may still send.
    Open,
    /// It shut its writing down (`op_shutdown`): once the inbox is drained this end reads end of
    /// file, while its own sends still go through.
    Done,
    /// It closed: once the inbox is drained this end reads end of file, and a send is `EPIPE`.
    Gone,
}

/// A connection as one end sees it (Linux's TCP states, as the loopback network shows them).
#[derive(Clone, Copy)]
enum Link {
    /// Up: whether this end shut its reading and its writing down, and what its peer did. A read
    /// shutdown answers end of file past the inbox but keeps what arrives later; with its
    /// writing shut too, bytes arriving reset the connection (Linux's `tcp_rcv_state_process`).
    Up {
        shut_read: bool,
        shut_write: bool,
        incoming: Incoming,
    },
    /// This end refused bytes with both directions shut and reset the connection: its next
    /// receive past the inbox answers `ECONNRESET`, then it is `Reset`.
    Refused,
    /// Reset: a receive reads the inbox then end of file, a send is `EPIPE`, and the connection
    /// has no peer and no shutdown left (`ENOTCONN`).
    Reset,
}

#[derive(Clone)]
pub(super) struct Conn {
    pub(super) peer: usize,
    inbox: VecDeque<u8>,
    link: Link,
    side: Side,
    pub(super) options: Options,
    pub(super) label: i64,
    /// Its own address and its peer's (`op_sockname`).
    pub(super) local: SockAddr,
    remote: SockAddr,
}

impl Conn {
    /// One half of a connection, whose other half is descriptor `peer`, made with `label`, at
    /// address `local` facing `remote`, the connect's own end or an accepted one (`side`).
    pub(super) fn new(
        peer: usize,
        label: i64,
        local: SockAddr,
        remote: SockAddr,
        side: Side,
    ) -> Self {
        Conn {
            peer,
            inbox: VecDeque::new(),
            link: Link::Up {
                shut_read: false,
                shut_write: false,
                incoming: Incoming::Open,
            },
            side,
            options: Options::new(),
            label,
            local,
            remote,
        }
    }

    /// Whether an explicit listen on `a` collides with this end (`EADDRINUSE`): the connect's own
    /// end holds its port without `SO_REUSEADDR`; an accepted end shares its listener's.
    pub(super) fn holds(&self, a: SockAddr) -> bool {
        self.side == Side::Connected && self.local.overlaps(a)
    }

    /// The bytes its peer sent that it has not read.
    pub(super) fn unread(&self) -> usize {
        self.inbox.len()
    }

    /// Whether a read past its inbox answers at once rather than waiting: end of file once its
    /// peer closed or shut its writing down, or it shut its reading down; or the reset.
    pub(super) fn at_eof(&self) -> bool {
        match self.link {
            Link::Up {
                shut_read,
                incoming,
                ..
            } => shut_read || incoming != Incoming::Open,
            Link::Refused | Link::Reset => true,
        }
    }

    /// Whether a send goes through: neither its peer closed nor its own writing was shut down,
    /// nor the connection reset.
    pub(super) fn sends(&self) -> bool {
        match self.link {
            Link::Up {
                shut_write,
                incoming,
                ..
            } => !shut_write && incoming != Incoming::Gone,
            Link::Refused | Link::Reset => false,
        }
    }

    /// Whether the connection is over for this end (Linux's `TCP_CLOSE`): both directions
    /// ended, its own writing shut and its peer's shut or closed, or it was reset.
    fn over(&self) -> bool {
        match self.link {
            Link::Up {
                shut_write,
                incoming,
                ..
            } => shut_write && incoming != Incoming::Open,
            Link::Refused | Link::Reset => true,
        }
    }

    /// What a poll finds of it (Linux's `tcp_poll`): input once a receive answers, output always,
    /// since nothing here is ever full, a hang-up once both directions ended, and the error of a
    /// reset until a receive takes it.
    fn events(&self) -> i64 {
        let input = self.unread() > 0 || self.at_eof();
        let ended = match self.link {
            Link::Up {
                shut_read,
                shut_write,
                incoming,
            } => shut_write && (shut_read || incoming != Incoming::Open),
            Link::Refused | Link::Reset => true,
        };
        let error = matches!(self.link, Link::Refused);
        [(input, POLL_IN), (ended, POLL_HUP), (error, POLL_ERR)]
            .iter()
            .filter(|(has, _)| *has)
            .fold(POLL_OUT, |all, (_, event)| all | event)
    }

    /// Its peer's address; `ENOTCONN` once the connection is over.
    pub(super) fn remote(&self) -> Result<SockAddr, i64> {
        if self.over() {
            Err(ENOTCONN)
        } else {
            Ok(self.remote)
        }
    }

    /// The first `n` unread bytes, read.
    pub(super) fn take(&mut self, n: usize) -> Vec<u8> {
        self.inbox.drain(..n).collect()
    }

    /// The error a receive past its drained inbox answers once: `ECONNRESET` for the end that
    /// reset the connection.
    pub(super) fn report(&mut self) -> Option<i64> {
        match self.link {
            Link::Refused if self.inbox.is_empty() => {
                self.link = Link::Reset;
                Some(ECONNRESET)
            }
            Link::Up { .. } | Link::Refused | Link::Reset => None,
        }
    }

    /// Its peer sent `bytes`; whether it kept them. With both its directions shut, bytes reset
    /// the connection instead, which its peer then sees (`reset`).
    pub(super) fn push(&mut self, bytes: &[u8]) -> bool {
        match self.link {
            _ if bytes.is_empty() => true,
            Link::Up {
                shut_read: true,
                shut_write: true,
                ..
            } => {
                self.link = Link::Refused;
                false
            }
            Link::Up { .. } => {
                self.inbox.extend(bytes);
                true
            }
            Link::Refused | Link::Reset => false,
        }
    }

    /// Its peer reset the connection.
    pub(super) fn reset(&mut self) {
        self.link = Link::Reset;
    }

    /// An `accept` hands it out: one a `Loopback` completion made (`label`) gives it that
    /// completion's label, any other leaves it its listener's.
    pub(super) fn handed_out(&mut self, label: Option<i64>) {
        if let Some(l) = label {
            self.label = l;
        }
    }

    /// Its peer closed: once its inbox is drained, it reads end of file.
    pub(super) fn peer_gone(&mut self) {
        if let Link::Up { incoming, .. } = &mut self.link {
            *incoming = Incoming::Gone;
        }
    }

    /// `op_shutdown`'s `how` on it; whether its writing went down, which its peer then reads as
    /// end of file (`peer_shut`). `ENOTCONN` once the connection is over.
    pub(super) fn shut(&mut self, how: Shut) -> Result<bool, i64> {
        if self.over() {
            return Err(ENOTCONN);
        }
        let (read, write) = match how {
            Shut::Read => (true, false),
            Shut::Write => (false, true),
            Shut::Both => (true, true),
        };
        if let Link::Up {
            shut_read,
            shut_write,
            ..
        } = &mut self.link
        {
            *shut_read |= read;
            *shut_write |= write;
        }
        Ok(write)
    }

    /// Its peer shut its writing down.
    pub(super) fn peer_shut(&mut self) {
        if let Link::Up { incoming, .. } = &mut self.link
            && *incoming == Incoming::Open
        {
            *incoming = Incoming::Done;
        }
    }

    /// It closes: its peer, and the bytes it had not read, freed.
    pub(super) fn close(self) -> (usize, usize) {
        (self.peer, self.inbox.len())
    }
}

/// What `op_shutdown` shuts down of a connection (`how` 0, 1, 2; Rust's `net::Shutdown`).
#[derive(Clone, Copy)]
pub(super) enum Shut {
    Read,
    Write,
    Both,
}

impl Shut {
    /// `how` read as `shutdown(2)` reads it; another value is `EINVAL`.
    pub(super) fn of(how: i128) -> Result<Shut, i64> {
        match how {
            0 => Ok(Shut::Read),
            1 => Ok(Shut::Write),
            2 => Ok(Shut::Both),
            _ => Err(EINVAL),
        }
    }
}

/// A device op in flight, as `slot_submit` queued it. `cancel` is a request that a `once`
/// op's `device-cancel` choice may grant. A `loopback` entry is the simulated network's
/// (submitted with the root's `Loopback`): it delivers full counts, as `weir run` does. `due` is
/// a timer's deadline, the device clock at its submit plus its delay (§4 *Device clock*); a wait's
/// is its `ask`'s.
#[derive(Clone)]
pub(super) struct InFlight<'p> {
    pub(super) slot: usize,
    pub(super) k: Id,
    pub(super) op: DeviceOp,
    pub(super) ask: Ask,
    pub(super) args: Vec<Value<'p>>,
    pub(super) strand: usize,
    pub(super) once: bool,
    pub(super) cancel: bool,
    pub(super) loopback: bool,
    pub(super) due: Option<i64>,
}

/// How `complete_inflight` completes an entry: as the device chooses (the `device-fault` and,
/// off the loopback network, `device-short` choices), or as the program names it on the
/// loopback network (R-Device clause 12): `Fail(e)`, `slot_fail_at`'s errno for a faultable op;
/// `Short(r)`, `slot_short_at`'s draw for a byte op; `End(e)`, `slot_end_at`'s errno for a wait
/// with a deadline, which then moves nothing.
#[derive(Clone, Copy)]
pub(super) enum Finish {
    Device,
    Fail(i64),
    Short(i64),
    End(i64),
}

/// A file a descriptor opened, of the simulated tree or the host's, and the access it was
/// opened for.
pub(super) enum FileRef {
    Sim(usize),
    Host(std::fs::File),
}

/// A host file is reached only by a run with real effects (`Host::overlay` `None`), which no
/// exploration checkpoints (`explore_on`).
impl Clone for FileRef {
    fn clone(&self) -> Self {
        match self {
            FileRef::Sim(n) => FileRef::Sim(*n),
            FileRef::Host(_) => unreachable!("a checkpointed run reaches no host file"),
        }
    }
}

/// The lock an open file description holds of its file (`op_lock`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Lock {
    None,
    Shared,
    Exclusive,
}

impl Lock {
    /// Whether two descriptions may hold the two at once.
    pub(super) fn beside(self, other: Lock) -> bool {
        self == Lock::None || other == Lock::None || self == other && self == Lock::Shared
    }
}

/// An open file description (`op_openat`): its file, the access it was opened for, and its
/// sync state, which the file ops (files.rs, files/disk.rs) read and set.
#[derive(Clone)]
pub(super) struct OpenFile {
    pub(super) file: FileRef,
    pub(super) read: bool,
    pub(super) write: bool,
    /// Each write through it goes at the file's end.
    pub(super) append: bool,
    /// Its close brings nothing to the device (`op_openat`'s `UNSYNCED`).
    pub(super) unsynced: bool,
    /// Its lock of a simulated file; the host keeps a host file's.
    pub(super) lock: Lock,
    /// A write through it completed since its last successful sync: what its close brings to
    /// the device first (decision 4508).
    pub(super) dirty: bool,
    /// It owes the error of a failed sync of its file, which its next sync reports: set for
    /// every description open at the failure, and at an open while no description has reported
    /// it yet, as Linux's errseq keeps a sample in each open file description (`f_wb_err`).
    pub(super) failed: bool,
    /// A `MAP` open's snapshot (R-Path clause 6): a byte array of the file's bytes at the
    /// open, which `map_bytes` views and its close ends.
    pub(super) snapshot: Option<Id>,
}

/// Where a search path finds its programs.
#[derive(Clone)]
pub(super) enum Programs {
    /// In the host's directories that `PATH` names.
    Host(std::sync::Arc<Vec<std::fs::File>>),
    /// In `bin` of this directory of the simulated tree.
    Sim(usize),
}

impl OpenFile {
    /// Program `file`, open to be run and for nothing else.
    pub(super) fn to_run(file: FileRef) -> OpenFile {
        OpenFile {
            file,
            read: false,
            write: false,
            append: false,
            unsynced: false,
            lock: Lock::None,
            dirty: false,
            failed: false,
            snapshot: None,
        }
    }

    /// Whether its close first brings what was written through it to the device.
    pub(super) fn owes_sync(&self) -> bool {
        self.dirty && !self.unsynced
    }
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// The open listener a connect to `to` (`SockAddr::reached`) reaches, if any, and whether its
    /// backlog is full. Of those that serve it best, more than one where they share the port, it is
    /// the one the fewest reached, the oldest of equals; the kernel spreads connections over them
    /// by a hash.
    pub(super) fn listener_serving(&self, to: SockAddr) -> Option<(usize, bool)> {
        (self.fds.iter().enumerate())
            .filter_map(|(i, d)| match d {
                Desc::Listener(l) => Some((l.serves(to)?, l, i)),
                _ => None,
            })
            .min_by_key(|(serves, l, _)| (std::cmp::Reverse(*serves), l.reached))
            .map(|(_, l, i)| (i, l.full()))
    }

    /// The UDP socket a datagram to `to` (`SockAddr::reached`) reaches, as `listener_serving`.
    pub(super) fn udp_serving(&self, to: SockAddr) -> Option<usize> {
        (self.fds.iter().enumerate())
            .filter_map(|(i, d)| match d {
                Desc::Udp(u) => Some((u.addr.serves(to)?, u.reached, i)),
                _ => None,
            })
            .min_by_key(|(serves, reached, _)| (std::cmp::Reverse(*serves), *reached))
            .map(|(.., i)| i)
    }

    /// The lowest port from `EPHEMERAL_PORT` no listener and no connection holds, or with `udp`
    /// no UDP socket: what a listen or a bind on port 0 binds and a connect's own end takes
    /// (systems.md §27.7), deterministic.
    pub(super) fn free_port(&self, udp: bool) -> Option<u16> {
        let used: std::collections::BTreeSet<u16> = (self.fds.iter())
            .filter_map(|d| match d {
                Desc::Listener(l) if !udp => Some(l.addr.port),
                Desc::Conn(cn) if !udp => Some(cn.local.port),
                Desc::Udp(u) if udp => Some(u.addr.port),
                _ => None,
            })
            .collect();
        (EPHEMERAL_PORT..=u16::MAX).find(|p| !used.contains(p))
    }

    /// The open descriptor an `&Fd` or owned `Fd` operand names.
    pub(super) fn fd_of(&self, v: &Value<'p>) -> R<usize> {
        let v = match v {
            Value::Ref(p, _) => self.peek(p)?,
            v => v.clone(),
        };
        match v {
            Value::Fd(f) if !matches!(self.fds[f], Desc::Closed) => Ok(f),
            v => ill(format!("{} is not an open descriptor", self.show(&v))),
        }
    }

    /// The connection half `c` names, `None` for any other descriptor.
    pub(super) fn conn(&self, c: usize) -> Option<&Conn> {
        match &self.fds[c] {
            Desc::Conn(cn) => Some(cn),
            _ => None,
        }
    }

    /// What `op` on `args` waits for.
    pub(super) fn ask(&self, op: DeviceOp, args: &[Value<'p>]) -> R<Ask> {
        let int = |v: Option<&Value<'p>>| match v {
            Some(&Value::Int(n)) => Ok(n),
            _ => ill(format!("`{}` takes an `Int`", op.name())),
        };
        let until = match op.kind() {
            // The last operand (R-Device clause 10), the `Int` maximum for none.
            DeviceKind::Socket | DeviceKind::Wait => {
                Some(int(args.last())?).filter(|&u| u != i64::MAX)
            }
            // A look-up of a name is nobody's wait on the simulated device, and has one all the same.
            DeviceKind::Prompt if op == DeviceOp::Resolve => {
                Some(int(args.last())?).filter(|&u| u != i64::MAX)
            }
            DeviceKind::Timer
            | DeviceKind::Parked
            | DeviceKind::FileAccess
            | DeviceKind::Prompt
            | DeviceKind::AtCall => None,
        };
        let fd = self.fd_arg(args);
        Ok(Ask {
            op,
            fd,
            child: matches!(op, DeviceOp::Recv | DeviceOp::Poll)
                && fd.is_some_and(|f| matches!(self.fds[f], Desc::Child(..))),
            mask: match (op, args) {
                (DeviceOp::Poll, _) => int(args.get(1))?,
                (DeviceOp::RecvFrom, [_, _, from, _]) => self.span_arg(from)?.3 as i64,
                _ => 0,
            },
            // The clock starts at 0: an instant before it has passed as that has.
            until: until.map(|u| u.max(0)),
        })
    }

    /// Whether the op of `ask` completes now, its deadline aside: an `accept` needs a queued
    /// connection or a stopped listener, a `recv` bytes or a closed peer, a `recv_from` a datagram, a `poll` an event it
    /// asks for. Every other op completes at once, and so does one the device refuses.
    pub(super) fn enabled_on(&self, ask: Ask) -> bool {
        match (ask.op, ask.fd.map(|f| &self.fds[f])) {
            (
                DeviceOp::Recv | DeviceOp::Send | DeviceOp::Poll,
                Some(Desc::Child(..) | Desc::HostChild(_) | Desc::HostPipe(_) | Desc::Signals(_)),
            ) => self.child_enabled(ask),
            (DeviceOp::Accept, Some(Desc::Listener(l))) => l.accepts(),
            (DeviceOp::Recv, Some(Desc::Conn(cn))) => cn.unread() > 0 || cn.at_eof(),
            (DeviceOp::RecvFrom, Some(Desc::Udp(u))) => {
                ask.mask < AddrField::LEN_V6 as i64 || !u.inbox.is_empty()
            }
            (DeviceOp::Poll, Some(d)) => !poll_mask_ok(ask.mask) || polled(d, ask.mask) != 0,
            // A sleep on the calling thread, until its deadline (`Ask::sleep`).
            (DeviceOp::Timeout, None) => ask.until.is_none(),
            _ => true,
        }
    }

    /// Whether `ask` is of a UDP socket's datagrams alone and all it has are held back.
    pub(super) fn only_held(&self, ask: Ask) -> bool {
        let reads = match ask.op {
            DeviceOp::RecvFrom => ask.mask >= AddrField::LEN_V6 as i64,
            _ => ask.mask == POLL_IN,
        };
        reads && matches!(ask.fd.map(|f| &self.fds[f]), Some(Desc::Udp(u)) if u.only_held())
    }

    /// The descriptor an `&Fd` or owned `Fd` first operand names, if it has one.
    pub(super) fn fd_arg(&self, args: &[Value<'p>]) -> Option<usize> {
        match args.first()? {
            v @ (Value::Ref(..) | Value::Fd(_)) => self.fd_of(v).ok(),
            _ => None,
        }
    }
}

impl Ask {
    /// What a sleep on the calling thread until `until` waits for: that alone.
    pub(super) fn sleep(until: i64) -> Ask {
        Ask {
            op: DeviceOp::Timeout,
            fd: None,
            child: false,
            mask: 0,
            until: Some(until),
        }
    }
}

/// Whether a poll may ask for the events `mask`.
pub(super) fn poll_mask_ok(mask: i64) -> bool {
    mask != 0 && mask & !(POLL_IN | POLL_OUT) == 0
}

/// Which of the events `mask` descriptor `d` has now, or an error or a hang-up, which a poll
/// answers unasked. A file or a directory is always ready, as to `poll(2)`.
pub(super) fn polled(d: &Desc, mask: i64) -> i64 {
    let has = match d {
        Desc::Listener(l) => l.events(),
        Desc::Conn(cn) => cn.events(),
        Desc::Udp(u) if u.inbox.is_empty() => POLL_OUT,
        Desc::Udp(_) => POLL_IN | POLL_OUT,
        Desc::File(_) | Desc::Dir { .. } | Desc::HostDir(_) | Desc::Closed => POLL_IN | POLL_OUT,
        // What `M::child_polled` answers.
        Desc::Child(..)
        | Desc::Proc(_)
        | Desc::HostChild(_)
        | Desc::HostPipe(_)
        | Desc::Signals(_) => 0,
        // At once: a poll of it is refused (`M::refuses`).
        Desc::Search(_) => POLL_IN | POLL_OUT,
    };
    has & (mask | POLL_ERR | POLL_HUP)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A listener's queue holds at most its backlog: full at it, a connect is refused
    /// (`listener_serving`); an accept makes room, and a close hands back the connections still
    /// waiting, which close with it (`close_fd`). A read shutdown hands them back too and stops
    /// it: it serves no connect, an accept is `EINVAL` at once, a second shutdown `ENOTCONN`. No
    /// corpus case fills a backlog or closes a listener with a connection waiting.
    #[test]
    fn a_listener_is_full_at_its_backlog() {
        let addr = SockAddr::of(&[4, 0, 0x90, 0x1f, 127, 0, 0, 1]).expect("a record");
        let mut l = Listener::new(addr, false, 2, -1);
        assert!(!l.full() && !l.accepts());
        l.queue(3);
        assert!(!l.full() && l.accepts());
        l.queue(5);
        assert!(l.full());
        assert_eq!(l.accept(), Ok(Some(3)));
        assert!(!l.full() && l.accepts());
        l.queue(7);
        let mut m = l.clone();
        assert_eq!(l.close().collect::<Vec<_>>(), [5, 7]);
        assert_eq!(m.shut(Shut::Write).map(Vec::from), Ok(vec![]));
        assert_eq!(m.shut(Shut::Read).map(Vec::from), Ok(vec![5, 7]));
        assert!(m.serves(addr).is_none() && !m.overlaps(addr, false) && m.accepts());
        assert_eq!(m.accept(), Err(EINVAL));
        assert_eq!(m.shut(Shut::Write).map(Vec::from), Err(ENOTCONN));
    }
}
