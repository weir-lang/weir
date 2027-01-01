//! Children (systems.md §28.1): a program of the simulated tree is a script this file plays, one of
//! the host's a process of the host's (`host`).
//!
//! A simulated child runs ahead of the device's clock: what it does is a function of its script,
//! its input and the signals it gets, so each output is kept with the instant it was written at and
//! the clock alone says what is there. A signal that ends it takes back what it had not done yet.

use std::collections::VecDeque;

use super::desc::{Ask, Desc, EINVAL, ENOSYS, EPIPE, FileRef, OpenFile, Programs, poll_mask_ok};
use super::files::DirRef;
use super::sched::SimState;
use super::*;

pub(super) mod host;

const ESRCH: i64 = 3;
const ENOEXEC: i64 = 8;
pub(super) const EACCES: i64 = 13;

const SIGKILL: i64 = 9;
const SIGTERM: i64 = 15;

/// The length of a child's last record, and the least room a receive of one has.
pub(super) const RECORD: usize = 3;

/// The most bytes one `fill` step writes, as a simulated file's.
const MOST: usize = super::desc::MAX_FILE_BYTES;

/// What a stream of a child is (`std::device`'s `STREAM_…`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Stream {
    Inherit,
    Null,
    Pipe,
    /// The input's: the record's last bytes.
    Bytes,
    /// The errors': what the output is.
    Output,
}

/// `op_spawn`'s record.
pub(super) struct Spec {
    /// It leads a process group of its own.
    pub(super) group: bool,
    pub(super) streams: [Stream; 3],
    pub(super) args: Vec<Vec<u8>>,
    pub(super) vars: Vec<Vec<u8>>,
    pub(super) input: Vec<u8>,
}

impl Spec {
    fn of(b: &[u8]) -> Result<Spec, i64> {
        let (head, mut rest) = b.split_first_chunk::<12>().ok_or(EINVAL)?;
        let [flags @ (0 | 1), i, o, e, counts @ ..] = *head else {
            return Err(EINVAL);
        };
        let stream = |of: usize, b: u8| match (of, b) {
            (_, 0) => Ok(Stream::Inherit),
            (_, 1) => Ok(Stream::Null),
            (_, 2) => Ok(Stream::Pipe),
            (0, 3) => Ok(Stream::Bytes),
            (2, 4) => Ok(Stream::Output),
            _ => Err(EINVAL),
        };
        let streams = [stream(0, i)?, stream(1, o)?, stream(2, e)?];
        let [a0, a1, a2, a3, v @ ..] = counts;
        let mut strings = |n: u32| {
            (0..n)
                .map(|_| {
                    let end = rest.iter().position(|&b| b == 0).ok_or(EINVAL)?;
                    let s = rest[..end].to_vec();
                    rest = &rest[end + 1..];
                    Ok(s)
                })
                .collect::<Result<Vec<_>, i64>>()
        };
        let args = strings(u32::from_le_bytes([a0, a1, a2, a3]))?;
        let vars = strings(u32::from_le_bytes(v))?;
        if args.is_empty() || (streams[0] != Stream::Bytes && !rest.is_empty()) {
            return Err(EINVAL);
        }
        Ok(Spec {
            group: flags == 1,
            streams,
            args,
            vars,
            input: rest.to_vec(),
        })
    }
}

/// A step of a simulated program.
#[derive(Clone)]
enum Step {
    /// Writes to its output (0) or its errors (1), 0 too where those go there.
    Write(usize, Vec<u8>),
    /// Copies its input to its output, to the input's end.
    Cat,
    Sleep(i64),
    /// From here on `SIGTERM` does nothing.
    Trap,
    Hang,
    /// Starts a process that writes nothing, keeps both outputs open and outlives it.
    Leave,
    /// Ends it, by a status as its record has it.
    End(i64),
}

/// The steps of the program whose file holds `file`, run as `spec` says; `ENOEXEC` for a file that
/// is no script or has a line that is no step.
fn script(file: &[u8], spec: &Spec) -> Result<Vec<Step>, i64> {
    let text = file.strip_prefix(b"#!sim\n").ok_or(ENOEXEC)?;
    let listed = |all: &[Vec<u8>]| {
        let lines = all.iter().flat_map(|s| s.iter().chain(b"\n"));
        lines.copied().collect::<Vec<u8>>()
    };
    let number = |b: &[u8], most: i64| {
        (std::str::from_utf8(b).ok())
            .and_then(|s| s.parse::<i64>().ok())
            .filter(|n| (0..=most).contains(n))
            .ok_or(ENOEXEC)
    };
    let errors = usize::from(spec.streams[2] != Stream::Output);
    let mut steps = Vec::new();
    for line in text.split(|&b| b == b'\n').filter(|l| !l.is_empty()) {
        let (word, of) = match line.iter().position(|&b| b == b' ') {
            Some(i) => (&line[..i], &line[i + 1..]),
            None => (line, &line[line.len()..]),
        };
        let said = || [of, b"\n"].concat();
        steps.push(match (word, of) {
            (b"out", _) => Step::Write(0, said()),
            (b"err", _) => Step::Write(errors, said()),
            (b"fill", [b'o', b'u', b't', b' ', n @ ..]) => {
                Step::Write(0, vec![b'x'; number(n, MOST as i64)? as usize])
            }
            (b"fill", [b'e', b'r', b'r', b' ', n @ ..]) => {
                Step::Write(errors, vec![b'x'; number(n, MOST as i64)? as usize])
            }
            (b"args", b"") => Step::Write(0, listed(&spec.args)),
            (b"env", b"") => Step::Write(0, listed(&spec.vars)),
            (b"cat", b"") => Step::Cat,
            (b"sleep", n) => Step::Sleep(number(n, i64::MAX)?),
            (b"trap", b"") => Step::Trap,
            (b"hang", b"") => Step::Hang,
            (b"leave", b"") => Step::Leave,
            (b"exit", n) => Step::End(number(n, 255)?),
            (b"kill", n) => Step::End(256 + number(n, 64)?.max(1)),
            _ => return Err(ENOEXEC),
        });
    }
    steps.push(Step::End(0));
    Ok(steps)
}

/// What one of its outputs holds: what was written, each with its instant, in order.
#[derive(Clone, Default)]
struct Written(VecDeque<(i64, VecDeque<u8>)>);

impl Written {
    /// When there is something to read.
    fn from(&self) -> Option<i64> {
        self.0.front().map(|w| w.0)
    }

    /// How many of `most` bytes are there at `now`.
    fn len(&self, now: i64, most: usize) -> usize {
        let mut n = 0;
        for (at, b) in &self.0 {
            if *at > now || n >= most {
                break;
            }
            n += b.len();
        }
        n.min(most)
    }

    /// The first `n` bytes, which are there.
    fn take(&mut self, mut n: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(n);
        while n > 0
            && let Some((_, b)) = self.0.front_mut()
        {
            let k = n.min(b.len());
            out.extend(b.drain(..k));
            n -= k;
            if b.is_empty() {
                self.0.pop_front();
            }
        }
        out
    }
}

/// A simulated process.
#[derive(Clone)]
pub(super) struct Proc {
    steps: VecDeque<Step>,
    /// When its next step runs, or the last ran.
    at: i64,
    out: [Written; 2],
    /// Which of its streams are pipes whose end the child descriptor still has.
    held: [bool; 3],
    /// Which outputs are pipes that this side still has an end of.
    read: [bool; 2],
    input: Vec<u8>,
    /// Nobody can write to its input any more.
    fed: bool,
    trapped: Option<i64>,
    left: Option<i64>,
    /// When it ended and its status, which a signal may bring forward.
    end: Option<(i64, i64)>,
    group: bool,
    /// Which output a receive reads first next.
    turn: usize,
}

impl Proc {
    fn new(steps: Vec<Step>, spec: Spec, now: i64) -> Proc {
        let pipe = |i: usize| spec.streams[i] == Stream::Pipe;
        let mut p = Proc {
            steps: steps.into(),
            at: now,
            out: Default::default(),
            held: [pipe(0), pipe(1), pipe(2)],
            read: [pipe(1), pipe(2)],
            input: spec.input,
            fed: !pipe(0),
            trapped: None,
            left: None,
            end: None,
            group: spec.group,
            turn: 0,
        };
        p.run();
        p
    }

    /// Runs it as far as its input lets it.
    fn run(&mut self) {
        while self.end.is_none()
            && let Some(step) = self.steps.front()
        {
            match step {
                Step::Hang => return,
                Step::Cat => {
                    let b = std::mem::take(&mut self.input);
                    self.write(0, b);
                    if !self.fed {
                        return;
                    }
                }
                Step::Write(k, b) => {
                    let (k, b) = (*k, b.clone());
                    self.write(k, b);
                }
                Step::Sleep(d) => self.at = self.at.saturating_add(*d),
                Step::Trap => self.trapped = self.trapped.or(Some(self.at)),
                Step::Leave => self.left = self.left.or(Some(self.at)),
                Step::End(status) => self.end = Some((self.at, *status)),
            }
            self.steps.pop_front();
        }
    }

    /// An output that nobody reads is written nowhere.
    fn write(&mut self, k: usize, b: Vec<u8>) {
        if self.read[k] && !b.is_empty() {
            self.out[k].0.push_back((self.at, b.into()));
        }
    }

    /// Bytes for its input came at `now`, or its end did (`None`).
    fn feed(&mut self, b: Option<&[u8]>, now: i64) {
        match b {
            Some(b) => self.input.extend(b),
            None => self.fed = true,
        }
        // Only a read of it waits.
        if matches!(self.steps.front(), Some(Step::Cat)) {
            self.at = self.at.max(now);
            self.run();
        }
    }

    fn ended(&self, now: i64) -> Option<i64> {
        self.end.filter(|e| e.0 <= now).map(|e| e.1)
    }

    /// The signal ends it at `now`, or does nothing. What it had not done by then it does not do.
    fn signal(&mut self, sig: i64, now: i64) {
        // SIGCHLD, SIGCONT, the stops, SIGURG and SIGWINCH.
        let ends = match sig {
            SIGTERM => self.trapped.is_none_or(|t| t > now),
            17..=23 | 28 => false,
            _ => true,
        };
        if !ends || self.ended(now).is_some() {
            return;
        }
        for w in &mut self.out {
            w.0.retain(|(at, _)| *at <= now);
        }
        self.left = self.left.filter(|&t| t <= now);
        self.end = Some((now, 256 + sig));
    }

    /// The output that the next record is of, at `now`.
    fn next(&self, now: i64) -> Option<usize> {
        [self.turn, 1 - self.turn]
            .into_iter()
            .find(|&k| self.held[k + 1] && self.out[k].from().is_some_and(|t| t <= now))
    }

    /// When there is a record of it, asked at `now`: what it wrote to a pipe nobody took, or its
    /// end. One that runs is late from `until` on, whatever it wrote.
    fn comes(&self, now: i64, until: Option<i64>) -> Option<i64> {
        ([0, 1].into_iter())
            .filter(|&k| self.held[k + 1])
            .filter_map(|k| self.out[k].from())
            .filter(|&t| until.is_none_or(|u| t < u && now < u))
            .chain(self.end.map(|e| e.0))
            .min()
    }

    /// When a receive from the pipe of output `k` is answered.
    fn pipe_comes(&self, k: usize) -> Option<i64> {
        let end = (self.end.filter(|_| self.left.is_none())).map(|e| e.0);
        self.out[k].from().or(end)
    }
}

/// A descriptor of a simulated child: itself, or a pipe's end that `op_child_pipe` handed out.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Of {
    Whole,
    Pipe(usize),
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// The simulated process that descriptor `f` is of, and which part.
    fn proc(&self, f: usize) -> Option<(&Proc, Of)> {
        let Desc::Child(p, of) = &self.fds[f] else {
            return None;
        };
        match &self.fds[*p] {
            Desc::Proc(p) => Some((p, *of)),
            _ => None,
        }
    }

    fn proc_mut(&mut self, f: usize) -> Option<(&mut Proc, Of)> {
        let Desc::Child(p, of) = self.fds[f] else {
            return None;
        };
        match &mut self.fds[p] {
            Desc::Proc(p) => Some((p, of)),
            _ => None,
        }
    }

    /// When the receive or the poll of a simulated child that `ask` is of can complete, where the
    /// child brings that about by itself: the instant of its next output, or of its end. `None` for
    /// any other op.
    pub(super) fn comes(&self, ask: Ask) -> Option<i64> {
        let input = match ask.op {
            DeviceOp::Recv => true,
            DeviceOp::Poll => poll_mask_ok(ask.mask) && ask.mask & 1 != 0,
            _ => false,
        };
        let (p, of) = self.proc(ask.fd.filter(|_| input)?)?;
        match of {
            Of::Whole => {
                let until = ask.until.filter(|_| ask.op == DeviceOp::Recv);
                p.comes(self.device_clock[0], until)
            }
            Of::Pipe(0) => None,
            Of::Pipe(i) => p.pipe_comes(i - 1),
        }
    }

    /// The instant at which the wait of `ask` ends if nothing happens before: its deadline, or
    /// what a simulated child it is of does next (`comes`).
    pub(super) fn ends_at(&self, ask: Ask) -> Option<i64> {
        match (ask.until, self.comes(ask)) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        }
    }

    /// Whether the op of `ask` completes now (`enabled_on`), one on a descriptor of a child's.
    pub(super) fn child_enabled(&self, ask: Ask) -> bool {
        let events = match ask.op {
            DeviceOp::Recv => 1,
            DeviceOp::Send => 4,
            _ if poll_mask_ok(ask.mask) => ask.mask,
            _ => return true,
        };
        let late = ask.op == DeviceOp::Recv && ask.until.is_some_and(|u| u <= self.device_clock[0]);
        let polled = match ask.fd.map(|f| &self.fds[f]) {
            // One that runs is late, whatever it wrote.
            Some(Desc::HostChild(c)) if late && !c.is_over() => Some(0),
            Some(Desc::Child(_, Of::Whole)) if late => Some(i64::from(
                self.comes(ask).is_some_and(|t| t <= self.device_clock[0]),
            )),
            _ => ask.fd.and_then(|f| self.child_polled(f, events)),
        };
        // An end that has no such side refuses at once.
        let refused = match ask.fd.map(|f| &self.fds[f]) {
            Some(Desc::Child(_, of)) => matches!(
                (ask.op, of),
                (DeviceOp::Recv, Of::Pipe(0)) | (DeviceOp::Send, Of::Whole | Of::Pipe(1 | 2))
            ),
            Some(Desc::HostChild(_) | Desc::Signals(_)) => ask.op == DeviceOp::Send,
            _ => false,
        };
        refused || polled != Some(0)
    }

    /// Whether the run's files and children are the host's.
    pub(super) fn is_hosted(&self) -> bool {
        self.left.world.is_some_and(|h| h.overlay.is_none())
    }

    /// Waits, in a run whose children are the host's, until one that a call or an op in flight waits
    /// for has something, or `ask`'s, for as long as the device's clock has to `until`: what is
    /// done meanwhile there takes its time here too, though nothing else does. Whether one has.
    pub(super) fn host_first(&mut self, ask: Option<Ask>, until: Option<i64>) -> bool {
        let mut fds = Vec::new();
        let blocked = (0..self.sims.len()).filter_map(|i| match self.sims[i].state {
            SimState::DeviceWait(_, ask) => Some(ask),
            _ => None,
        });
        for ask in ask.into_iter().chain(blocked) {
            self.host_fds(ask, &mut fds);
        }
        for t in 0..self.tables.len() {
            for e in self.tables[t].view().inflight.get() {
                self.host_fds(e.ask, &mut fds);
            }
        }
        if fds.is_empty() {
            return false;
        }
        let now = self.device_clock[0];
        let Some(took) = host::wait(&fds, until.map(|u| u.saturating_sub(now))) else {
            return false;
        };
        for f in 0..self.fds.len() {
            if let Desc::HostChild(c) = &mut self.fds[f] {
                c.passed();
            }
        }
        self.clock_to(now.saturating_add(took).min(until.unwrap_or(i64::MAX)));
        true
    }

    fn host_fds(&self, ask: Ask, to: &mut Vec<(i32, i64)>) {
        let events = match ask.op {
            DeviceOp::Recv => 1,
            DeviceOp::Send => 4,
            DeviceOp::Poll => ask.mask,
            _ => return,
        };
        match ask.fd.map(|f| &self.fds[f]) {
            Some(Desc::HostChild(c)) => to.extend(c.fds()),
            Some(Desc::HostPipe(p)) => to.push((p.fd(), events)),
            Some(Desc::Signals(s)) => to.extend(s.host_fd().map(|fd| (fd, events))),
            _ => {}
        }
    }

    /// How many bytes a receive from descriptor `f` could move where it is a pipe of a simulated
    /// child, else none.
    pub(super) fn pipe_unread(&self, f: usize) -> usize {
        match self.proc(f) {
            Some((p, Of::Pipe(i @ 1..))) => p.out[i - 1].len(self.device_clock[0], usize::MAX),
            _ => 0,
        }
    }

    /// Whether `f` is a child's descriptor or a signal descriptor, which no fault of a network's takes.
    pub(super) fn is_child(&self, f: usize) -> bool {
        matches!(
            self.fds[f],
            Desc::Child(..) | Desc::HostChild(_) | Desc::HostPipe(_) | Desc::Signals(_)
        )
    }

    /// The bytes of the simulated file `n`, which a process may be made of.
    fn program(&self, n: usize) -> Result<Vec<u8>, i64> {
        if self.permissions(n) & 0o111 == 0 {
            return Err(EACCES);
        }
        match &self.files[n] {
            FsNode::File { bytes, .. } => Ok(bytes.clone()),
            FsNode::Dir { .. } | FsNode::Link { .. } => Err(EACCES),
        }
    }

    /// Which of the events `mask` a child's descriptor `f` has now; `None` for any other.
    pub(super) fn child_polled(&self, f: usize, mask: i64) -> Option<i64> {
        let (input, output) = match &self.fds[f] {
            Desc::HostPipe(c) => return Some(c.ready(mask)),
            Desc::HostChild(c) => (c.ready(), false),
            Desc::Signals(s) => (s.is_ready(), false),
            _ => {
                let now = self.device_clock[0];
                let (p, of) = self.proc(f)?;
                match of {
                    Of::Whole => (p.comes(now, None).is_some_and(|t| t <= now), false),
                    Of::Pipe(0) => (false, true),
                    Of::Pipe(i) => (p.pipe_comes(i - 1).is_some_and(|t| t <= now), false),
                }
            }
        };
        Some((i64::from(input) | i64::from(output) << 2) & mask)
    }

    /// `op_spawn(prog, cwd, spec)`: a process of the host's where both are the host's, else one of
    /// the simulated tree's, which plays its script.
    pub(super) fn spawn(&mut self, args: &[Value<'p>]) -> R<Result<Value<'p>, i64>> {
        let (prog, cwd) = (self.fd_of(&args[0])?, self.dir_arg(&args[1])?);
        let spec = match Spec::of(&self.path_arg(&args[2])?) {
            Ok(s) => s,
            Err(e) => return Ok(Err(e)),
        };
        let cwd = match cwd {
            Ok(d) => d,
            Err(e) => return Ok(Err(e)),
        };
        let node = match (&self.fds[prog], cwd) {
            (Desc::File(of), cwd) => match (&of.file, cwd) {
                (FileRef::Host(f), DirRef::Host(d)) => {
                    let c = host::HostChild::spawn(f, &d, spec);
                    return Ok(c.map(|c| Value::Fd(self.fds.push(Desc::HostChild(c)))));
                }
                (FileRef::Sim(n), DirRef::Sim(_)) => *n,
                // One of each has no process to share them.
                _ => return Ok(Err(ENOSYS)),
            },
            // As a directory's `execveat` answers.
            _ => return Ok(Err(EACCES)),
        };
        let steps = match self.program(node) {
            Ok(b) => match script(&b, &spec) {
                Ok(s) => s,
                Err(e) => return Ok(Err(e)),
            },
            Err(e) => return Ok(Err(e)),
        };
        let p = Proc::new(steps, spec, self.device_clock[0]);
        let n = self.fds.push(Desc::Proc(p));
        Ok(Ok(Value::Fd(self.fds.push(Desc::Child(n, Of::Whole)))))
    }

    /// `op_child_pipe(c, stream)`.
    pub(super) fn child_pipe(&mut self, args: &[Value<'p>]) -> R<Result<Value<'p>, i64>> {
        let f = self.fd_of(&args[0])?;
        let Ok(i @ 0..=2) = usize::try_from(bytes::int_arg(&args[1])?) else {
            return Ok(Err(EINVAL));
        };
        let end = match &mut self.fds[f] {
            Desc::HostChild(c) => c.pipe(i).map(Desc::HostPipe),
            Desc::Child(p, Of::Whole) => {
                let p = *p;
                match &mut self.fds[p] {
                    Desc::Proc(c) if c.held[i] => {
                        c.held[i] = false;
                        Some(Desc::Child(p, Of::Pipe(i)))
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        Ok(end.map(|d| Value::Fd(self.fds.push(d))).ok_or(EINVAL))
    }

    /// `op_search_path()`: the host's directories in a run that has its files, else what finds the
    /// programs of `bin` in the directory that `op_cwd` answers there.
    pub(super) fn search_path(&mut self, loopback: bool) -> Result<Value<'p>, i64> {
        let of = match self.left.world {
            Some(h) if self.is_hosted() && !loopback => {
                let path = h.vars.iter().find(|(n, _)| n == b"PATH");
                Programs::Host(host::search_path(path.map_or(&[][..], |(_, v)| v))?)
            }
            _ => Programs::Sim(self.sim_cwd(loopback)),
        };
        Ok(Value::Fd(self.fds.push(Desc::Search(of))))
    }

    /// Whether `op` is one on a descriptor itself, of a search path or of a program that one found:
    /// both refuse it, as the kernel does those of `open`'s `O_PATH`.
    pub(super) fn refuses(&self, op: DeviceOp, args: &[Value<'p>]) -> bool {
        let itself = matches!(
            op,
            DeviceOp::Recv
                | DeviceOp::Send
                | DeviceOp::ReadAt
                | DeviceOp::WriteAt
                | DeviceOp::Accept
                | DeviceOp::Poll
                | DeviceOp::Shutdown
                | DeviceOp::Sockname
                | DeviceOp::Size
                | DeviceOp::SetSize
                | DeviceOp::Lock
                | DeviceOp::Sync
                | DeviceOp::List
                | DeviceOp::Fstat
        );
        itself && self.fd_arg(args).is_some_and(|f| self.fds[f].is_opaque())
    }

    /// `op_find_program(path, name)`: the program, open to be run and nothing else.
    pub(super) fn find_program(&mut self, args: &[Value<'p>]) -> R<Result<Value<'p>, i64>> {
        let f = self.fd_of(&args[0])?;
        let name = self.path_arg(&args[1])?;
        let Desc::Search(of) = &self.fds[f] else {
            return Ok(Err(EINVAL));
        };
        if matches!(&name[..], b"" | b"." | b"..") || name.iter().any(|b| matches!(b, b'/' | 0)) {
            return Ok(Err(EINVAL));
        }
        let found = match of {
            Programs::Host(dirs) => host::find_program(dirs, &name).map(FileRef::Host),
            &Programs::Sim(cwd) => self.sim_program(cwd, &name).map(FileRef::Sim),
        };
        Ok(found.map(|file| Value::Fd(self.fds.push(Desc::File(OpenFile::to_run(file))))))
    }

    /// `op_kill(c, signal)`.
    pub(super) fn kill(&mut self, args: &[Value<'p>]) -> R<Result<Value<'p>, i64>> {
        let f = self.fd_of(&args[0])?;
        let now = self.device_clock[0];
        let Ok(sig @ 1..=64) = i64::try_from(bytes::int_arg(&args[1])?) else {
            return Ok(Err(EINVAL));
        };
        match &mut self.fds[f] {
            Desc::HostChild(c) => return Ok(c.kill(sig).map(|()| Value::Unit)),
            Desc::Signals(s) => return Ok(s.kill(sig).map(|()| Value::Unit)),
            _ => {}
        }
        Ok(match self.proc_mut(f) {
            Some((p, Of::Whole)) if p.ended(now).is_some() => Err(ESRCH),
            Some((p, Of::Whole)) => {
                p.signal(sig, now);
                Ok(Value::Unit)
            }
            _ => Err(EINVAL),
        })
    }

    /// The bytes a receive of `want` from the child's descriptor `f` answers, one `enabled_on`
    /// admits: `None` for any other descriptor.
    pub(super) fn child_recv(&mut self, f: usize, want: usize) -> Option<Result<Vec<u8>, i64>> {
        let now = self.device_clock[0];
        match &mut self.fds[f] {
            Desc::HostChild(_) | Desc::Child(_, Of::Whole) if want < RECORD => {
                return Some(Err(EINVAL));
            }
            Desc::HostChild(c) => {
                let r = c.next(want);
                // One that always has more is never waited for, and takes its time all the same.
                let passed = c.passed();
                self.clock_to(now.saturating_add(passed));
                return Some(r);
            }
            Desc::HostPipe(c) => return Some(c.read(want)),
            Desc::Signals(_) if want == 0 => return Some(Err(EINVAL)),
            Desc::Signals(s) => return Some(Ok(s.take(want))),
            _ => {}
        }
        let (p, of) = self.proc_mut(f)?;
        Some(match of {
            Of::Whole => {
                if let Some(k) = p.next(now) {
                    p.turn = 1 - k;
                    let n = p.out[k].len(now, want - 1);
                    let mut b = vec![k as u8 + 1];
                    b.append(&mut p.out[k].take(n));
                    Ok(b)
                } else {
                    let end = p.ended(now).unwrap_or(0);
                    Ok(vec![0, end as u8, (end >> 8) as u8])
                }
            }
            Of::Pipe(0) => Err(EBADF),
            Of::Pipe(i) => {
                let n = p.out[i - 1].len(now, want);
                Ok(p.out[i - 1].take(n))
            }
        })
    }

    /// Whether descriptor `f` is a child's, and sends `b` to it: how many bytes went.
    pub(super) fn child_send(&mut self, f: usize, b: &[u8]) -> Option<Result<usize, i64>> {
        let now = self.device_clock[0];
        match &mut self.fds[f] {
            Desc::HostPipe(c) => return Some(c.write(b)),
            Desc::Signals(_) => return Some(Err(super::desc::ENOTSOCK)),
            _ => {}
        }
        let (p, of) = self.proc_mut(f)?;
        Some(match of {
            Of::Pipe(0) if b.is_empty() => Ok(0),
            Of::Pipe(0) if p.ended(now).is_some() => Err(EPIPE),
            Of::Pipe(0) => {
                p.feed(Some(b), now);
                Ok(b.len())
            }
            Of::Whole => Err(super::desc::ENOTSOCK),
            Of::Pipe(_) => Err(EBADF),
        })
    }

    /// A child's descriptor closes: the child ends, or its input does.
    pub(super) fn child_closed(&mut self, p: usize, of: Of) {
        let now = self.device_clock[0];
        let Desc::Proc(p) = &mut self.fds[p] else {
            return;
        };
        match of {
            Of::Whole => {
                if p.group {
                    p.left = None;
                }
                p.signal(SIGKILL, now);
                // Nobody takes its input's end any more.
                if p.held[0] {
                    p.feed(None, now);
                }
            }
            Of::Pipe(0) => p.feed(None, now),
            Of::Pipe(i) => {
                p.read[i - 1] = false;
                p.out[i - 1].0.clear();
            }
        }
    }
}

const EBADF: i64 = super::files::EBADF;

#[cfg(test)]
mod tests {
    use super::*;

    fn spec(streams: [Stream; 3], input: &[u8]) -> Spec {
        Spec {
            group: false,
            streams,
            args: vec![b"p".to_vec(), b"a b".to_vec()],
            vars: vec![b"A=1".to_vec()],
            input: input.to_vec(),
        }
    }

    fn play(text: &[u8], streams: [Stream; 3], input: &[u8]) -> Proc {
        let s = spec(streams, input);
        let steps = script(&[b"#!sim\n", text].concat(), &s).expect("a script");
        Proc::new(steps, s, 10)
    }

    const PIPES: [Stream; 3] = [Stream::Pipe; 3];

    /// A record is read whole or refused.
    #[test]
    fn a_record_is_its_parts() {
        let of = |head: [u8; 12], rest: &[u8]| Spec::of(&[&head[..], rest].concat());
        let s = of([1, 3, 2, 0, 2, 0, 0, 0, 1, 0, 0, 0], b"p\0\0A=1\0in").expect("a record");
        assert!(s.group && s.streams == [Stream::Bytes, Stream::Pipe, Stream::Inherit]);
        assert_eq!(s.args, [b"p".to_vec(), Vec::new()]);
        assert_eq!((s.vars, s.input), (vec![b"A=1".to_vec()], b"in".to_vec()));
        for (head, rest) in [
            ([2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], &b"p\0"[..]),
            ([0, 4, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], b"p\0"),
            ([0, 1, 4, 1, 1, 0, 0, 0, 0, 0, 0, 0], b"p\0"),
            ([0, 1, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0], b"p\0"),
            ([0, 1, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0], b"p\0"),
            ([0, 1, 3, 1, 1, 0, 0, 0, 0, 0, 0, 0], b"p\0"),
            ([0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], b""),
            ([0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], b"p"),
            ([0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], b"p\0x"),
            ([0, 1, 1, 1, 255, 255, 255, 255, 0, 0, 0, 0], b"p\0"),
        ] {
            assert_eq!(of(head, rest).map(|_| ()), Err(EINVAL), "{head:?}");
        }
        assert_eq!(Spec::of(b"short").map(|_| ()), Err(EINVAL));
    }

    /// A child's outputs come at their instants, its end after them, and a signal takes back what
    /// it had not done.
    #[test]
    fn a_child_is_what_it_did_by_now() {
        let mut p = play(b"out a\nsleep 5\nerr b\nsleep 5\nout c\nexit 3", PIPES, b"");
        assert_eq!(
            (p.comes(0, None), p.next(10), p.next(9)),
            (Some(10), Some(0), None)
        );
        assert_eq!(p.out[0].len(14, 100), 2);
        assert_eq!(p.out[0].len(20, 100), 4);
        assert_eq!((p.ended(19), p.ended(20)), (None, Some(3)));
        p.signal(SIGTERM, 16);
        assert_eq!(
            (p.ended(16), p.out[0].len(99, 9), p.out[1].len(99, 9)),
            (Some(271), 2, 2)
        );
        let joined = [Stream::Null, Stream::Pipe, Stream::Output];
        let mut p = play(b"out a\nerr b\nfill err 2\nout c", joined, b"");
        assert_eq!(p.out[0].take(99), b"a\nb\nxxc\n");
        assert_eq!((p.held, p.out[1].from()), ([false, true, false], None));
        let mut p = play(b"sleep 1\ntrap\nhang", PIPES, b"");
        assert_eq!(p.comes(0, None), None);
        p.signal(SIGTERM, 11);
        assert_eq!(p.ended(11), None);
        p.signal(SIGKILL, 12);
        assert_eq!(p.ended(12), Some(265));
    }

    /// Input wakes a child that reads it, no earlier than the child came to.
    #[test]
    fn a_child_reads_its_input() {
        let mut p = play(b"sleep 5\ncat\nout end", PIPES, b"");
        p.feed(Some(b"x"), 11);
        assert_eq!((p.out[0].from(), p.end), (Some(15), None));
        p.feed(Some(b"y"), 20);
        p.feed(None, 30);
        assert_eq!(
            (p.out[0].len(15, 9), p.out[0].len(20, 9), p.end),
            (1, 2, Some((30, 0)))
        );
        assert_eq!(p.out[0].take(6), b"xyend\n");
        let given = play(
            b"cat\nargs\nenv",
            [Stream::Bytes, Stream::Pipe, Stream::Null],
            b"in\n",
        );
        assert_eq!(given.out[0].clone().take(99), b"in\np\na b\nA=1\n");
        assert!(script(b"#!sim\nfly", &spec(PIPES, b"")).is_err_and(|e| e == ENOEXEC));
        assert!(script(b"\x7fELF", &spec(PIPES, b"")).is_err_and(|e| e == ENOEXEC));
    }
}
