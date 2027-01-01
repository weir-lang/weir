//! What a sync makes durable and a crash takes back on the device's file trees (R-Device clause
//! 13, systems.md §21.14): `op_sync`, the crash outcomes `disk_unsynced` counts, `disk_settle`
//! and `disk_lose` leave, and their explanation. The tree records each unsynced write and name
//! change (`Unsynced`, `NameChange`); this layer settles them through the tree's own changes.

use super::*;

/// How a crash leaves an item's unsynced changes (`disk_settle`'s `how`, R-Device clause 13).
/// Every outcome takes back the changes a failed sync doomed.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Settle {
    /// As at the last sync.
    Lost,
    /// Every unsynced write or name change kept.
    Kept,
    /// Every unsynced change but the last kept, and of a file's last write the part `Tear`
    /// says; of the names, the last change taken back.
    Torn(Tear),
    /// Of a file, every change of its length kept and every write lost: the length went to the
    /// journal and the data nowhere.
    Lengths,
    /// Of a file, its oldest write lost and every later change kept: the disk wrote them in another
    /// order than the program, which no sync between them forbids.
    Hole,
}

/// What of a file's last unsynced write a torn outcome puts on the disk, its first half being
/// the first `len / 2` bytes. A byte it leaves unwritten reads as before the write, zero past
/// the file's old end.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Tear {
    /// The first half, the file no longer than the bytes kept reach: the disk wrote the write's
    /// sectors in order and the crash came between them.
    Prefix,
    /// The second half, the first unwritten: the disk wrote its sectors out of order.
    NoHead,
    /// The first half, the second unwritten, the file as long as if it were written: the
    /// file's new length reached the disk before its data (ext4's `data=writeback`).
    NoTail,
}

impl Settle {
    /// `how` read totally for a file's unsynced writes `ws`: the outcomes past the others, where
    /// they have them (`lengths_part`, then `has_hole`), and else as `of` says.
    fn of_file(how: i64, ws: &[Unsynced]) -> Settle {
        if lengths_part(ws) && how == tears(ws) {
            Settle::Lengths
        } else if has_hole(ws) && how == file_outcomes(ws) - 1 {
            Settle::Hole
        } else {
            Settle::of(how)
        }
    }

    /// `how` read totally: 0 or less is lost, 1 kept, 2 torn as a prefix, 3 torn with its
    /// first half unwritten, 4 or more torn with its second half unwritten (a name change's
    /// torn outcomes are one).
    fn of(how: i64) -> Settle {
        match how {
            ..=0 => Settle::Lost,
            1 => Settle::Kept,
            2 => Settle::Torn(Tear::Prefix),
            3 => Settle::Torn(Tear::NoHead),
            _ => Settle::Torn(Tear::NoTail),
        }
    }
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// `op_sync(f)` (systems.md §21.14): what was written to `f`'s file is durable, so a crash
    /// no longer takes it back. For a directory, every name change of an entry of it is, with
    /// every earlier one those depend on: each that changed an entry of a directory a durable
    /// one changed (a host directory is synced). A socket is `EINVAL`, as `fdatasync` answers.
    /// A descriptor owing a failed sync's error answers `EIO` once and changes nothing else, as
    /// Linux reports a writeback error once to each open file description (errseq).
    pub(in crate::interp) fn fs_sync(&mut self, v: &Value<'p>) -> R<Result<Value<'p>, i64>> {
        let f = self.fd_of(v)?;
        if let Some(n) = self.fds[f].owes() {
            self.fds[f].set_owes(false);
            self.set_failed(n, false);
            return Ok(Err(EIO));
        }
        if let &Desc::Dir { node, .. } = &self.fds[f] {
            self.names_synced(node);
            return Ok(Ok(Value::Unit));
        }
        let res = match &self.fds[f] {
            Desc::File(OpenFile {
                file: FileRef::Sim(n),
                ..
            }) => {
                if let FsNode::File {
                    bytes, unsynced, ..
                } = &mut self.files[*n]
                {
                    synced(bytes, unsynced);
                }
                Ok(())
            }
            Desc::File(OpenFile {
                file: FileRef::Host(h),
                ..
            }) => h.sync_data().map_err(|e| errno(&e)),
            Desc::Dir { .. } => unreachable!("a directory is synced above"),
            Desc::HostDir(d) => d.sync(),
            Desc::Listener(_) | Desc::Conn(_) | Desc::Udp(_) => Err(EINVAL),
            Desc::Child(..) | Desc::Proc(_) | Desc::HostChild(_) | Desc::HostPipe(_) => Err(EINVAL),
            Desc::Search(_) | Desc::Signals(_) => Err(EINVAL),
            Desc::Closed => return ill("a sync of a closed descriptor"),
        };
        if res.is_ok()
            && let Desc::File(of) = &mut self.fds[f]
        {
            of.dirty = false;
        }
        Ok(res.map(|()| Value::Unit))
    }

    /// A sync of directory `d`: the name changes of its entries become durable, and so does
    /// each earlier one that changed an entry of a directory a durable one changed, newest
    /// first, or moved a directory that one moved another beneath (`NameChange::stands_on`), so
    /// what stays unsynced is never something a durable change depends on. A doomed
    /// change stays: a failed sync left it, and no sync makes it durable.
    fn names_synced(&mut self, d: usize) {
        let cs = &self.names_unsynced;
        let mut durable = vec![false; cs.len()];
        for (i, c) in cs.iter().enumerate().rev() {
            let under = |j: usize| durable[j] && cs[j].stands_on(c);
            durable[i] = !c.doomed && (c.changed(d) || (i + 1..cs.len()).any(under));
        }
        let (done, left) = split_by(std::mem::take(&mut self.names_unsynced), &durable);
        self.names_unsynced = left;
        self.names_durable(done);
    }

    /// Which unsynced name changes are process `who`'s item (-1: every process's): those its
    /// ops made (`by`), with each change standing on one in it or under one (`spread`),
    /// whoever made it, so taking the item back or making it durable leaves no change outside
    /// it on a state the item changed (R-Device clause 13).
    fn item_names(&self, who: i64) -> Vec<bool> {
        let cs = &self.names_unsynced;
        let mut mine: Vec<bool> = cs.iter().map(|c| who == -1 || c.by == who).collect();
        if who != -1 {
            spread(cs, &mut mine, |_| true);
        }
        mine
    }

    /// The first linked file, in the tree's order, holding an unsynced write process `who`'s op
    /// made (-1: any): `who`'s next item after its names.
    fn file_of(&self, who: i64) -> Option<usize> {
        (self.files.iter()).position(|x| match x {
            FsNode::File {
                links: 1..,
                unsynced,
                ..
            } => unsynced.iter().any(|w| who == -1 || w.by == who),
            _ => false,
        })
    }

    /// `disk_unsynced[lb](who)` (R-Device clause 13): in how many ways a crash of process `who`
    /// (-1: the whole machine) can leave its first item holding what no sync made durable, 0
    /// when it has none. Its items: its unsynced name changes (`item_names`), one item, then each
    /// linked file holding an unsynced write of its, in the tree's order, with every unsynced
    /// write of the file whoever made it; the ways: `names_outcomes`, `file_outcomes`.
    pub(in crate::interp) fn disk_unsynced(&self, who: i64) -> i64 {
        let mine = self.item_names(who);
        if mine.contains(&true) {
            let cs = self.names_unsynced.iter().zip(&mine).filter(|(_, m)| **m);
            names_outcomes(cs.map(|(c, _)| c))
        } else if let Some(n) = self.file_of(who)
            && let FsNode::File { unsynced, .. } = &self.files[n]
        {
            file_outcomes(unsynced)
        } else {
            0
        }
    }

    /// `disk_settle[lb](who, how)` (R-Device clause 13): the first item `disk_unsynced(who)`
    /// describes, the name changes before any file, is left as a crash with outcome `how` leaves
    /// it, and durable; `disk_unsynced(who)` of what is left.
    pub(in crate::interp) fn disk_settle(&mut self, who: i64, how: i64) -> i64 {
        let mine = self.item_names(who);
        if mine.contains(&true) {
            let how = Settle::of(how);
            let (cs, rest) = split_by(std::mem::take(&mut self.names_unsynced), &mine);
            self.names_unsynced = rest;
            // The crash takes the error a failed sync of a directory they changed left from the
            // node, so a later open owes none; each description open at the failure still does.
            for d in cs.iter().flat_map(|c| c.edits.iter().map(|e| e.0)) {
                self.set_failed(d, false);
            }
            let last = cs.iter().rposition(|c| !c.doomed);
            let lost: Vec<bool> = (0..cs.len())
                .map(|i| match how {
                    Settle::Lost => true,
                    Settle::Kept => cs[i].doomed,
                    Settle::Torn(_) | Settle::Lengths | Settle::Hole => {
                        cs[i].doomed || Some(i) == last
                    }
                })
                .collect();
            if self.notes.is_some() {
                let lines = (cs.iter().zip(&lost))
                    .map(|(c, &l)| match (l, c.doomed) {
                        (true, true) => format!("lost: {} (its sync failed)", self.change_text(c)),
                        (true, false) => format!("lost: {}", self.change_text(c)),
                        (false, _) => format!("kept: {}", self.change_text(c)),
                    })
                    .collect();
                self.note_disk(lines);
            }
            let (gone, kept) = split_by(cs, &lost);
            // The lost taken back first, so no node they link again is reclaimed.
            self.undo_names(gone);
            self.names_durable(kept);
        } else if let Some(n) = self.file_of(who) {
            let how = match &self.files[n] {
                FsNode::File { unsynced, .. } => Settle::of_file(how, unsynced),
                FsNode::Dir { .. } | FsNode::Link { .. } => Settle::of(how),
            };
            if self.notes.is_some() {
                let lines = self.settle_text(n, how);
                self.note_disk(lines);
            }
            self.settle_file(n, how);
            self.set_failed(n, false);
        }
        self.disk_unsynced(who)
    }

    /// `disk_lose[lb](f, how)` (R-Device clause 13): what a failed sync of `f` was to make
    /// durable, a simulated file's unsynced writes or a simulated directory's unsynced name
    /// changes with every later one that stands on one of them (`NameChange::stands_on`),
    /// is doomed (`how` 0 or less: still read, but no sync makes it durable until a later name
    /// change revives a directory's (`note_names`), and every crash takes it back) or taken back now
    /// (`how` 1 or more: as if evicted, as a crash's lost outcome takes it), and `f`'s node and
    /// every open description of it owe the error (`mark_failed`). 1 if there was any, else 0
    /// (a host descriptor or a socket has none).
    pub(in crate::interp) fn disk_lose(&mut self, v: &Value<'p>, how: i64) -> R<i64> {
        let f = self.fd_of(v)?;
        let at = match &self.fds[f] {
            Desc::File(OpenFile {
                file: FileRef::Sim(n),
                ..
            }) => Ok(*n),
            Desc::Dir { node, .. } => Err(*node),
            _ => return Ok(0),
        };
        let label = if how <= 0 { "not durable" } else { "lost" };
        Ok(match at {
            Ok(n) => {
                let any =
                    matches!(&self.files[n], FsNode::File { unsynced, .. } if !unsynced.is_empty());
                if any && self.notes.is_some() {
                    let lines = self.writes_text(n, label);
                    self.note_disk(lines);
                }
                if how > 0 {
                    self.settle_file(n, Settle::Lost);
                } else if let FsNode::File { unsynced, .. } = &mut self.files[n] {
                    unsynced.iter_mut().for_each(|w| w.doomed = true);
                }
                self.mark_failed(n);
                i64::from(any)
            }
            Err(d) => {
                let cs = &self.names_unsynced;
                let mut lost = vec![false; cs.len()];
                for (i, c) in cs.iter().enumerate() {
                    lost[i] = c.changed(d) || (0..i).any(|j| lost[j] && c.stands_on(&cs[j]));
                }
                let any = lost.contains(&true);
                if any && self.notes.is_some() {
                    let lines = (self.names_unsynced.iter().zip(&lost))
                        .filter(|(_, l)| **l)
                        .map(|(c, _)| format!("{label}: {}", self.change_text(c)))
                        .collect();
                    self.note_disk(lines);
                }
                if how > 0 {
                    let (gone, left) = split_by(std::mem::take(&mut self.names_unsynced), &lost);
                    self.names_unsynced = left;
                    self.undo_names(gone);
                } else {
                    for (c, _) in (self.names_unsynced.iter_mut().zip(&lost)).filter(|(_, l)| **l) {
                        c.doomed = true;
                    }
                }
                self.mark_failed(d);
                i64::from(any)
            }
        })
    }

    /// Marks simulated node `n`, and every open description of it, as owing a failed sync's
    /// error, which Linux's errseq reports once to each (decision 5415).
    fn mark_failed(&mut self, n: usize) {
        self.set_failed(n, true);
        let open: Vec<usize> = (self.fds.iter().enumerate())
            .filter(|(_, d)| {
                matches!(d, Desc::Dir { node, .. } if *node == n)
                    || matches!(d, Desc::File(OpenFile { file: FileRef::Sim(m), .. }) if *m == n)
            })
            .map(|(i, _)| i)
            .collect();
        for i in open {
            self.fds[i].set_owes(true);
        }
    }

    /// Sets whether simulated node `n` holds an error no description has reported, writing it
    /// only when that changes it.
    fn set_failed(&mut self, n: usize, to: bool) {
        if let FsNode::File { failed, .. } | FsNode::Dir { failed, .. } = &self.files[n]
            && *failed != to
            && let FsNode::File { failed, .. } | FsNode::Dir { failed, .. } = &mut self.files[n]
        {
            *failed = to;
        }
    }

    /// Leaves file `n`'s unsynced writes as a crash with outcome `how` leaves them, and makes
    /// the file synced.
    fn settle_file(&mut self, n: usize, how: Settle) {
        let FsNode::File {
            bytes, unsynced, ..
        } = &mut self.files[n]
        else {
            return;
        };
        let writes = std::mem::take(unsynced);
        let was = bytes.len();
        settle_writes(bytes, &writes, how);
        self.mem = self.mem - was + bytes.len();
    }

    /// The path of directory `d` from the simulated tree's root, `/` after each component;
    /// empty for the root.
    fn dir_path(&self, d: usize) -> String {
        let mut parts = Vec::new();
        let mut at = d;
        while let FsNode::Dir { parent, .. } = &self.files[at]
            && *parent != at
            && let FsNode::Dir { names, .. } = &self.files[*parent]
            && let Some((name, _)) = names.iter().find(|(_, x)| **x == at)
        {
            parts.push(String::from_utf8_lossy(name).into_owned());
            at = *parent;
        }
        parts.iter().rev().map(|p| format!("{p}/")).collect()
    }

    /// Entry `name` of directory `d`, as a path from the root.
    fn entry_path(&self, d: usize, name: &[u8]) -> String {
        format!("{}{}", self.dir_path(d), String::from_utf8_lossy(name))
    }

    /// A path from the root of linked file `n`.
    fn file_path(&self, n: usize) -> String {
        (self.files.iter().enumerate())
            .find_map(|(d, x)| match x {
                FsNode::Dir { names, .. } => (names.iter())
                    .find(|(_, y)| **y == n)
                    .map(|(name, _)| self.entry_path(d, name)),
                _ => None,
            })
            .unwrap_or_else(|| "a removed file".into())
    }

    /// `the creation of disk0/log`, `the rename of disk0/tmp to disk0/data`: name change `c`,
    /// read before anything takes it back.
    fn change_text(&self, c: &NameChange) -> String {
        match c.edits.as_slice() {
            [(fd, from, _), (td, to, _)] => {
                let (from, to) = (self.entry_path(*fd, from), self.entry_path(*td, to));
                if c.swaps {
                    format!("the exchange of {from} and {to}")
                } else {
                    format!("the rename of {from} to {to}")
                }
            }
            [(d, name, old)] => {
                let p = self.entry_path(*d, name);
                let now = match &self.files[*d] {
                    FsNode::Dir { names, .. } => names.get(name).copied(),
                    _ => None,
                };
                match (old, now) {
                    (None, Some(x)) if matches!(self.files[x], FsNode::Dir { .. }) => {
                        format!("the creation of directory {p}")
                    }
                    (None, _) => format!("the creation of {p}"),
                    (Some(_), None) => format!("the removal of {p}"),
                    (Some(_), Some(_)) => format!("the replacement of {p}"),
                }
            }
            _ => "a change of names".into(),
        }
    }

    /// `12 bytes written at 0 to disk0/log`: write `w` to file `n`; `the change of size of
    /// disk0/log to 12` where it was that.
    fn write_text(&self, n: usize, w: &Unsynced) -> String {
        if let Some(to) = w.to {
            return format!("the change of size of {} to {to}", self.file_path(n));
        }
        let s = if w.len == 1 { "" } else { "s" };
        format!(
            "{} byte{s} written at {} to {}",
            w.len,
            w.off,
            self.file_path(n)
        )
    }

    /// Each unsynced write of file `n`, oldest first, after `label`.
    fn writes_text(&self, n: usize, label: &str) -> Vec<String> {
        let FsNode::File { unsynced, .. } = &self.files[n] else {
            return Vec::new();
        };
        (unsynced.iter())
            .map(|w| format!("{label}: {}", self.write_text(n, w)))
            .collect()
    }

    /// What a crash with outcome `how` does to each unsynced write of file `n`, oldest first.
    fn settle_text(&self, n: usize, how: Settle) -> Vec<String> {
        let FsNode::File { unsynced, .. } = &self.files[n] else {
            return Vec::new();
        };
        let last = unsynced.iter().rposition(|w| !w.doomed);
        let first = oldest(unsynced);
        (unsynced.iter().enumerate())
            .map(|(i, w)| {
                let t = self.write_text(n, w);
                let (h, rest) = (w.len / 2, w.len - w.len / 2);
                match how {
                    _ if w.doomed => format!("lost: {t} (its sync failed)"),
                    Settle::Lost => format!("lost: {t}"),
                    Settle::Lengths if w.to.is_none() => format!("lost: {t}"),
                    Settle::Hole if Some(i) == first => format!("lost: {t}"),
                    Settle::Torn(_) if Some(i) == last && w.to.is_some() => format!("lost: {t}"),
                    Settle::Torn(tear) if Some(i) == last => match tear {
                        Tear::Prefix if h == 0 => format!("lost: {t}"),
                        Tear::Prefix => format!("torn: {t}: the first {h} on the disk"),
                        Tear::NoHead => {
                            format!("torn: {t}: the last {rest} on the disk, the first {h} not")
                        }
                        Tear::NoTail => format!(
                            "torn: {t}: the first {h} on the disk, the last {rest} not, the file as long as if they were"
                        ),
                    },
                    Settle::Kept | Settle::Torn(_) | Settle::Lengths | Settle::Hole => {
                        format!("kept: {t}")
                    }
                }
            })
            .collect()
    }
}

/// In how many ways a crash can leave unsynced name changes `cs`, a doomed one always taken
/// back: lost or kept, and with two or more not doomed the last taken back (torn).
fn names_outcomes<'c>(cs: impl Iterator<Item = &'c NameChange>) -> i64 {
    match cs.filter(|c| !c.doomed).count() {
        0 => 1,
        1 => 2,
        _ => 3,
    }
}

/// In how many ways a crash can leave a file's unsynced writes `ws`, a doomed one always taken
/// back, as `Settle::of` numbers them: lost (only that when every write is doomed), kept, and
/// the last write not doomed torn to its first half, to its second half, and, when it grew the
/// file, to its first half at full length. A write of one byte does not tear, nor a change of
/// size: its only torn outcome takes it back whole, none when it is the only write not doomed. After
/// them come `Settle::Lengths`, where that is none of the others, and `Settle::Hole`.
fn file_outcomes(ws: &[Unsynced]) -> i64 {
    tears(ws) + i64::from(lengths_part(ws)) + i64::from(has_hole(ws))
}

/// Whether `ws` hold two writes not doomed, of which the disk may write the later alone, which is
/// not all kept: not where a later one covers the oldest.
fn has_hole(ws: &[Unsynced]) -> bool {
    let mut live = ws.iter().filter(|w| !w.doomed && w.to.is_none());
    let Some(first) = live.next() else {
        return false;
    };
    let covers = |w: &Unsynced| w.off <= first.off && first.off + first.len <= w.off + w.len;
    live.clone().next().is_some() && !live.any(covers)
}

/// The oldest write of `ws` not doomed, which `Settle::Hole` loses.
fn oldest(ws: &[Unsynced]) -> Option<usize> {
    ws.iter().position(|w| !w.doomed && w.to.is_none())
}

/// Whether `ws` hold a change of length and a write, neither doomed, which the disk may part and no
/// other outcome does: not where the one write is the last and of one byte, which a tear loses.
fn lengths_part(ws: &[Unsynced]) -> bool {
    let live = || ws.iter().filter(|w| !w.doomed);
    let torn_alone = |w: &Unsynced| w.len <= 1 && live().filter(|w| w.to.is_none()).count() == 1;
    live().any(|w| w.to.is_some())
        && live().any(|w| w.to.is_none())
        && !live()
            .next_back()
            .is_some_and(|w| w.to.is_none() && torn_alone(w))
}

/// The outcomes `Settle::of` numbers.
fn tears(ws: &[Unsynced]) -> i64 {
    let mut live = ws.iter().filter(|w| !w.doomed);
    let Some(last) = live.next_back() else {
        return 1;
    };
    if last.len <= 1 {
        // One byte or a length does not tear: torn takes it back whole, which is lost when it is alone.
        if live.next().is_none() { 2 } else { 3 }
    } else if last.off + last.len > last.before {
        5
    } else {
        // A write that grew no file: its third tear is its first.
        4
    }
}

/// Leaves `writes`, the unsynced writes of a file now holding `bytes`, oldest first, as a crash
/// with outcome `how` leaves them: each write taken back or put on the disk again, as it was
/// when written, oldest first. A write that is not doomed and older than every write that is,
/// and than a torn one, stays as it is.
fn settle_writes(bytes: &mut Vec<u8>, writes: &[Unsynced], how: Settle) {
    let last = writes.iter().rposition(|w| !w.doomed);
    let first = oldest(writes);
    let whole = |i: usize| {
        !writes[i].doomed
            && match how {
                Settle::Lost => false,
                Settle::Kept => true,
                Settle::Torn(_) => Some(i) != last,
                Settle::Lengths => writes[i].to.is_some(),
                Settle::Hole => Some(i) != first,
            }
    };
    // The oldest write not kept whole: every older one stays as it is.
    let Some(from) = (0..writes.len()).find(|&i| !whole(i)) else {
        return;
    };
    let mut data = Vec::with_capacity(writes.len() - from);
    for (i, w) in writes.iter().enumerate().skip(from).rev() {
        let keep = whole(i) || matches!(how, Settle::Torn(_)) && Some(i) == last;
        data.push(keep.then(|| bytes[w.off..w.off + w.len].to_vec()));
        w.undo(bytes);
    }
    for (i, d) in (from..writes.len()).zip(data.into_iter().rev()) {
        let (Some(d), w) = (d, &writes[i]) else {
            continue;
        };
        if let Some(to) = w.to {
            if whole(i) {
                bytes.resize(to, 0);
            }
            continue;
        }
        let h = w.len / 2;
        match how {
            Settle::Torn(tear) if Some(i) == last => match tear {
                Tear::Prefix => put(bytes, w.off, &d[..h]),
                Tear::NoHead => {
                    grow(bytes, w.off + w.len);
                    put(bytes, w.off + h, &d[h..]);
                }
                Tear::NoTail => {
                    grow(bytes, w.off + w.len);
                    put(bytes, w.off, &d[..h]);
                }
            },
            _ => put(bytes, w.off, &d),
        }
    }
}

/// `bytes` grown with zeros to at least `len`.
fn grow(bytes: &mut Vec<u8>, len: usize) {
    if bytes.len() < len {
        bytes.resize(len, 0);
    }
}

/// `d` written into `bytes` at `off`, growing it with zeros as a write past the end does; an
/// empty `d` changes nothing.
fn put(bytes: &mut Vec<u8>, off: usize, d: &[u8]) {
    if !d.is_empty() {
        grow(bytes, off + d.len());
        bytes[off..off + d.len()].copy_from_slice(d);
    }
}

/// A sync of a file holding `bytes` that answers `Ok`: its unsynced writes are durable, but
/// for those a failed sync doomed, which stay unsynced as one doomed write taking the file back
/// to what the disk holds (`settle_writes` keeping every other), by the oldest one's process.
pub(super) fn synced(bytes: &[u8], unsynced: &mut Vec<Unsynced>) {
    let Some(by) = unsynced.iter().find(|w| w.doomed).map(|w| w.by) else {
        unsynced.clear();
        return;
    };
    let mut disk = bytes.to_vec();
    settle_writes(&mut disk, unsynced, Settle::Kept);
    unsynced.clear();
    let off = (disk.iter().zip(bytes))
        .position(|(a, b)| a != b)
        .unwrap_or(disk.len());
    if off < bytes.len() || off < disk.len() {
        unsynced.push(Unsynced {
            off,
            len: bytes.len() - off,
            to: None,
            before: disk.len(),
            old: disk[off..].to_vec(),
            doomed: true,
            by,
        });
    }
}

/// `cs` split by `marked`, each part in order: the marked ones, then the rest.
fn split_by(cs: Vec<NameChange>, marked: &[bool]) -> (Vec<NameChange>, Vec<NameChange>) {
    let (mut yes, mut no) = (Vec::new(), Vec::new());
    for (c, &m) in cs.into_iter().zip(marked) {
        if m { yes.push(c) } else { no.push(c) }
    }
    (yes, no)
}

impl Unsynced {
    /// Takes the write back from `bytes`, which no later write still changes: the bytes it
    /// overwrote or cut return and the file has its length before it.
    fn undo(&self, bytes: &mut Vec<u8>) {
        put(bytes, self.off, &self.old);
        bytes.truncate(self.before);
    }
}
