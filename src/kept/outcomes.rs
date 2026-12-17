//! The kept test outcome (decision 15004): how an interpreted `#[test]` of an accepted program
//! ended, kept in the per-user cache beside the kept checks (`super`), so a later
//! `weir test` by the same binary prints it without running the test again.
//!
//! A run of test `t` is a function of the binary, the items of `t`'s run reach
//! (`ConstGraph::run_reach`: every item a check of its declaration and body reads,
//! transitively, through calls, `with`s, every `canon` declaration of a trait it installs, types
//! with their drop bodies, and `const`s with their values), the check's run facts at their
//! expressions (`check::run_facts`), the run's limits and first choices, and what of the host
//! its root capabilities read. The key includes each reached item (embedded definitions by
//! binary and identity, others in full), the bound handlers of reached traits, the node
//! counts and the run facts of the items owning the expressions. `weir test` gives a run the host
//! through its overlay, where `Clock` and entropy are simulated and stdin is at its end, so a
//! test whose root capabilities are among `Env` (whose variables and program name go in the
//! key), the simulated devices' `Loopback`, and those that touch no host is kept; one with
//! `Reactor` or `Sys` reads the host's files and is never kept, nor is one naming a foreign
//! effect, whose model handler a run looks up by effect across the whole program.
//!
//! A passing test's line names nothing of the run, so a pass is read back under that key alone.
//! Any other end prints its run's report, whose spans and names the program's sources render:
//! it is kept with the key of the program's whole load (`kept::Key`, every text the load
//! read) and read back only under that same load. Every failure to read or write is a miss.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::PathBuf;

use super::{KEY_VARS, Key};
use crate::cache::{self, TEST as PREFIX, cache_dir, field, maybe};
use crate::check::{ConstGraph, Index, Literals};
use crate::coins::CoinPath;
use crate::fxhash::FxMap;
use crate::interp::Limits;
use crate::sha256::Sha256;
use crate::syntax::{ExprId, FnDecl, ItemId, ItemRef, Program, RootEffect, Ty};

/// The entry layout's version: bumped when it, or what of a run the key reads, changes.
const FORMAT: u32 = 1;
const MAGIC: &[u8] = b"weir-test\n";
/// A summary's magic: a program's tests' reach digests (`Memo::summary`).
const SUMMARY: &[u8] = b"weir-tests\n";
/// Entries kept at most: a write past it removes the least recently used.
const MAX_ENTRIES: usize = 4096;
/// `0` turns the cache off (docs/commands.md).
const SWITCH: &str = "WEIR_TEST_CACHE";

/// How a kept run ended, as `weir test` counts it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum End {
    /// An outcome value.
    Passed,
    /// The fuel ran out, or a deadlock.
    Inconclusive,
    /// An unwind or a halt.
    Failed,
    Violation,
    IllFormed,
}

impl End {
    const ALL: [End; 5] = [
        End::Passed,
        End::Inconclusive,
        End::Failed,
        End::Violation,
        End::IllFormed,
    ];

    fn tag(self) -> u8 {
        End::ALL.iter().position(|&e| e == self).expect("an end") as u8
    }
}

/// A kept run: how it ended and, unless it passed, what it printed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Kept {
    pub end: End,
    pub text: String,
}

/// A test's key, made by `Memo::key`.
#[derive(Debug)]
pub struct TestKey(String);

/// The kept outcomes of one accepted program's tests under one set of limits: what their keys
/// share, each test's reach digest, read from the program's summary or computed once.
pub struct Memo<'i, 'p> {
    idx: &'i Index<'p>,
    limits: Limits,
    /// The key's fields every test shares: the format, the binary, the key's variables, the
    /// limits and the host's shape.
    base: String,
    /// The program's whole load (`kept::Key`), which a kept failure's report is read under.
    load: Option<String>,
    /// What the reach digests are computed from, made at the first one the summary lacks.
    reach: RefCell<Option<Reach<'p>>>,
    /// Per test, its reach digest and whether it reads the host's variables, `None` when it
    /// is not kept: the summary of the program's load read back, and those computed since.
    summary: RefCell<BTreeMap<String, Option<(String, bool)>>>,
    /// The summary's key, of `base` and `load`: the same program under the same limits.
    summary_key: Option<String>,
    /// Whether a digest was computed that the summary lacks.
    grew: Cell<bool>,
    /// The digest of the host's variables and program name, made on first use.
    vars: RefCell<Option<String>>,
    dir: PathBuf,
    owner: u32,
    /// Whether an entry was written, so the directory is tidied when the memo is dropped.
    wrote: Cell<bool>,
}

/// The program as reach digests read it.
struct Reach<'p> {
    prog: &'p Program,
    graph: ConstGraph<'p>,
    /// Every item, then every trait's bound handler (`Program::canon_bounds`), in program order.
    items: Vec<ItemRef<'p>>,
    digests: Vec<Option<String>>,
    /// Per item id, the expression ids of it the check's run facts name.
    facts: FxMap<ItemId, Vec<ExprId>>,
    /// Per item id an item's text names expressions of, the digest of its node counts and the
    /// run facts of its expressions.
    owners: FxMap<ItemId, String>,
    /// An item's `Debug` text, its allocation kept from one item to the next.
    text: String,
}

impl<'i, 'p> Memo<'i, 'p> {
    /// The kept outcomes of the tests of the accepted program `idx` reads (its literals the
    /// check's, whose run facts the keys read), run within `limits`, in the per-user cache;
    /// `load` keys failures. `None` when the cache is off (`WEIR_TEST_CACHE=0`, or a schema
    /// build recording the mutants a run reaches), the running weir cannot be told apart from
    /// another, or the host is reached itself rather than through an overlay.
    pub fn new(idx: &'i Index<'p>, limits: Limits, load: Option<&Key>) -> Option<Self> {
        // A program loaded with no key (the kept check off, an in-process load) keeps no run
        // either: its summary, which makes a rerun cheap, would have no key.
        if !cache::enabled(SWITCH) {
            return None;
        }
        let load = Some(load?.hash().to_string());
        let owner = cache::owner()?;
        let dir = cache_dir(Some(owner)).ok()?;
        Self::new_in(idx, limits, load, &cache::binary()?, dir, owner)
    }

    /// `new` with binary build id `binary`, entries in `dir` made by `owner`, whatever the
    /// switches say (the tests' entry).
    pub(crate) fn new_in(
        idx: &'i Index<'p>,
        limits: Limits,
        load: Option<String>,
        binary: &[u8],
        dir: PathBuf,
        owner: u32,
    ) -> Option<Self> {
        if limits.world.is_some_and(|h| h.overlay.is_none()) {
            return None;
        }
        let mut h = Sha256::default();
        field(&mut h, &FORMAT.to_le_bytes());
        field(&mut h, binary);
        for v in KEY_VARS.map(std::env::var_os) {
            maybe(&mut h, v.as_ref().map(|s| s.as_encoded_bytes()));
        }
        let Limits {
            fuel,
            depth,
            per_path,
            world,
            args,
            cpu,
        } = limits;
        field(
            &mut h,
            format!("{fuel} {depth} {per_path:?} {args:?} {cpu:?}").as_bytes(),
        );
        // The host's shape: a run's tree has a node for its working directory and each
        // preopened one, which a `Loopback` run's own nodes are numbered after.
        maybe(
            &mut h,
            world
                .map(|w| format!("{:?} {:?} {:?}", w.cwd, w.dirs, w.program))
                .as_deref()
                .map(str::as_bytes),
        );
        let base = h.hex();
        let summary_key = load.as_ref().map(|l| {
            let mut h = Sha256::default();
            field(&mut h, base.as_bytes());
            field(&mut h, l.as_bytes());
            h.hex()
        });
        let summary = (summary_key.as_ref())
            .and_then(|k| decode_summary(&cache::read_entry(&dir.join(format!("{PREFIX}{k}")))?, k))
            .unwrap_or_default();
        Some(Memo {
            idx,
            limits,
            base,
            load,
            reach: RefCell::default(),
            summary: RefCell::new(summary),
            summary_key,
            grew: Cell::new(false),
            vars: RefCell::default(),
            dir,
            owner,
            wrote: Cell::new(false),
        })
    }

    /// The key of test `name` run from `coins`; `None` when its run may read what no key
    /// holds: the host's files (a root `Reactor` or `Sys` given the host) or a foreign effect's
    /// model.
    pub fn key(&self, name: &str, coins: &CoinPath) -> Option<TestKey> {
        let kept = self.summary.borrow().get(name).cloned();
        let (reach, env) = match kept {
            Some(kept) => {
                if cfg!(debug_assertions) {
                    assert_eq!(
                        kept,
                        self.reach_digest(name),
                        "the summary of test `{name}`"
                    );
                }
                kept?
            }
            None => {
                let digest = self.reach_digest(name);
                self.summary
                    .borrow_mut()
                    .insert(name.into(), digest.clone());
                self.grew.set(self.summary_key.is_some());
                digest?
            }
        };
        let mut h = Sha256::default();
        field(&mut h, reach.as_bytes());
        field(&mut h, format!("{coins:?}").as_bytes());
        if env {
            field(&mut h, self.vars().as_bytes());
        }
        Some(TestKey(h.hex()))
    }

    /// The digest of what a run of test `name` reads of the program (`base` and every item its
    /// reach names), and whether it reads the host's variables; `None` when it may read what no
    /// key holds.
    fn reach_digest(&self, name: &str) -> Option<(String, bool)> {
        let f = self.idx.fn_decl(name)?;
        let env = self.host_reads(f)?;
        let mut cell = self.reach.borrow_mut();
        let r = cell.get_or_insert_with(|| Reach::new(self.idx));
        let mut h = Sha256::default();
        field(&mut h, self.base.as_bytes());
        field(&mut h, name.as_bytes());
        r.fold(self.idx.literals(), f.span.item, &mut h);
        Some((h.hex(), env))
    }

    /// Whether test `f`'s root capabilities read the host's variables; `None` when they may
    /// read what no key holds.
    fn host_reads(&self, f: &FnDecl) -> Option<bool> {
        let mut env = false;
        for cp in &f.caps {
            // The arguments the root supplies the capability at (`M::cap_param_args`).
            let mut args: Vec<Ty> = cp.effect_args.iter().map(|(t, _)| t.clone()).collect();
            if let Some(e) = self.idx.effect_decl(&cp.effect) {
                crate::syntax::fill_type_defaults(&e.tparams, &mut args);
            }
            let args: Vec<Ty> = args.iter().map(Ty::erase_regions).collect();
            match crate::prelude::root(&cp.effect, &args)?.effect {
                RootEffect::Reactor | RootEffect::Sys if self.limits.world.is_some() => {
                    return None;
                }
                RootEffect::Env => env = true,
                _ => {}
            }
        }
        Some(env && self.limits.world.is_some())
    }

    /// The digest of the host's variables and the program's name (`Env`).
    fn vars(&self) -> String {
        let mut vars = self.vars.borrow_mut();
        vars.get_or_insert_with(|| {
            let mut h = Sha256::default();
            if let Some(w) = self.limits.world {
                field(&mut h, format!("{:?} {:?}", w.vars, w.program).as_bytes());
            }
            h.hex()
        })
        .clone()
    }

    /// The run kept under `key`, when an intact entry of this format holds it and, unless it
    /// passed, it was kept under this program's load. Its use refreshes its time, which
    /// eviction reads.
    pub fn kept(&self, key: &TestKey) -> Option<Kept> {
        let bytes = cache::read_entry(&self.dir.join(format!("{PREFIX}{}", key.0)))?;
        decode(&bytes, key, self.load.as_deref())
    }

    /// Keeps the run of `key` that ended `end`, printing `text`: a pass always, another end
    /// only under a known load.
    pub fn keep(&self, key: &TestKey, end: End, text: &str) {
        if let Some(bytes) = encode(key, end, self.load.as_deref(), text)
            && cache::write_entry(&self.dir, PREFIX, &key.0, &bytes)
        {
            self.wrote.set(true);
        }
    }
}

impl Drop for Memo<'_, '_> {
    /// Once per `weir test`, after its last write: the summary when it grew, the sweep and the
    /// eviction.
    fn drop(&mut self) {
        if self.grew.get()
            && let Some(k) = &self.summary_key
        {
            let bytes = encode_summary(k, &self.summary.borrow());
            self.wrote
                .set(cache::write_entry(&self.dir, PREFIX, k, &bytes) || self.wrote.get());
        }
        if self.wrote.get() {
            cache::tidy(&self.dir, self.owner, PREFIX, MAX_ENTRIES);
        }
    }
}

impl<'p> Reach<'p> {
    fn new(idx: &Index<'p>) -> Self {
        let prog = idx.program();
        let items: Vec<ItemRef<'p>> = (prog.items())
            .chain(prog.canon_bounds.iter().map(ItemRef::Handler))
            .collect();
        let lits = idx.literals();
        let mut facts: FxMap<ItemId, Vec<ExprId>> = FxMap::default();
        let ids = (lits.widths.keys())
            .chain(&lits.f32s)
            .chain(lits.frames.keys())
            .chain(lits.dyns.keys())
            .chain(lits.elems.keys());
        for &id in ids {
            facts.entry(id.item).or_default().push(id);
        }
        for v in facts.values_mut() {
            v.sort_unstable();
            v.dedup();
        }
        Reach {
            prog,
            graph: ConstGraph::new(prog),
            digests: vec![None; items.len()],
            items,
            facts,
            owners: FxMap::default(),
            text: String::new(),
        }
    }

    /// Folds into `h` the digest of each item a run from `root` reads (`ConstGraph::run_reach`),
    /// in program order.
    fn fold(&mut self, lits: &Literals, root: ItemId, h: &mut Sha256) {
        let reach = self.graph.run_reach(root);
        // Effects come first in `items`, bound handlers last: a trait's bound handler is in
        // when its effect is.
        let mut effects: Vec<&str> = Vec::new();
        let bounds = self.items.len() - self.prog.canon_bounds.len();
        for i in 0..self.items.len() {
            let item = self.items[i];
            let inside = match item {
                ItemRef::Handler(b) if i >= bounds => {
                    reach.contains(&b.span.item) || effects.contains(&b.effect.as_str())
                }
                _ => reach.contains(&item.span().item),
            };
            if !inside {
                continue;
            }
            if let ItemRef::Effect(e) = item {
                effects.push(&e.name);
            }
            field(h, self.digest(lits, i).as_bytes());
        }
    }

    /// Include each owner of an expression in the body, even in a row copy.
    fn digest(&mut self, lits: &Literals, i: usize) -> String {
        if let Some(d) = &self.digests[i] {
            return d.clone();
        }
        let item = self.items[i];
        self.text.clear();
        // The build id already names the prelude and every embedded std source. A row
        // copy, by contrast, is specialized to the caller's capabilities.
        let span = item.span();
        if (span.file == crate::syntax::FileId::Prelude || span.file.embedded().is_some())
            && self.prog.packages.copy_file(span.item).is_none()
            && let Some(name) = item.name()
        {
            let _ = write!(self.text, "{span:?} {name}");
        } else {
            let _ = write!(self.text, "{item:?}");
        }
        let mut h = Sha256::default();
        field(&mut h, self.text.as_bytes());
        field(&mut h, &[u8::from(self.prog.library_at(item.span()))]);
        for o in expr_items(item) {
            field(&mut h, self.owner(lits, o).as_bytes());
        }
        let d = h.hex();
        self.digests[i] = Some(d.clone());
        d
    }

    /// The digest of item id `o` as expressions an item names read it: its node counts and the
    /// run facts of each of its expressions.
    fn owner(&mut self, lits: &Literals, o: ItemId) -> String {
        if let Some(d) = self.owners.get(&o) {
            return d.clone();
        }
        let mut h = Sha256::default();
        field(
            &mut h,
            format!("{o:?} {:?}", self.prog.items.get(o.index())).as_bytes(),
        );
        for id in self.facts.get(&o).into_iter().flatten() {
            let facts = (
                lits.widths.get(id),
                lits.f32s.contains(id),
                lits.frames.get(id),
                lits.dyns.get(id),
                lits.elems.get(id),
            );
            field(&mut h, format!("{} {facts:?}", id.local).as_bytes());
        }
        let d = h.hex();
        self.owners.insert(o, d.clone());
        d
    }
}

/// The summary of a program's tests under `key`: the magic, the format, the key, then per test
/// its name and either its reach digest and whether it reads the host's variables, or nothing
/// for a test not kept; sealed.
fn encode_summary(key: &str, tests: &BTreeMap<String, Option<(String, bool)>>) -> Vec<u8> {
    let mut out = SUMMARY.to_vec();
    out.extend_from_slice(&FORMAT.to_le_bytes());
    out.extend_from_slice(key.as_bytes());
    for (name, digest) in tests {
        out.extend_from_slice(&(name.len() as u32).to_le_bytes());
        out.extend_from_slice(name.as_bytes());
        match digest {
            Some((d, env)) => {
                out.push(1 + u8::from(*env));
                out.extend_from_slice(d.as_bytes());
            }
            None => out.push(0),
        }
    }
    cache::seal(out)
}

/// The summary of entry `bytes` under `key`; `None` for a torn, altered, other-format or
/// other-key entry.
fn decode_summary(bytes: &[u8], key: &str) -> Option<BTreeMap<String, Option<(String, bool)>>> {
    let rest = cache::unseal(bytes)?.strip_prefix(SUMMARY)?;
    let mut rest = (rest.strip_prefix(&FORMAT.to_le_bytes()[..])?).strip_prefix(key.as_bytes())?;
    let mut out = BTreeMap::new();
    while !rest.is_empty() {
        let (len, r) = rest.split_first_chunk::<4>()?;
        let (name, r) = r.split_at_checked(usize::try_from(u32::from_le_bytes(*len)).ok()?)?;
        let (&tag, r) = r.split_first()?;
        let (digest, r) = match tag {
            0 => (None, r),
            1 | 2 => {
                let (d, r) = r.split_at_checked(64)?;
                (Some((String::from_utf8(d.to_vec()).ok()?, tag == 2)), r)
            }
            _ => return None,
        };
        out.insert(String::from_utf8(name.to_vec()).ok()?, digest);
        rest = r;
    }
    Some(out)
}

/// A row copy can share expression IDs with its base (`rows::fresh_item`).
fn expr_items(item: ItemRef<'_>) -> Vec<ItemId> {
    let mut owners = vec![item.span().item];
    let mut visit = |body: &crate::syntax::Block| {
        crate::check::walk_block(body, &mut |e| {
            if !owners.contains(&e.id.item) {
                owners.push(e.id.item);
            }
        });
    };
    match item {
        ItemRef::Fn(f) => visit(&f.body),
        ItemRef::Extern(f) => f.body.iter().for_each(visit),
        ItemRef::Handler(h) => {
            for cl in &h.clauses {
                visit(&cl.body);
            }
            h.finally.iter().for_each(visit);
        }
        ItemRef::Struct(s) => {
            if let Some(drop) = &s.drop {
                visit(&drop.body);
            }
        }
        ItemRef::Const(c) => visit(&c.body),
        ItemRef::Limit(_) | ItemRef::Effect(_) | ItemRef::Canon(_) | ItemRef::Enum(_) => {}
    }
    owners
}

/// The entry of a run under `key`: the magic, the format, the key, the end, then, unless it
/// passed, the load's key and the text; sealed (`cache::seal`). `None` for an end other than
/// a pass with no load.
fn encode(key: &TestKey, end: End, load: Option<&str>, text: &str) -> Option<Vec<u8>> {
    let mut out = MAGIC.to_vec();
    out.extend_from_slice(&FORMAT.to_le_bytes());
    out.extend_from_slice(key.0.as_bytes());
    out.push(end.tag());
    if end != End::Passed {
        out.extend_from_slice(load?.as_bytes());
        out.extend_from_slice(text.as_bytes());
    }
    Some(cache::seal(out))
}

/// The run of entry `bytes` under `key`; `None` for a torn, altered, other-format or other-key
/// entry, or one that did not pass kept under another load than `load`.
fn decode(bytes: &[u8], key: &TestKey, load: Option<&str>) -> Option<Kept> {
    let rest = cache::unseal(bytes)?.strip_prefix(MAGIC)?;
    let rest = rest.strip_prefix(&FORMAT.to_le_bytes()[..])?;
    let (&tag, rest) = rest.strip_prefix(key.0.as_bytes())?.split_first()?;
    let end = *End::ALL.get(usize::from(tag))?;
    if end == End::Passed {
        return rest.is_empty().then(|| Kept {
            end,
            text: String::new(),
        });
    }
    let text = rest.strip_prefix(load?.as_bytes())?;
    Some(Kept {
        end,
        text: String::from_utf8(text.to_vec()).ok()?,
    })
}

#[cfg(test)]
mod tests;
