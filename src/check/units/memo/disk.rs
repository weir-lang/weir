//! Certificates (docs/research/speed.md §9 lever 2): the clean instance checks of an accepted
//! run, kept across processes so a later run over a program with the same declarations replays
//! them as `Reuse::replay` replays an in-memory memo's, the rounds of a cold run exactly.
//!
//! Keep the exact result, not the public interface: a caller can read inferred bounds and
//! provenance the interface intentionally omits. Only functions without diagnostics or new
//! drop-glue computations replay. The sealed record is a candidate, never a verdict: validate
//! the unit and each read against the current publication round before using its result.

use std::fmt::Write as _;

use super::*;
use crate::sha256::Sha256;

#[macro_use]
mod codec;
#[cfg(test)]
mod edits;
mod summary;
use codec::Wire;
use view::Part;

variants!(Part { 0 => Whole, 1 => Pools, 2 => Lends });

/// The certificates' layout and what their keys hash; bumped when either changes.
const FORMAT: u32 = 6;
const MAGIC: &[u8] = b"weir-certificates\n";

/// The clean checks of an accepted run (`Disk::finish`), by unit.
#[derive(Clone, Debug, Default)]
pub(crate) struct Certificates {
    /// The program's declarations (`certificate_key`).
    env: String,
    /// Whether the program had no expansive type use: every type query depends on it.
    finite: bool,
    units: BTreeMap<UnitName, Vec<Arc<Cert>>>,
}

/// What a run over a program reads of the kept certificates (`check::report_certified`).
pub(crate) struct Persisted<'c> {
    /// `certificate_key` of the program checked: a certificate of other declarations is none.
    pub(crate) key: &'c str,
    pub(crate) certs: Option<&'c Certificates>,
    /// What is known of the embedded std's units, whose checks the run may skip (the driver's
    /// `embedded`).
    pub(crate) embedded: Option<&'c Embedded<'c>>,
}

/// One clean instance check of a function.
#[derive(Clone, Debug)]
struct Cert {
    /// `unit_key` of its unit.
    key: String,
    reads: Vec<CertRead>,
    diverges: Vec<(UnitName, String)>,
    cycles: Vec<(UnitName, UnitName, bool)>,
    glue: GlueHits,
    reached: Vec<UnitName>,
    /// Summary, residual row and literals. Decode only the winning round's result.
    result: Vec<u8>,
}

/// A check without glue writes sees the same entry every time it reads a struct.
#[derive(Clone, Debug, Default)]
struct GlueHits {
    values: Vec<(String, String)>,
    order: Vec<u32>,
}

record!(GlueHits { values, order });

impl GlueHits {
    fn record(reads: &[GlueRead<String>]) -> Option<Self> {
        let mut slots = FxMap::default();
        let mut values = Vec::new();
        let mut order = Vec::with_capacity(reads.len());
        for read in reads {
            let GlueRead::Cached(name, value) = read else {
                return None;
            };
            let slot = slots.entry(name).or_insert_with(|| {
                values.push((name.clone(), digest(value)));
                (values.len() - 1) as u32
            });
            order.push(*slot);
        }
        Some(Self { values, order })
    }

    fn replay<'p>(&self, idx: &Index<'p>, view: &View<'p>) -> Option<Vec<GlueRead<&'p str>>> {
        let mut values = Vec::with_capacity(self.values.len());
        for (s, d) in &self.values {
            let name = idx.struct_decl(s)?.name.as_str();
            let now = view.glue_now(name)?;
            if digest(&now) != *d {
                return None;
            }
            values.push(GlueRead::Cached(name, now));
        }
        self.order
            .iter()
            .map(|&i| values.get(i as usize).cloned())
            .collect()
    }
}

/// A summary a certified check read: of which unit, whether used and published, and its digest.
#[derive(Clone, Debug)]
struct CertRead {
    unit: UnitName,
    part: Part,
    used: bool,
    published: bool,
    digest: String,
}

/// SHA-256 of `v`'s `Debug` text, streamed.
fn digest(v: &impl fmt::Debug) -> String {
    struct Into(Sha256);
    impl fmt::Write for Into {
        fn write_str(&mut self, s: &str) -> fmt::Result {
            self.0.update(s.as_bytes());
            Ok(())
        }
    }
    let mut h = Into(Sha256::default());
    write!(h, "{v:?}").expect("hashing never fails");
    h.0.hex()
}

/// Hash exactly the projection the in-memory memo compares (`SummaryRead::sees`).
fn read_digest(s: &InstSummary, part: Part, buf: &mut Writer) -> String {
    buf.0.clear();
    match part {
        // A handler's full result is a dependency, never a serialized function result.
        Part::Whole if s.handler.is_some() => return digest(s),
        Part::Whole => summary::put_summary(s, buf),
        Part::Pools => {
            let PoolFacts {
                destroys,
                stores,
                destroy_pools,
            } = s.pools();
            destroys.put(buf);
            stores.put(buf);
            destroy_pools.put(buf);
        }
        Part::Lends => s.lends().put(buf),
    }
    let mut hash = Sha256::default();
    hash.update(&buf.0);
    hash.hex()
}

/// Keep the allocation alive: its address is the memo key, not its contents.
struct Hashed {
    value: Arc<InstSummary>,
    parts: [OnceCell<String>; 3],
}

impl Hashed {
    fn new(value: Arc<InstSummary>) -> Self {
        Self {
            value,
            parts: Default::default(),
        }
    }

    fn hash(&self, part: Part, buf: &mut Writer) -> &str {
        self.parts[part as usize].get_or_init(|| read_digest(&self.value, part, buf))
    }
}

#[derive(Default)]
struct Digests<'p> {
    published: HashMap<usize, Hashed>,
    tops: HashMap<Unit<'p>, Hashed>,
    buf: Writer,
}

impl<'p> Digests<'p> {
    fn lookup(
        &mut self,
        unit: Unit<'p>,
        published: Option<&Arc<InstSummary>>,
        top: impl FnOnce() -> Option<Arc<InstSummary>>,
    ) -> Option<(&Hashed, &mut Writer)> {
        use std::collections::hash_map::Entry;
        let value = match published {
            Some(s) => self
                .published
                .entry(Arc::as_ptr(s) as usize)
                .or_insert_with(|| Hashed::new(Arc::clone(s))),
            None => match self.tops.entry(unit) {
                Entry::Occupied(e) => e.into_mut(),
                Entry::Vacant(e) => e.insert(Hashed::new(top()?)),
            },
        };
        Some((value, &mut self.buf))
    }

    fn record(&mut self, r: &SummaryRead<Arc<UnitName>>, idx: &Index<'p>) -> Option<String> {
        let (s, buf) = self.lookup(
            r.unit.resolve(idx)?,
            r.published.then_some(&r.summary),
            || Some(Arc::clone(&r.summary)),
        )?;
        Some(s.hash(r.part, buf).to_owned())
    }

    fn validate(
        &mut self,
        unit: Unit<'p>,
        now: Option<&Arc<InstSummary>>,
        r: &CertRead,
        c: &Checker<'p>,
    ) -> Option<Arc<InstSummary>> {
        // As in View::replay, a projection can survive publication, not its reversal.
        if now.is_some() != r.published && (now.is_none() || r.part == Part::Whole) {
            return None;
        }
        let (s, buf) = self.lookup(unit, now, || c.top_summary(unit).map(Arc::new))?;
        (s.hash(r.part, buf) == r.digest).then(|| Arc::clone(&s.value))
    }
}

/// The key of `prog`'s declarations, hex: every item as written but function bodies, a function
/// as `same_fn` compares it (its spans that end where its body does are left out), an effect and
/// a `canon` without the spans that cover methods' bodies, with the program's interfaces, packages,
/// files and node counts but a function's. Two programs of one key differ in function bodies
/// alone, which a certificate's `unit_key` names.
pub(crate) fn certificate_key(prog: &Program) -> String {
    let Program {
        uses,
        std_files,
        implicit_files,
        packages,
        effects,
        limits,
        structs,
        enums,
        fns,
        externs,
        handlers,
        consts,
        canons,
        canon_bounds,
        // Declaration checks and package diagnostics read these span tables afresh.
        const_refs: _,
        unsafes: _,
        unsafe_panics,
        items,
        interfaces,
        absent,
        unreached,
    } = prog;
    let mut h = Sha256::default();
    let mut put = |v: &dyn fmt::Debug| {
        let d = digest(&v);
        h.update(d.as_bytes());
    };
    put(&FORMAT);
    put(uses);
    put(std_files);
    put(implicit_files);
    put(packages);
    put(limits);
    put(structs);
    put(enums);
    put(externs);
    put(handlers);
    put(consts);
    put(canon_bounds);
    put(interfaces);
    put(absent);
    put(unsafe_panics);
    let mut names: Vec<&str> = unreached.names.iter().collect();
    names.sort_unstable();
    put(&(names, &unreached.traits));
    for e in effects {
        let EffectDecl {
            name,
            parents,
            ops,
            span: _,
            tparams,
        } = e;
        put(&(name, parents, ops, tparams));
    }
    for c in canons {
        let CanonDecl {
            tparams,
            effect,
            effect_span,
            effect_args,
            handler,
            handler_span: _,
            targs,
            overrides,
            span: _,
        } = c;
        put(&(tparams, effect, effect_span, effect_args, handler, targs));
        (overrides.iter()).for_each(|o| put(&(&o.provided, &o.by)));
    }
    let mut bodies = HashSet::new();
    for f in fns {
        let FnDecl {
            public,
            evaluable,
            is_unsafe,
            export,
            test,
            inline: _,
            name,
            caps,
            params,
            ret,
            ret_span: _,
            limit,
            limit_span: _,
            requires,
            ensures,
            body: _,
            span,
            tparams,
        } = f;
        bodies.insert(span.item);
        put(&(public, evaluable, is_unsafe, export, test));
        put(&(name, caps, params, ret));
        put(&(limit, tparams, requires, ensures));
    }
    let nodes =
        (items.iter().enumerate()).map(|(i, n)| (!bodies.contains(&ItemId(i as u32))).then_some(n));
    put(&nodes.collect::<Vec<_>>());
    h.hex()
}

/// The key of `unit`'s own item in `idx`'s program, body and spans included: with the program's
/// declarations (`certificate_key`), what its check reads but other checks' results.
fn unit_key(idx: &Index, unit: Unit) -> Option<String> {
    let prog = idx.program();
    let item = idx.unit_item(unit)?;
    let nodes = prog.items.get(item.0 as usize);
    Some(match unit {
        Unit::Fn(n) => digest(&(idx.fn_decl(n)?, item, nodes)),
        Unit::Extern(n) => digest(&(idx.extern_decl(n)?, item, nodes)),
        Unit::Handler(n) => digest(&(idx.handler(n)?, item, nodes)),
        Unit::Drop(n) => digest(&(idx.struct_decl(n)?, item, nodes)),
        Unit::Const(n) => digest(&(idx.const_decl(n)?, item, nodes)),
    })
}

fn result(bytes: &[u8]) -> Option<(InstSummary, BTreeSet<Atom>, Literals)> {
    let mut r = Reader::new(bytes);
    let summary = summary::get_summary(&mut r)?;
    let residual = Wire::get(&mut r)?;
    Some((summary, residual, decode_facts(r.0)?))
}

impl<'p> Checker<'p> {
    /// The top of `unit`'s summary lattice, what a check reads of it before it is published, as
    /// `callee_summary`, `handler_summary` and `glue_summary` make it.
    fn top_summary(&self, unit: Unit<'p>) -> Option<InstSummary> {
        match unit {
            Unit::Fn(n) => {
                let f = self.idx.fn_decl(n)?;
                let callee = Callee::of_fn(f);
                Some(optimistic(
                    &self.idx,
                    &f.params,
                    self.declared_bounds(callee),
                ))
            }
            Unit::Handler(n) => {
                let h = self.idx.handler(n)?;
                let mut s = optimistic(&self.idx, &[], self.start_bounds(&h.caps, None, false));
                s.handler = Some(HandlerIface {
                    answer: Answer::Open(ANSWER_TOP),
                    resume: ResumeEnv::TOP,
                    facts: Default::default(),
                });
                Some(s)
            }
            Unit::Drop(n) => {
                let drop = self.idx.struct_decl(n)?.drop.as_ref()?;
                Some(optimistic(
                    &self.idx,
                    &[],
                    self.start_bounds(&drop.caps, None, false),
                ))
            }
            Unit::Extern(_) | Unit::Const(_) => None,
        }
    }

    /// A first glue computation would also have to replay its writes to the round's memo.
    /// `keys` holds each unit's `unit_key`, made once.
    fn certify(
        &self,
        entry: &Entry,
        digests: &mut Digests<'p>,
        keys: &mut HashMap<Unit<'p>, Option<String>>,
    ) -> Option<Cert> {
        let UnitName::Fn(_) = &*entry.unit else {
            return None;
        };
        if !entry.diags.is_empty() || !entry.floor.is_empty() {
            return None;
        }
        let unit = entry.unit.resolve(&self.idx)?;
        let glue = GlueHits::record(&entry.glue)?;
        let literals = encode_facts(&entry.literals)?;
        let key = (keys.entry(unit))
            .or_insert_with(|| unit_key(&self.idx, unit))
            .clone()?;
        let mut reads = Vec::with_capacity(entry.summaries.len());
        for r in &entry.summaries {
            // An unpublished read is its unit's top, hashed once per unit.
            let digest = digests.record(r, &self.idx)?;
            reads.push(CertRead {
                unit: (*r.unit).clone(),
                used: r.used,
                part: r.part,
                published: r.published,
                digest,
            });
        }
        let mut w = Writer::default();
        summary::put_summary(&entry.summary, &mut w);
        entry.residual.put(&mut w);
        w.0.extend_from_slice(&literals);
        #[cfg(debug_assertions)]
        {
            let (s, row, facts) = result(&w.0).expect("certificate roundtrip");
            assert_eq!(facts, entry.literals, "{}: certificate facts", entry.unit);
            assert!(
                s.identical(&entry.summary),
                "{}: certificate summary",
                entry.unit
            );
            assert_eq!(row, entry.residual, "{}: certificate residual", entry.unit);
        }
        Some(Cert {
            key,
            reads,
            diverges: (entry.diverges.iter())
                .map(|(u, d)| (u.clone(), digest(d)))
                .collect(),
            cycles: entry.cycles.clone(),
            glue,
            reached: entry.reached.clone(),
            result: w.0,
        })
    }
}

impl Certificates {
    /// Every record came from this very file, in the same candidate order.
    pub(crate) fn unchanged(&self, old: &Self) -> bool {
        self.units.len() == old.units.len()
            && self.units.iter().zip(&old.units).all(|((u, a), (v, b))| {
                u == v && a.len() == b.len() && a.iter().zip(b).all(|(x, y)| Arc::ptr_eq(x, y))
            })
    }

    /// How many checks they certify.
    pub(crate) fn len(&self) -> usize {
        self.units.values().map(Vec::len).sum()
    }

    pub(crate) fn encode(&self) -> Vec<u8> {
        let mut w = Writer(MAGIC.to_vec());
        w.u32(FORMAT);
        w.str(&self.env);
        self.finite.put(&mut w);
        w.u32(self.len() as u32);
        for (unit, certs) in &self.units {
            for c in certs {
                w.unit(unit);
                w.str(&c.key);
                w.u32(c.reads.len() as u32);
                for r in &c.reads {
                    w.unit(&r.unit);
                    r.used.put(&mut w);
                    r.published.put(&mut w);
                    r.part.put(&mut w);
                    w.str(&r.digest);
                }
                w.u32(c.diverges.len() as u32);
                for (u, d) in &c.diverges {
                    w.unit(u);
                    w.str(d);
                }
                w.u32(c.cycles.len() as u32);
                for (a, b, same) in &c.cycles {
                    w.unit(a);
                    w.unit(b);
                    same.put(&mut w);
                }
                c.glue.put(&mut w);
                w.u32(c.reached.len() as u32);
                for u in &c.reached {
                    w.unit(u);
                }
                w.bytes(&c.result);
            }
        }
        w.0
    }

    /// The index of a sealed record. A malformed result is a miss at replay.
    pub(crate) fn decode(bytes: &[u8]) -> Option<Certificates> {
        let mut r = Reader::new(bytes.strip_prefix(MAGIC)?);
        if r.u32()? != FORMAT {
            return None;
        }
        let env = r.str()?;
        let finite = Wire::get(&mut r)?;
        let mut units: BTreeMap<UnitName, Vec<Arc<Cert>>> = BTreeMap::new();
        for _ in 0..r.u32()? {
            let unit @ UnitName::Fn(_) = r.unit()? else {
                return None;
            };
            let key = r.str()?;
            let reads = r.list(|r| {
                let unit = r.unit()?;
                Some(CertRead {
                    unit,
                    used: Wire::get(r)?,
                    published: Wire::get(r)?,
                    part: Wire::get(r)?,
                    digest: r.str()?,
                })
            })?;
            let diverges = r.list(|r| Some((r.unit()?, r.str()?)))?;
            let cycles = r.list(|r| Some((r.unit()?, r.unit()?, bool::get(r)?)))?;
            let glue = Wire::get(&mut r)?;
            let reached = r.list(Reader::unit)?;
            let result = r.bytes()?.to_vec();
            units.entry(unit).or_default().push(Arc::new(Cert {
                key,
                reads,
                diverges,
                cycles,
                glue,
                reached,
                result,
            }));
        }
        r.0.is_empty()
            .then_some(Certificates { env, finite, units })
    }
}

#[derive(Default)]
struct Writer(Vec<u8>);

impl Writer {
    fn u32(&mut self, n: u32) {
        self.0.extend_from_slice(&n.to_le_bytes());
    }
    fn bytes(&mut self, b: &[u8]) {
        self.u32(b.len() as u32);
        self.0.extend_from_slice(b);
    }
    fn str(&mut self, s: &str) {
        self.bytes(s.as_bytes());
    }
    fn unit(&mut self, u: &UnitName) {
        let (tag, n) = match u {
            UnitName::Fn(n) => (0, n),
            UnitName::Extern(n) => (1, n),
            UnitName::Handler(n) => (2, n),
            UnitName::Drop(n) => (3, n),
            UnitName::Const(n) => (4, n),
        };
        self.u32(tag);
        self.str(n);
    }
}

struct Reader<'b>(&'b [u8], u32);

impl<'b> Reader<'b> {
    fn new(bytes: &'b [u8]) -> Self {
        Self(bytes, crate::syntax::MAX_NESTING)
    }

    fn nested<T>(&mut self, f: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        self.1 = self.1.checked_sub(1)?;
        let result = f(self);
        self.1 += 1;
        result
    }

    fn u32(&mut self) -> Option<u32> {
        let (n, rest) = self.0.split_first_chunk::<4>()?;
        self.0 = rest;
        Some(u32::from_le_bytes(*n))
    }
    fn bytes(&mut self) -> Option<&'b [u8]> {
        let n = self.u32()? as usize;
        let b = self.0.get(..n)?;
        self.0 = &self.0[n..];
        Some(b)
    }
    fn str(&mut self) -> Option<String> {
        String::from_utf8(self.bytes()?.to_vec()).ok()
    }
    fn unit(&mut self) -> Option<UnitName> {
        let tag = self.u32()?;
        let n = self.str()?;
        Some(match tag {
            0 => UnitName::Fn(n),
            1 => UnitName::Extern(n),
            2 => UnitName::Handler(n),
            3 => UnitName::Drop(n),
            4 => UnitName::Const(n),
            _ => return None,
        })
    }
    fn list<T>(&mut self, mut each: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        let n = self.u32()?;
        // Grown as read: a damaged count reserves nothing.
        let mut out = Vec::new();
        for _ in 0..n {
            out.push(each(self)?);
        }
        Some(out)
    }
}

/// What a run may replay of the certificates (`Driver::disk`): those whose unit's key is this
/// program's, by unit.
#[derive(Default)]
pub(in crate::check) struct Disk<'p> {
    certs: HashMap<Unit<'p>, Vec<Arc<Cert>>>,
    digests: Digests<'p>,
    keys: HashMap<Unit<'p>, Option<String>>,
    // The memo is append-only; a repeated check can have several different certificates.
    validated: HashMap<usize, Arc<Cert>>,
}

impl<'p> Disk<'p> {
    /// `certs` as a run over `idx`'s program, of key `key`, may replay them: none when they
    /// certify other declarations.
    pub(in crate::check) fn new(certs: &Certificates, key: &str, idx: &Index<'p>) -> Option<Self> {
        if certs.env != key || certs.finite != idx.finite() {
            return None;
        }
        let mut disk = Self::default();
        for (name, cs) in &certs.units {
            let Some(unit) = name.resolve(idx) else {
                continue;
            };
            let Some(key) = unit_key(idx, unit) else {
                continue;
            };
            let kept: Vec<Arc<Cert>> = (cs.iter()).filter(|c| c.key == key).cloned().collect();
            disk.keys.insert(unit, Some(key));
            if !kept.is_empty() {
                disk.certs.insert(unit, kept);
            }
        }
        Some(disk)
    }

    /// Publish just this run's checks. A successful replay already has an encoded result.
    pub(in crate::check) fn finish(
        mut self,
        memo: &Memo,
        key: &str,
        c: &Checker<'p>,
    ) -> Certificates {
        let mut units: BTreeMap<UnitName, Vec<Arc<Cert>>> = BTreeMap::new();
        let mut seen = HashSet::new();
        for (at, e) in memo.entries.iter().enumerate() {
            if !seen.insert(Arc::as_ptr(e)) {
                continue;
            }
            let cert = self.validated.remove(&at).or_else(|| {
                c.certify(e, &mut self.digests, &mut self.keys)
                    .map(Arc::new)
            });
            if let Some(cert) = cert {
                units.entry((*e.unit).clone()).or_default().push(cert);
            }
        }
        Certificates {
            env: key.to_string(),
            finite: memo.finite,
            units,
        }
    }

    /// The first certified check of `unit` that would read now what it read (as
    /// `Reuse::replay`), as the check it stands for.
    pub(in crate::check) fn replay(
        &mut self,
        unit: Unit<'p>,
        view: &View<'p>,
        c: &Checker<'p>,
        at: usize,
    ) -> Option<driver::UnitCheck<'p>> {
        self.certs.get(&unit)?.iter().find_map(|cert| {
            let check = Self::replay_one(&mut self.digests, cert, view, c)?;
            self.validated.insert(at, Arc::clone(cert));
            Some(check)
        })
    }

    /// Whether `replay` may find a certified check of `unit`.
    pub(in crate::check) fn has(&self, unit: Unit<'p>) -> bool {
        self.certs.get(&unit).is_some_and(|c| !c.is_empty())
    }

    fn replay_one(
        digests: &mut Digests<'p>,
        cert: &Cert,
        view: &View<'p>,
        c: &Checker<'p>,
    ) -> Option<driver::UnitCheck<'p>> {
        let idx = &c.idx;
        let mut summaries = Vec::with_capacity(cert.reads.len());
        for r in &cert.reads {
            let u = r.unit.resolve(idx)?;
            let now = view.instance_of(u).and_then(|id| view.summary(id));
            let summary = digests.validate(u, now, r, c)?;
            summaries.push(SummaryRead {
                unit: u,
                part: r.part,
                published: now.is_some(),
                summary,
                used: r.used,
            });
        }
        let mut diverges = Vec::with_capacity(cert.diverges.len());
        for (n, d) in &cert.diverges {
            let u = n.resolve(idx)?;
            let reach = idx.reach(u);
            if digest(&reach) != *d {
                return None;
            }
            diverges.push((u, reach));
        }
        let mut cycles = Vec::with_capacity(cert.cycles.len());
        for (a, b, same) in &cert.cycles {
            let (a, b) = (a.resolve(idx)?, b.resolve(idx)?);
            if idx.same_cycle(a, b) != *same {
                return None;
            }
            cycles.push((a, b, *same));
        }
        let glue = cert.glue.replay(idx, view)?;
        let reached = (cert.reached.iter())
            .map(|u| u.resolve(idx))
            .collect::<Option<_>>()?;
        let (summary, residual, literals) = result(&cert.result)?;
        Some(driver::UnitCheck {
            summary,
            diags: Vec::new(),
            residual,
            literals,
            reads: Reads::replayed(summaries, diverges, cycles, glue, reached),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use super::edits::{program, run as check, run_with_records};

    /// What a report says, value for value: its diagnostics, literals and every summary.
    fn said(r: &Report) -> (Vec<String>, Literals, Vec<(UnitName, String)>) {
        let diags = r.diags.iter().map(|d| format!("{d:?}")).collect();
        let summaries = (r.summaries.iter())
            .map(|(u, s)| (u.clone(), digest(&*s.0.summary)))
            .collect();
        (diags, r.literals.clone(), summaries)
    }

    const BASE: &str = "fn f(x: Int) -> Int { x +% 1 }\nfn g(x: Int) -> Int { f(x) *% 2 }\nfn h() -> Int { g(3) }\nfn k(y: Int) -> Int { let z = 7; y +% z }\nfn main() -> Int { h() +% f(1) +% k(2) }";

    /// An accepted program's certificates, written and read back, replay every check its cold
    /// run made: the replaying run reports what the cold one does and checks nothing again.
    #[test]
    fn a_certified_run_replays_its_cold_check() {
        let prog = program(BASE);
        let (cold, certs) = run_with_records(&prog, None);
        let certs = certs.expect("accepted");
        assert!(certs.len() >= 5, "{} certificates", certs.len());
        let read = Certificates::decode(&certs.encode()).expect("reads back");
        let (warm, next) = run_with_records(&prog, Some(&read));
        assert!(next.unwrap().unchanged(&read));
        assert_eq!(said(&warm), said(&cold));
        assert!(warm.rechecked.is_empty(), "rechecked {:?}", warm.rechecked);
        assert_eq!(warm.reused, cold.rechecked.len());
    }

    /// A body edit keeps the declarations' key: the edited function is checked again and every
    /// check whose reads are unchanged replays, the report the edited program's cold one.
    #[test]
    fn a_body_edit_replays_the_checks_it_leaves_unread() {
        let old = program(BASE);
        let certs = run_with_records(&old, None).1.expect("accepted");
        for (edit, now) in [("x +% 1", "x +% 3"), ("let z = 7;", "let z = 70000;")] {
            let new = program(&BASE.replacen(edit, now, 1));
            assert_eq!(certificate_key(&old), certificate_key(&new), "{now}");
            let (warm, next) = run_with_records(&new, Some(&certs));
            let (fresh, expected) = run_with_records(&new, None);
            assert_eq!(said(&warm), said(&fresh), "{now}");
            let next = next.unwrap();
            assert!(!next.unchanged(&certs));
            assert!(next.encode() == expected.unwrap().encode());
            assert!(check(&new, Some(&next)).rechecked.is_empty());
            assert!(!warm.rechecked.is_empty() && warm.reused > 0, "{now}");
            assert!(
                !warm.rechecked.contains(&UnitName::Fn("h".into())),
                "{now}: rechecked {:?}",
                warm.rechecked
            );
        }
    }

    /// A run may replay a unit's check from the kept certificates (`Disk::has`, which keeps the
    /// workers off it) only where one certifies the unit as it now is: after a body edit of `f`,
    /// `f`'s certificate is stale and `h`'s stands.
    #[test]
    fn only_a_unit_certified_as_it_stands_may_replay() {
        let certs = run_with_records(&program(BASE), None).1.expect("accepted");
        let new = program(&BASE.replacen("x +% 1", "x +% 3", 1));
        let idx = Index::new(&new);
        let disk = Disk::new(&certs, &certificate_key(&new), &idx).expect("the same key");
        assert!(!disk.has(Unit::Fn("f")), "a stale certificate of `f`");
        assert!(disk.has(Unit::Fn("h")), "no certificate of `h`");
    }

    /// A declaration edit changes the key, and certificates of another key replay nothing; a
    /// program whose edit makes it rejected reports as its cold check does.
    #[test]
    fn a_declaration_edit_replays_nothing() {
        let old = program(BASE);
        let certs = run_with_records(&old, None).1.expect("accepted");
        let new = program(&BASE.replacen("fn k(y: Int)", "fn k(y: Int, w: Int)", 1));
        assert_ne!(certificate_key(&old), certificate_key(&new));
        let warm = check(&new, Some(&certs));
        assert_eq!(warm.reused, 0);
        assert_eq!(said(&warm), said(&check(&new, None)));
        // Under the old key, nothing of the new program's units' keys matches either.
        let key = certificate_key(&old);
        let persisted = Persisted {
            key: &key,
            certs: Some(&certs),
            embedded: None,
        };
        let (forced, _) =
            crate::check::report_certified(&new, None, &persisted, None).expect("run");
        assert_eq!(said(&forced), said(&check(&new, None)));
    }

    /// An installer reads a handler's destruction pools or its lending predicate alone.
    /// A change to the other projection must neither evict it nor mask a later change.
    #[test]
    fn disk_reads_match_the_rounds_projections() {
        let prog = program(BASE);
        let report = check(&prog, None);
        let c = report.checker(&prog);
        let mut original = (*report.summaries[0].1.0.summary).clone();
        original.handler = Some(HandlerIface {
            answer: Answer::Open(ANSWER_TOP),
            resume: ResumeEnv::TOP,
            facts: Default::default(),
        });
        let mut pools = original.clone();
        pools.destroys.insert("T".into());
        let mut lending = original.clone();
        let facts = Arc::make_mut(&mut lending.handler.as_mut().unwrap().facts);
        Arc::make_mut(&mut facts.results)
            .entry("op".into())
            .or_default()
            .state = true;
        let published = [Arc::new(pools), Arc::new(lending)];
        let mut digests = Digests::default();
        for part in [Part::Whole, Part::Pools, Part::Lends] {
            let read = CertRead {
                unit: UnitName::Handler("H".into()),
                part,
                used: true,
                published: true,
                digest: read_digest(&original, part, &mut Writer::default()),
            };
            for (i, now) in published.iter().enumerate() {
                let valid = digests.validate(Unit::Handler("H"), Some(now), &read, &c);
                assert_eq!(
                    valid.is_some(),
                    matches!((part, i), (Part::Lends, 0) | (Part::Pools, 1))
                );
            }
        }
    }

    /// A recorded read validates exactly where the rounds' memo would replay it (`View::replay`):
    /// a projection of an unpublished summary survives its publication, a whole read does not,
    /// and no read of a published summary survives its absence.
    #[test]
    fn a_read_validates_where_the_rounds_replay_it() {
        let prog = program(BASE);
        let report = check(&prog, None);
        let c = report.checker(&prog);
        let unit = Unit::Fn("f");
        let top = Arc::new(c.top_summary(unit).expect("a function's top"));
        for part in [Part::Whole, Part::Pools, Part::Lends] {
            for published in [true, false] {
                for now in [Some(&top), None] {
                    let memo = SummaryRead {
                        unit,
                        part,
                        published,
                        summary: Arc::clone(&top),
                        used: true,
                    };
                    let replays = now.map_or(!published, |s| memo.sees(s));
                    let read = CertRead {
                        unit: UnitName::Fn("f".into()),
                        part,
                        used: true,
                        published,
                        digest: read_digest(&top, part, &mut Writer::default()),
                    };
                    let valid = Digests::default().validate(unit, now, &read, &c);
                    assert_eq!(
                        valid.is_some(),
                        replays,
                        "{part:?}, published {published}, now {}",
                        now.is_some()
                    );
                }
            }
        }
    }

    /// The reader bounds how deep types nest, not how many a certificate holds.
    #[test]
    fn types_nest_boundedly_however_many() {
        let max = crate::syntax::MAX_NESTING;
        let many = vec![Ty::Int; max as usize + 1];
        let mut w = Writer::default();
        many.put(&mut w);
        assert_eq!(Vec::<Ty>::get(&mut Reader::new(&w.0)), Some(many));
        let deep = (0..=max).fold(Ty::Int, |t, _| Ty::Slice(Box::new(t)));
        let mut w = Writer::default();
        deep.put(&mut w);
        assert_eq!(Ty::get(&mut Reader::new(&w.0)), None);
    }

    #[test]
    fn repeated_glue_reads_preserve_order_and_require_the_same_values() {
        let prog = program(
            "struct A: destruct {} drop { () }\nstruct B: destruct {} drop { () }\nfn main() -> Int { 0 }",
        );
        let idx = Index::new(&prog);
        let mut view = View::default();
        let value = (BTreeSet::from(["heap".to_string()]), BTreeSet::new());
        view.glue_end("A", value.clone());
        view.glue_end("B", GlueRegions::default());
        let reads =
            ["A", "B", "A", "A"].map(|s| GlueRead::Cached(s.to_owned(), view.glue_now(s).unwrap()));
        let hits = GlueHits::record(&reads).unwrap();
        let mut w = Writer::default();
        hits.put(&mut w);
        let hits = GlueHits::get(&mut Reader::new(&w.0)).unwrap();
        let replay = hits.replay(&idx, &view).unwrap();
        assert!(replay.iter().map(|r| *r.name()).eq(["A", "B", "A", "A"]));
        view.glue_end("B", value);
        assert!(hits.replay(&idx, &view).is_none());
        assert!(GlueHits::record(&[GlueRead::Start("A".into())]).is_none());
    }

    #[test]
    fn a_literal_that_loses_its_length_omits_only_its_own_check() {
        let prog = program(
            "const N: usize = 4usize;\nfn size(b: &Array[N] u8) -> usize { bytes_len(array_view(b)) }\nfn make() -> usize { let b: Array[N] u8 = array_repeat(0u8, N); size(&b) }\nfn main() -> usize { make() }",
        );
        let (cold, certs) = run_with_records(&prog, None);
        let certs = Certificates::decode(&certs.expect("accepted").encode()).unwrap();
        let warm = check(&prog, Some(&certs));
        assert_eq!(said(&warm), said(&cold));
        assert!(warm.rechecked.contains(&UnitName::Fn("make".into())));
        assert!(!warm.rechecked.contains(&UnitName::Fn("size".into())));
    }

    /// A certificate's reads name units of every kind, which read back as written.
    #[test]
    fn every_unit_kind_reads_back() {
        let kinds = [
            UnitName::Fn("f".into()),
            UnitName::Extern("e".into()),
            UnitName::Handler("h".into()),
            UnitName::Drop("d".into()),
            UnitName::Const("c".into()),
        ];
        let mut w = Writer::default();
        for u in &kinds {
            w.unit(u);
        }
        let mut r = Reader::new(&w.0);
        let back: Vec<UnitName> = std::iter::from_fn(|| r.unit()).collect();
        assert_eq!(back, kinds);
        assert!(r.0.is_empty());
    }

    /// Bytes that are not whole certificates read as none, and a certificate whose recorded
    /// read no longer matches is not replayed: a corrupted entry is a miss, never a verdict.
    #[test]
    fn corrupted_certificates_are_misses() {
        let prog = program(BASE);
        let (cold, certs) = run_with_records(&prog, None);
        let certs = certs.expect("accepted");
        let bytes = certs.encode();
        assert!(Certificates::decode(&bytes[..bytes.len() - 1]).is_none());
        assert!(Certificates::decode(&[&bytes[..], &[0]].concat()).is_none());
        assert!(Certificates::decode(&bytes[1..]).is_none());
        // A damaged result is a miss even for a leaf without any summary reads.
        let mut bad = certs.clone();
        for cs in bad.units.values_mut() {
            for c in cs.iter_mut() {
                let mut d = Cert::clone(c);
                d.result.truncate(1);
                *c = Arc::new(d);
            }
        }
        let warm = check(&prog, Some(&bad));
        assert_eq!(said(&warm), said(&cold));
        assert_eq!(warm.reused, 0);

        let mut stale = certs;
        for cs in stale.units.values_mut() {
            for cert in cs {
                for r in &mut Arc::make_mut(cert).reads {
                    r.digest = digest(&"other");
                }
            }
        }
        let warm = check(&prog, Some(&stale));
        assert_eq!(said(&warm), said(&cold));
        assert!(warm.rechecked.contains(&UnitName::Fn("h".into())));
    }
}
