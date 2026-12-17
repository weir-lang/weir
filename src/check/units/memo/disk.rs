//! Certificates (docs/research/speed.md §9 lever 2): the clean instance checks of an accepted
//! run, kept across processes so a later run over a program with the same declarations replays
//! them as `Reuse::replay` replays an in-memory memo's, the rounds of a cold run exactly.
//!
//! A certificate holds no summary value: it holds the summary as interface text (`render`), kept
//! only when reading the text back (`read_interface`) gives the summary itself, digest for digest,
//! and what the check read as digests: each summary read, each divergence verdict, each
//! drop-glue memo hit. A digest is SHA-256 over a value's derived `Debug` text, which prints every
//! field of every type a summary, a `Reach` or a `GlueRegions` holds, its maps and sets ordered:
//! equal digests are equal values, and a value printed otherwise is only a miss. A replay
//! publishes the summary read back, a real value, so the rounds' cutoff (`==`), the versions and
//! the drop-glue memo step as they did.
//!
//! What a certificate replays is the check of a function only (handlers, drop glue, `const`s and
//! externs have no read-back text), whose diagnostics were none, whose drop-glue reads were hits
//! (a ghost check's entry is a value the memo must be given) and whose residual row reads back.
//! Its key is the program's declarations (`certificate_key`: every item but function bodies, the
//! function declarations as `same_fn` compares them) and its unit's whole item (`unit_key`).

use std::fmt::Write as _;

use super::*;
use crate::sha256::Sha256;

/// The certificates' layout and what their keys hash; bumped when either changes.
const FORMAT: u32 = 1;
const MAGIC: &[u8] = b"weir-certificates\n";

/// The clean checks of an accepted run (`Report::certificates`), by unit.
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
    /// Whether the run may skip the embedded std's `pub fn`s it reaches (the driver's
    /// `embedded`).
    pub(crate) embedded: bool,
}

/// One clean instance check of a function.
#[derive(Clone, Debug)]
struct Cert {
    /// `unit_key` of its unit.
    key: String,
    reads: Vec<CertRead>,
    diverges: Vec<(UnitName, String)>,
    cycles: Vec<(UnitName, UnitName, bool)>,
    /// Each drop-glue memo hit, by struct, with the digest of what it found.
    glue: Vec<(String, String)>,
    reached: Vec<UnitName>,
    /// The summary as interface lines, and its digest.
    lines: Vec<String>,
    out: String,
    /// The residual row as printed (`atoms::parse_row` reads it back).
    residual: String,
    literals: Literals,
}

/// A summary a certified check read: of which unit, whether used and published, and its digest.
#[derive(Clone, Debug)]
struct CertRead {
    unit: UnitName,
    part: view::Part,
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

/// Digests of published summaries by allocation (a summary is read by many checks, hashed
/// once), and of each unit's top (`Checker::top_summary`), a function of its unit, by unit.
#[derive(Default)]
struct Digests<'p> {
    published: RefCell<HashMap<usize, (Arc<InstSummary>, String)>>,
    tops: RefCell<HashMap<Unit<'p>, (Arc<InstSummary>, String)>>,
}

impl<'p> Digests<'p> {
    fn of(&self, s: &Arc<InstSummary>) -> String {
        let key = Arc::as_ptr(s) as usize;
        let mut map = self.published.borrow_mut();
        let (_, d) = map
            .entry(key)
            .or_insert_with(|| (Arc::clone(s), digest(&**s)));
        d.clone()
    }

    /// `unit`'s top and its digest: `top`, made and hashed once per unit.
    fn top(
        &self,
        unit: Unit<'p>,
        top: impl FnOnce() -> Option<Arc<InstSummary>>,
    ) -> Option<(Arc<InstSummary>, String)> {
        if let Some(t) = self.tops.borrow().get(&unit) {
            return Some(t.clone());
        }
        let s = top()?;
        let d = digest(&*s);
        self.tops
            .borrow_mut()
            .insert(unit, (Arc::clone(&s), d.clone()));
        Some((s, d))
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
        const_refs,
        unsafes,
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
    put(const_refs);
    put(unsafes);
    put(interfaces);
    put(absent);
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
            span: _,
        } = c;
        put(&(tparams, effect, effect_span, effect_args, handler, targs));
    }
    let mut bodies = HashSet::new();
    for f in fns {
        let FnDecl {
            public,
            evaluable,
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
        put(&(public, evaluable, test, name, caps, params, ret));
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

/// A residual row as `atoms::parse_row` reads it.
fn row_text(row: &BTreeSet<Atom>) -> String {
    let atoms: Vec<String> = row.iter().map(|a| a.to_string()).collect();
    format!("{{{}}}", atoms.join(", "))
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

    /// `entry` as a certificate, if it is one: a function's check with no diagnostics, whose
    /// drop-glue reads were hits and whose summary and residual row read back as themselves.
    /// `keys` holds each unit's `unit_key`, made once.
    fn certify(
        &self,
        entry: &Entry,
        digests: &Digests<'p>,
        keys: &mut HashMap<Unit<'p>, Option<String>>,
    ) -> Option<Cert> {
        let UnitName::Fn(_) = &*entry.unit else {
            return None;
        };
        if !entry.diags.is_empty() {
            return None;
        }
        let unit = entry.unit.resolve(&self.idx)?;
        let Unit::Fn(n) = unit else { return None };
        let f = self.idx.fn_decl(n)?;
        let item = self.item_interface(unit, &entry.summary)?;
        let lines: Vec<String> = item.lines.into_iter().map(|l| l.text).collect();
        let read: Vec<&str> = lines.iter().map(String::as_str).collect();
        let back = self.read_interface(f, &read).ok()?;
        let out = digests.of(&entry.summary);
        if digest(&back.summary) != out {
            return None;
        }
        let residual = row_text(&entry.residual);
        if digest(&parse_row(&residual)?) != digest(&entry.residual) {
            return None;
        }
        let glue = (entry.glue.iter())
            .map(|g| match g {
                GlueRead::Cached(s, v) => Some((s.clone(), digest(v))),
                GlueRead::Start(_) | GlueRead::End(..) => None,
            })
            .collect::<Option<_>>()?;
        let key = (keys.entry(unit))
            .or_insert_with(|| unit_key(&self.idx, unit))
            .clone()?;
        let mut reads = Vec::with_capacity(entry.summaries.len());
        for r in &entry.summaries {
            // An unpublished read is its unit's top, hashed once per unit.
            let digest = match r.published {
                true => digests.of(&r.summary),
                false => {
                    let u = r.unit.resolve(&self.idx)?;
                    digests.top(u, || Some(Arc::clone(&r.summary)))?.1
                }
            };
            reads.push(CertRead {
                unit: (*r.unit).clone(),
                used: r.used,
                part: r.part,
                published: r.published,
                digest,
            });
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
            lines,
            out,
            residual,
            literals: entry.literals.clone(),
        })
    }
}

impl Certificates {
    /// The certificates of `memo`'s checks, a run over a program of declarations `key`
    /// (`certificate_key`) reported clean, checked with `c`.
    pub(in crate::check) fn of(memo: &Memo, key: &str, c: &Checker) -> Certificates {
        let digests = Digests::default();
        let mut keys = HashMap::new();
        let mut units: BTreeMap<UnitName, Vec<Arc<Cert>>> = BTreeMap::new();
        // `replay_last` records the very same entry again for progress and dependency order.
        let mut seen = HashSet::new();
        for e in &memo.entries {
            if seen.insert(Arc::as_ptr(e))
                && let Some(cert) = c.certify(e, &digests, &mut keys)
            {
                units
                    .entry((*e.unit).clone())
                    .or_default()
                    .push(Arc::new(cert));
            }
        }
        Certificates {
            env: key.to_string(),
            finite: memo.finite,
            units,
        }
    }

    /// How many checks they certify.
    pub(crate) fn len(&self) -> usize {
        self.units.values().map(Vec::len).sum()
    }

    /// The certificates as bytes, their literals written by `facts`.
    pub(crate) fn encode(&self, facts: impl Fn(&Literals) -> Option<Vec<u8>>) -> Vec<u8> {
        let mut w = Writer(MAGIC.to_vec());
        w.u32(FORMAT);
        w.str(&self.env);
        w.u32(u32::from(self.finite));
        // A certificate whose literals `facts` cannot write is left out, the rest kept.
        let count_at = w.0.len();
        w.u32(0);
        let mut kept = 0u32;
        for (unit, certs) in &self.units {
            for c in certs {
                let Some(literals) = facts(&c.literals) else {
                    continue;
                };
                kept += 1;
                w.unit(unit);
                w.str(&c.key);
                w.u32(c.reads.len() as u32);
                for r in &c.reads {
                    w.unit(&r.unit);
                    w.u32(u32::from(r.used) | u32::from(r.published) << 1 | (r.part as u32) << 2);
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
                    w.u32(u32::from(*same));
                }
                w.u32(c.glue.len() as u32);
                for (s, d) in &c.glue {
                    w.str(s);
                    w.str(d);
                }
                w.u32(c.reached.len() as u32);
                for u in &c.reached {
                    w.unit(u);
                }
                w.u32(c.lines.len() as u32);
                for l in &c.lines {
                    w.str(l);
                }
                w.str(&c.out);
                w.str(&c.residual);
                w.bytes(&literals);
            }
        }
        w.0[count_at..count_at + 4].copy_from_slice(&kept.to_le_bytes());
        w.0
    }

    /// Certificates `encode` wrote, their literals read by `facts`; `None` for any other bytes.
    pub(crate) fn decode(
        bytes: &[u8],
        facts: impl Fn(&[u8]) -> Option<Literals>,
    ) -> Option<Certificates> {
        let mut r = Reader(bytes.strip_prefix(MAGIC)?);
        if r.u32()? != FORMAT {
            return None;
        }
        let env = r.str()?;
        let finite = r.u32()? != 0;
        let mut units: BTreeMap<UnitName, Vec<Arc<Cert>>> = BTreeMap::new();
        for _ in 0..r.u32()? {
            let unit = r.unit()?;
            let key = r.str()?;
            let reads = r.list(|r| {
                let unit = r.unit()?;
                let flags = r.u32()?;
                Some(CertRead {
                    unit,
                    used: flags & 1 != 0,
                    part: match flags >> 2 {
                        0 => view::Part::Whole,
                        1 => view::Part::Pools,
                        2 => view::Part::Lends,
                        _ => return None,
                    },
                    published: flags & 2 != 0,
                    digest: r.str()?,
                })
            })?;
            let diverges = r.list(|r| Some((r.unit()?, r.str()?)))?;
            let cycles = r.list(|r| Some((r.unit()?, r.unit()?, r.u32()? != 0)))?;
            let glue = r.list(|r| Some((r.str()?, r.str()?)))?;
            let reached = r.list(Reader::unit)?;
            let lines = r.list(Reader::str)?;
            let out = r.str()?;
            let residual = r.str()?;
            let literals = facts(r.bytes()?)?;
            units.entry(unit).or_default().push(Arc::new(Cert {
                key,
                reads,
                diverges,
                cycles,
                glue,
                reached,
                lines,
                out,
                residual,
                literals,
            }));
        }
        r.0.is_empty()
            .then_some(Certificates { env, finite, units })
    }
}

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

struct Reader<'b>(&'b [u8]);

impl<'b> Reader<'b> {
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
pub(in crate::check) struct Disk<'p> {
    certs: HashMap<Unit<'p>, Vec<Arc<Cert>>>,
    digests: Digests<'p>,
}

impl<'p> Disk<'p> {
    /// `certs` as a run over `idx`'s program, of key `key`, may replay them: none when they
    /// certify other declarations.
    pub(in crate::check) fn new(certs: &Certificates, key: &str, idx: &Index<'p>) -> Option<Self> {
        if certs.env != key || certs.finite != idx.finite() {
            return None;
        }
        let mut out = HashMap::new();
        for (name, cs) in &certs.units {
            let Some(unit) = name.resolve(idx) else {
                continue;
            };
            let Some(key) = unit_key(idx, unit) else {
                continue;
            };
            let kept: Vec<Arc<Cert>> = (cs.iter()).filter(|c| c.key == key).cloned().collect();
            if !kept.is_empty() {
                out.insert(unit, kept);
            }
        }
        Some(Disk {
            certs: out,
            digests: Digests::default(),
        })
    }

    /// The first certified check of `unit` that would read now what it read (as
    /// `Reuse::replay`), as the check it stands for: its summary read back from its text.
    pub(in crate::check) fn replay(
        &self,
        unit: Unit<'p>,
        view: &View<'p>,
        c: &Checker<'p>,
    ) -> Option<driver::UnitCheck<'p>> {
        let certs = self.certs.get(&unit)?;
        certs
            .iter()
            .find_map(|cert| self.replay_one(cert, unit, view, c))
    }

    fn replay_one(
        &self,
        cert: &Cert,
        unit: Unit<'p>,
        view: &View<'p>,
        c: &Checker<'p>,
    ) -> Option<driver::UnitCheck<'p>> {
        let idx = &c.idx;
        let mut summaries = Vec::with_capacity(cert.reads.len());
        for r in &cert.reads {
            let u = r.unit.resolve(idx)?;
            let now = view.instance_of(u).and_then(|id| view.summary(id));
            let (summary, d) = match (now, r.published) {
                (Some(s), true) => (Arc::clone(s), self.digests.of(s)),
                (None, false) => (self.digests).top(u, || c.top_summary(u).map(Arc::new))?,
                _ => return None,
            };
            if d != r.digest {
                return None;
            }
            summaries.push(SummaryRead {
                unit: u,
                part: r.part,
                published: r.published,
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
        let mut glue = Vec::with_capacity(cert.glue.len());
        for (s, d) in &cert.glue {
            let s = idx.struct_decl(s)?.name.as_str();
            let now = view.glue_now(s)?;
            if digest(&now) != *d {
                return None;
            }
            glue.push(GlueRead::Cached(s, now));
        }
        let reached = (cert.reached.iter())
            .map(|u| u.resolve(idx))
            .collect::<Option<_>>()?;
        let Unit::Fn(n) = unit else { return None };
        let lines: Vec<&str> = cert.lines.iter().map(String::as_str).collect();
        let summary = c.read_interface(idx.fn_decl(n)?, &lines).ok()?.summary;
        if digest(&summary) != cert.out {
            return None;
        }
        let residual = parse_row(&cert.residual)?;
        Some(driver::UnitCheck {
            summary,
            diags: Vec::new(),
            residual,
            literals: cert.literals.clone(),
            reads: Reads::replayed(summaries, diverges, cycles, glue, reached),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A program's check, cold or replaying `certs` (of its own key).
    fn check(prog: &Program, certs: Option<&Certificates>) -> Report {
        let key = certificate_key(prog);
        let persisted = Persisted {
            key: &key,
            certs,
            embedded: false,
        };
        crate::check::report_certified(prog, None, &persisted, None).expect("uncancelled")
    }

    fn program(src: &str) -> Program {
        crate::Analysis::new("t.w", src)
            .into_program()
            .expect("parses")
    }

    /// What a report says, value for value: its diagnostics, literals and every summary.
    fn said(r: &Report) -> (Vec<String>, Literals, Vec<(UnitName, String)>) {
        let diags = r.diags.iter().map(|d| format!("{d:?}")).collect();
        let summaries = (r.summaries.iter())
            .map(|(u, s)| (u.clone(), digest(&*s.0.summary)))
            .collect();
        (diags, r.literals.clone(), summaries)
    }

    /// Literals by number into `store`: what the cache's own encoding does, in memory.
    fn encode(c: &Certificates, store: &RefCell<Vec<Literals>>) -> Vec<u8> {
        c.encode(|l| {
            let mut s = store.borrow_mut();
            s.push(l.clone());
            Some(((s.len() - 1) as u32).to_le_bytes().to_vec())
        })
    }

    fn decode(b: &[u8], store: &RefCell<Vec<Literals>>) -> Option<Certificates> {
        Certificates::decode(b, |b| {
            let at = u32::from_le_bytes(b.try_into().ok()?) as usize;
            store.borrow().get(at).cloned()
        })
    }

    const BASE: &str = "fn f(x: Int) -> Int { x +% 1 }\nfn g(x: Int) -> Int { f(x) *% 2 }\nfn h() -> Int { g(3) }\nfn k(y: Int) -> Int { let z = 7; y +% z }\nfn main() -> Int { h() +% f(1) +% k(2) }";

    /// An accepted program's certificates, written and read back, replay every check its cold
    /// run made: the replaying run reports what the cold one does and checks nothing again.
    #[test]
    fn a_certified_run_replays_its_cold_check() {
        let prog = program(BASE);
        let cold = check(&prog, None);
        assert!(cold.diags.is_empty());
        let certs = cold
            .certificates(&prog, &certificate_key(&prog))
            .expect("accepted");
        assert!(certs.len() >= 5, "{} certificates", certs.len());
        let store = RefCell::default();
        let read = decode(&encode(&certs, &store), &store).expect("reads back");
        let warm = check(&prog, Some(&read));
        assert_eq!(said(&warm), said(&cold));
        assert!(warm.rechecked.is_empty(), "rechecked {:?}", warm.rechecked);
        assert_eq!(warm.reused, cold.rechecked.len());
    }

    /// A body edit keeps the declarations' key: the edited function is checked again and every
    /// check whose reads are unchanged replays, the report the edited program's cold one.
    #[test]
    fn a_body_edit_replays_the_checks_it_leaves_unread() {
        let old = program(BASE);
        let certs = check(&old, None)
            .certificates(&old, &certificate_key(&old))
            .expect("accepted");
        for (edit, now) in [("x +% 1", "x +% 3"), ("let z = 7;", "let z = 70000;")] {
            let new = program(&BASE.replacen(edit, now, 1));
            assert_eq!(certificate_key(&old), certificate_key(&new), "{now}");
            let warm = check(&new, Some(&certs));
            assert_eq!(said(&warm), said(&check(&new, None)), "{now}");
            assert!(!warm.rechecked.is_empty() && warm.reused > 0, "{now}");
            assert!(
                !warm.rechecked.contains(&UnitName::Fn("h".into())),
                "{now}: rechecked {:?}",
                warm.rechecked
            );
        }
    }

    /// A declaration edit changes the key, and certificates of another key replay nothing; a
    /// program whose edit makes it rejected reports as its cold check does.
    #[test]
    fn a_declaration_edit_replays_nothing() {
        let old = program(BASE);
        let certs = check(&old, None)
            .certificates(&old, &certificate_key(&old))
            .expect("accepted");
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
            embedded: false,
        };
        let forced = crate::check::report_certified(&new, None, &persisted, None).expect("run");
        assert_eq!(said(&forced), said(&check(&new, None)));
    }

    /// Bytes that are not whole certificates read as none, and a certificate whose recorded
    /// read no longer matches is not replayed: a corrupted entry is a miss, never a verdict.
    #[test]
    fn corrupted_certificates_are_misses() {
        let prog = program(BASE);
        let cold = check(&prog, None);
        let certs = cold
            .certificates(&prog, &certificate_key(&prog))
            .expect("accepted");
        let store = RefCell::default();
        let bytes = encode(&certs, &store);
        assert!(decode(&bytes[..bytes.len() - 1], &store).is_none());
        assert!(decode(&[&bytes[..], &[0]].concat(), &store).is_none());
        assert!(decode(&bytes[1..], &store).is_none());
        // Literals `facts` cannot write leave out their certificate alone.
        let first = std::cell::Cell::new(true);
        let partial = certs.encode(|l| match first.replace(false) {
            true => None,
            false => {
                let mut s = store.borrow_mut();
                s.push(l.clone());
                Some(((s.len() - 1) as u32).to_le_bytes().to_vec())
            }
        });
        let read = decode(&partial, &store).expect("reads back");
        assert_eq!(read.len(), certs.len() - 1);
        assert_eq!(said(&check(&prog, Some(&read))), said(&cold));
        // Every digest of every certificate damaged: each is a miss, the report the cold one.
        let mut bad = certs.clone();
        for cs in bad.units.values_mut() {
            for c in cs.iter_mut() {
                let mut d = Cert::clone(c);
                for r in &mut d.reads {
                    r.digest = digest(&"other");
                }
                d.out = digest(&"other");
                *c = Arc::new(d);
            }
        }
        let warm = check(&prog, Some(&bad));
        assert_eq!(said(&warm), said(&cold));
        assert_eq!(warm.reused, 0);
    }
}
