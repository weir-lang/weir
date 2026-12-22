//! The wire form of `Literals` (what a check gave the nodes a run or lowering reads): the
//! committed facts of std's declared bodies (`embedded`) and the per-user cache's kept checks
//! and certified instance checks (`crate::kept`) write and read it. A type is written as its
//! text with the binders text loses, and written only when it reads back as itself.

use super::Literals;
use crate::syntax::{AnswerKind, Destr, ExprId, IntTy, ItemId, Ty};

/// Lowering looks through a let-bound borrow to find the brand of its owner.
fn borrowed_owner(t: &Option<Ty>) -> bool {
    let Some(mut ty) = t.as_ref() else {
        return false;
    };
    while let Ty::Borrow(_, inner, _) = ty {
        ty = inner;
    }
    // Lowering has substituted type arguments by the time it asks for the brand.
    matches!(ty, Ty::Param(_) | Ty::Owner(_, Some(_), _))
}

/// Both execution engines' facts, excluding let types read only by the metamorphic oracle.
pub(crate) fn run_facts(lits: &Literals) -> Literals {
    Literals {
        widths: lits.widths.clone(),
        f32s: lits.f32s.clone(),
        frames: lits.frames.clone(),
        dyns: lits.dyns.clone(),
        elems: lits.elems.clone(),
        exprs: lits.exprs.clone(),
        lets: lits.lets.clone(),
        entailed: lits.entailed.clone(),
        let_tys: lits
            .let_tys
            .iter()
            .filter(|(_, t)| borrowed_owner(t))
            .map(|(&k, t)| (k, t.clone()))
            .collect(),
    }
}

/// Instance records also need the `let` types: they substitute for a complete unit check.
pub(crate) fn encode_facts(lits: &Literals) -> Option<Vec<u8>> {
    let mut out = Out(Vec::new());
    out.facts(lits)?;
    out.bindings(lits, |_| true)?;
    Some(out.0)
}

/// `lits`' run facts (`run_facts`: the `let` types lowering reads alone) after `head`: what a
/// kept check's entry holds. `None` when a type does not read back as itself.
pub(crate) fn encode_run_facts(head: Vec<u8>, lits: &Literals) -> Option<Vec<u8>> {
    let mut out = Out(head);
    out.facts(lits)?;
    out.bindings(lits, borrowed_owner)?;
    Some(out.0)
}

impl Out {
    fn bindings(&mut self, lits: &Literals, keep: impl Fn(&Option<Ty>) -> bool) -> Option<()> {
        let out = self;
        let mut bindings: Vec<_> = lits.let_tys.iter().filter(|(_, t)| keep(t)).collect();
        bindings.sort();
        out.uint(bindings.len() as u64);
        for (&id, t) in bindings {
            out.id(id);
            out.uint(u64::from(t.is_some()));
            if let Some(t) = t {
                out.ty(t)?;
            }
        }
        Some(())
    }

    fn facts(&mut self, lits: &Literals) -> Option<()> {
        let out = self;
        let mut widths: Vec<_> = lits.widths.iter().collect();
        widths.sort();
        out.uint(widths.len() as u64);
        for (&id, &w) in widths {
            out.id(id);
            out.uint(IntTy::ALL.iter().position(|&t| t == w).expect("a width") as u64);
        }
        let mut f32s: Vec<_> = lits.f32s.iter().copied().collect();
        f32s.sort();
        out.uint(f32s.len() as u64);
        for id in f32s {
            out.id(id);
        }
        let mut frames: Vec<_> = lits.frames.iter().collect();
        frames.sort();
        out.uint(frames.len() as u64);
        for (&id, &arg) in frames {
            out.id(id);
            out.uint(arg as u64);
        }
        let mut dyns: Vec<_> = lits.dyns.iter().collect();
        dyns.sort();
        out.uint(dyns.len() as u64);
        for (&id, tys) in dyns {
            out.id(id);
            out.uint(tys.len() as u64);
            for t in tys {
                out.ty(t)?;
            }
        }
        for table in [&lits.elems, &lits.exprs] {
            let mut entries: Vec<_> = table.iter().collect();
            entries.sort();
            out.uint(entries.len() as u64);
            for (&id, t) in entries {
                out.id(id);
                out.ty(t)?;
            }
        }
        let mut lets: Vec<_> = lits.lets.iter().collect();
        lets.sort();
        out.uint(lets.len() as u64);
        for (&id, region) in lets {
            out.id(id);
            out.text(region);
        }
        let mut entailed: Vec<_> = lits.entailed.iter().collect();
        entailed.sort();
        out.uint(entailed.len() as u64);
        for (&id, &yes) in entailed {
            out.id(id);
            out.uint(u64::from(yes));
        }
        Some(())
    }
}

pub(crate) fn decode_facts(bytes: &[u8]) -> Option<Literals> {
    let mut r = In(bytes);
    let mut lits = r.facts()?;
    for _ in 0..r.uint()? {
        let id = r.id()?;
        let ty = if r.boolean()? { Some(r.ty()?) } else { None };
        lits.let_tys.insert(id, ty);
    }
    r.0.is_empty().then_some(lits)
}

impl In<'_> {
    fn facts(&mut self) -> Option<Literals> {
        let r = self;
        let widths = (0..r.uint()?)
            .map(|_| Some((r.id()?, *IntTy::ALL.get(r.uint()? as usize)?)))
            .collect::<Option<_>>()?;
        let f32s = (0..r.uint()?).map(|_| r.id()).collect::<Option<_>>()?;
        let frames = (0..r.uint()?)
            .map(|_| Some((r.id()?, usize::try_from(r.uint()?).ok()?)))
            .collect::<Option<_>>()?;
        let dyns = (0..r.uint()?)
            .map(|_| {
                let id = r.id()?;
                let tys = (0..r.uint()?).map(|_| r.ty()).collect::<Option<_>>()?;
                Some((id, tys))
            })
            .collect::<Option<_>>()?;
        let elems = (0..r.uint()?)
            .map(|_| Some((r.id()?, r.ty()?)))
            .collect::<Option<_>>()?;
        let exprs = (0..r.uint()?)
            .map(|_| Some((r.id()?, r.ty()?)))
            .collect::<Option<_>>()?;
        let lets = (0..r.uint()?)
            .map(|_| Some((r.id()?, r.text()?.to_string())))
            .collect::<Option<_>>()?;
        let entailed = (0..r.uint()?)
            .map(|_| Some((r.id()?, r.boolean()?)))
            .collect::<Option<_>>()?;
        Some(Literals {
            widths,
            f32s,
            frames,
            dyns,
            elems,
            exprs,
            lets,
            entailed,
            let_tys: Default::default(),
        })
    }
}

/// An entry being written.
struct Out(Vec<u8>);

impl Out {
    /// `n` in LEB128.
    fn uint(&mut self, mut n: u64) {
        while n >= 0x80 {
            self.0.push(n as u8 | 0x80);
            n >>= 7;
        }
        self.0.push(n as u8);
    }

    fn id(&mut self, id: ExprId) {
        self.uint(u64::from(id.item.0));
        self.uint(u64::from(id.local));
    }

    fn text(&mut self, text: &str) {
        self.uint(text.len() as u64);
        self.0.extend_from_slice(text.as_bytes());
    }

    // A type read outside its declaration loses the distinction between a named type,
    // a type parameter and the abstract answer R. Carry those binders beside the text.
    fn ty(&mut self, t: &Ty) -> Option<()> {
        fn binders(out: &mut Out, t: &Ty) {
            match t {
                Ty::Named(..) => out.uint(0),
                Ty::Param(_) => out.uint(1),
                Ty::Answer(k) => {
                    out.uint(2);
                    out.uint(k.destr as u64);
                    for b in [k.copy, k.portable, k.quiet] {
                        out.uint(u64::from(b));
                    }
                }
                _ => {}
            }
            for child in t.children() {
                binders(out, child);
            }
        }
        let start = self.0.len();
        self.text(&format!("{t:#}"));
        binders(self, t);
        let mut r = In(&self.0[start..]);
        (r.ty().as_ref() == Some(t) && r.0.is_empty()).then_some(())
    }
}

/// An entry being read.
struct In<'a>(&'a [u8]);

impl In<'_> {
    fn uint(&mut self) -> Option<u64> {
        let mut n = 0u64;
        for shift in (0..64).step_by(7) {
            let (&b, rest) = self.0.split_first()?;
            self.0 = rest;
            n |= u64::from(b & 0x7f).checked_shl(shift)?;
            if b < 0x80 {
                return Some(n);
            }
        }
        None
    }

    fn id(&mut self) -> Option<ExprId> {
        let item = ItemId(u32::try_from(self.uint()?).ok()?);
        let local = u32::try_from(self.uint()?).ok()?;
        Some(ExprId { item, local })
    }

    fn boolean(&mut self) -> Option<bool> {
        match self.uint()? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }

    fn text(&mut self) -> Option<&str> {
        let n = usize::try_from(self.uint()?).ok()?;
        let (text, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        std::str::from_utf8(text).ok()
    }

    fn ty(&mut self) -> Option<Ty> {
        fn binders(r: &mut In<'_>, t: &mut Ty) -> Option<()> {
            if let Ty::Named(name, _, _) = t {
                match r.uint()? {
                    0 => {}
                    1 => *t = Ty::Param(name.to_string()),
                    2 => {
                        *t = Ty::Answer(AnswerKind {
                            destr: *[Destr::Forget, Destr::Destruct, Destr::Linear]
                                .get(r.uint()? as usize)?,
                            copy: r.boolean()?,
                            portable: r.boolean()?,
                            quiet: r.boolean()?,
                        })
                    }
                    _ => return None,
                }
            }
            for child in t.children_mut() {
                binders(r, child)?;
            }
            Some(())
        }
        let mut ty = crate::syntax::parse_ty_text(self.text()?)?;
        binders(self, &mut ty)?;
        Some(ty)
    }
}
