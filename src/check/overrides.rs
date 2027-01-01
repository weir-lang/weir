//! R-Override: a `canon` declaration's braces name, for functions generic in its trait's
//! arguments, the ones that run where it serves them. Each is held to the declaration of what it
//! runs for, which is all a caller was checked against: its signature where the declaration is
//! checked, its interface at the end of its own unit.

use super::declared::{Declared, below};
use super::index::trait_cap;
use super::*;

/// A region of a trait argument while `f`'s types are compared with `g`'s, whose own region
/// parameter it is. No source spells it.
fn held_region(i: usize) -> String {
    format!("'{i}")
}

/// What `f`'s declaration says where a `canon` declaration serves its trait's arguments.
struct Served {
    /// `f`'s type parameters at `g`'s types.
    sub: Vec<(String, Ty)>,
    /// The region parameter of `g` each region of the trait's arguments is.
    regions: BTreeMap<String, String>,
}

impl Served {
    fn ty(&self, t: &Ty) -> Ty {
        let named = |r: &str| (self.regions.get(r)).map_or_else(|| r.to_string(), String::clone);
        t.subst_ty(&self.sub).map_regions(&named)
    }

    fn args(&self, ts: &[(Ty, Span)]) -> Vec<(Ty, Span)> {
        ts.iter().map(|(t, s)| (self.ty(t), *s)).collect()
    }

    fn cap(&self, c: &CapParam) -> CapParam {
        CapParam {
            effect_args: self.args(&c.effect_args),
            ..c.clone()
        }
    }
}

/// `c`'s text, its bound included.
fn cap_text(c: &CapParam) -> String {
    let reserve = if c.reserve { "reserve " } else { "" };
    format!("{reserve}{}: {}{}", c.name, sigtext::cap_eff(c), c.bound)
}

impl<'p> Checker<'p> {
    /// The functions of `c`'s braces against what they run for (clauses 2–4 and 7).
    pub(super) fn check_overrides(&mut self, c: &'p CanonDecl) {
        for (i, o) in c.overrides.iter().enumerate() {
            let missing = [&o.provided, &o.by].map(|n| self.idx.fn_decl(n).ok_or(n));
            let (f, g) = match missing {
                [Ok(f), Ok(g)] => (f, g),
                [Err(n), _] | [_, Err(n)] => {
                    self.err(Rule::Name, o.span, format!("unknown function `{n}`"));
                    continue;
                }
            };
            if c.overrides[..i].iter().any(|x| x.provided == o.provided) {
                let msg = format!("`{}` is given two functions here", f.name);
                self.err(Rule::Override, o.span, msg);
                continue;
            }
            // A header's was judged with its body, in its own package.
            if self.idx.opaque(&g.name) {
                continue;
            }
            match self.served(c, f, g) {
                Ok(s) => self.check_served(f, g, &s, o),
                Err(msg) => self.err(Rule::Override, g.span, msg),
            }
        }
    }

    /// `f`'s type parameters where `c` serves its trait's arguments, `g` running for it.
    fn served(&self, c: &CanonDecl, f: &FnDecl, g: &FnDecl) -> Result<Served, String> {
        let effect = self.idx.effect_decl(&c.effect);
        let n = effect.map_or(0, |e| TypeParam::types(&e.tparams).count());
        let of: Vec<&TypeParam> = TypeParam::types(&f.tparams).collect();
        let by: Vec<&TypeParam> = TypeParam::types(&g.tparams).collect();
        let own = TypeParam::types(&c.tparams).count();
        let first: Vec<Ty> = (of.iter().take(n))
            .map(|p| Ty::Param(p.name.clone()))
            .collect();
        let takes = |c: &CapParam| c.effect_args.iter().map(|(t, _)| t).eq(&first);
        let bounded = |p: &&TypeParam| {
            let rest = |b: &CanonBound| b.args.iter().map(|(t, _)| t).eq(first.iter().skip(1));
            (p.bound.canon.iter()).any(|b| b.effect == c.effect && rest(b))
        };
        let of_trait = match trait_cap(f, &c.effect) {
            Some(i) => takes(&f.caps[i]),
            None => of.first().is_some_and(bounded),
        };
        if !of_trait || of.len() < n {
            return Err(format!(
                "`{}` is no function that takes a canonical `{}` at its first type parameters",
                f.name, c.effect
            ));
        }
        if by.len() != own + of.len() - n {
            return Err(format!(
                "`{}` takes {} type parameters, and running for `{}` it takes {}: the declaration's, then those `{}` has of its own",
                g.name,
                by.len(),
                f.name,
                own + of.len() - n,
                f.name
            ));
        }
        // The declaration's parameters as `g` names them, its regions apart.
        let named = |p: &TypeParam| Ty::Param(p.name.clone());
        let theirs: Vec<(String, Ty)> = (TypeParam::types(&c.tparams).zip(&by))
            .map(|(p, q)| (p.name.clone(), named(q)))
            .collect();
        // It runs wherever the declaration serves, so it asks no more of them than that does.
        let text = |p: &TypeParam| {
            let mut p = p.clone();
            p.name = "#".into();
            for c in &mut p.bound.canon {
                for (t, _) in &mut c.args {
                    *t = t.subst_ty(&theirs);
                }
            }
            print::tparams(&[p])
        };
        if let Some((p, q)) =
            (TypeParam::types(&c.tparams).zip(&by)).find(|(p, q)| text(p) != text(q))
        {
            return Err(format!(
                "`{}` bounds its type parameter `{}` otherwise than the declaration bounds `{}`: it runs wherever the declaration serves",
                g.name, q.name, p.name
            ));
        }
        let next = std::cell::Cell::new(0);
        let apart = |r: &str| match r == AMBIENT {
            true => held_region(next.replace(next.get() + 1)),
            false => r.to_string(),
        };
        let at = c
            .effect_args
            .iter()
            .map(|(t, _)| t.map_regions(&apart).subst_ty(&theirs));
        let own_of = by[own..].iter().map(|q| named(q));
        let sub: Vec<(String, Ty)> = (of.iter().map(|p| p.name.clone()))
            .zip(at.chain(own_of))
            .collect();
        // The first place `g` writes each says which parameter of its it is.
        let mut s = Served {
            sub,
            regions: BTreeMap::new(),
        };
        let theirs = |t: &Param| t.ty.clone();
        let tys = f.params.iter().map(theirs).chain([f.ret.clone()]);
        let mine = g.params.iter().map(theirs).chain([g.ret.clone()]);
        let mut found = Vec::new();
        for (t, u) in tys.zip(mine) {
            let t = t.subst_ty(&s.sub);
            let mut pairs = Vec::new();
            t.region_pairs(&u, &|_| false, &mut pairs);
            found.extend(
                pairs
                    .into_iter()
                    .map(|(a, b)| (a.to_string(), b.to_string())),
            );
        }
        let region_param =
            |r: &str| (g.tparams.iter()).any(|p| p.bound.sort == ParamSort::Region && p.name == r);
        for (a, b) in found.into_iter().filter(|(a, _)| a.starts_with('\'')) {
            let taken = s.regions.iter().any(|(x, y)| *y == b && *x != a);
            if !region_param(&b) || taken {
                return Err(format!(
                    "`{}` fixes a region of `{}`'s arguments to `{b}`, where a caller of `{}` has one of any: give each a region parameter of its own",
                    g.name, c.effect, f.name
                ));
            }
            s.regions.entry(a).or_insert(b);
        }
        Ok(s)
    }

    /// Clauses 3 and 4, part by part, then 7: `g` is declared as `f` is at `s`.
    fn check_served(&mut self, f: &FnDecl, g: &FnDecl, s: &Served, o: &Override) {
        let (name, by) = (&f.name, &g.name);
        let as_is = |what: &str, want: String, got: String| {
            format!("`{by}` runs for `{name}`, whose {what} here is `{want}`, not `{got}`")
        };
        let named = |c: &CapParam| c.effect.clone();
        for c in &g.caps {
            let has = |cs: &[CapParam]| cs.iter().filter(|x| x.effect == c.effect).count();
            if has(&g.caps) > has(&f.caps) {
                let msg = format!(
                    "`{by}` performs `{}`, and `{name}`, which it runs for, does not: a caller of `{name}` supplies what `{name}` declares",
                    named(c)
                );
                self.err(Rule::Override, c.span, msg);
                return;
            }
        }
        let caps: Vec<String> = f.caps.iter().map(|c| cap_text(&s.cap(c))).collect();
        let mine: Vec<String> = g.caps.iter().map(cap_text).collect();
        let at = |c: Option<&CapParam>| c.map_or(g.span, |c| c.span);
        if let Some(i) = first_difference(&caps, &mine) {
            let shown = |v: &[String]| v.get(i).cloned().unwrap_or_else(|| "none".into());
            let msg = as_is("capability", shown(&caps), shown(&mine));
            self.err(Rule::Override, at(g.caps.get(i)), msg);
            return;
        }
        if f.params.len() != g.params.len() {
            let msg = format!(
                "`{by}` takes {} parameters, and `{name}`, which it runs for, takes {}",
                g.params.len(),
                f.params.len()
            );
            self.err(Rule::Override, g.span, msg);
            return;
        }
        let shown = |p: &Param| format!("{}: {}", p.name, print::param_ty(p));
        for (p, q) in f.params.iter().zip(&g.params) {
            let want = shown(&Param {
                ty: s.ty(&p.ty),
                ..p.clone()
            });
            let got = shown(q);
            if want != got {
                self.err(Rule::Override, q.span, as_is("parameter", want, got));
                return;
            }
        }
        let limits = [f, g].map(|f| self.idx.fn_bound(&f.name).filter(|_| f.limit.is_some()));
        let ret = |t: &Ty, l| print::ret_with_limit(t, l).to_string();
        let (want, got) = (ret(&s.ty(&f.ret), limits[0]), ret(&g.ret, limits[1]));
        if want != got {
            let (want, got) = (
                ret(&s.ty(&f.ret).without_origins(), limits[0]),
                ret(&g.ret.without_origins(), limits[1]),
            );
            let msg = match want == got {
                true => format!(
                    "`{by}` runs for `{name}`, whose result borrows other arguments than `{got}` here"
                ),
                false => as_is("result", want, got),
            };
            self.err(Rule::Override, g.ret_span, msg);
            return;
        }
        let bounds = |f: &FnDecl, s: Option<&Served>, from: usize| -> Vec<String> {
            (TypeParam::types(&f.tparams).skip(from))
                .enumerate()
                .map(|(i, p)| {
                    let mut p = p.clone();
                    p.name = format!("#{i}");
                    if let Some(s) = s {
                        for c in &mut p.bound.canon {
                            c.args = s.args(&c.args);
                        }
                    }
                    print::tparams(&[p])
                })
                .collect()
        };
        let own = TypeParam::types(&g.tparams).count();
        let theirs = TypeParam::types(&f.tparams).count();
        let n = (self.idx.overriding(name))
            .and_then(|c| self.idx.effect_decl(&c.effect))
            .map_or(0, |e| TypeParam::types(&e.tparams).count());
        let want = bounds(f, Some(s), n);
        let got = bounds(g, None, own - (theirs - n));
        if let Some(i) = first_difference(&want, &got) {
            let msg = as_is("type parameter", want[i].clone(), got[i].clone());
            self.err(Rule::Override, g.span, msg);
            return;
        }
        let facts = |rs: &[Require]| -> Vec<String> {
            rs.iter()
                .map(|r| print::require_text(&r.folded()))
                .collect()
        };
        let (asked, asks) = (facts(&f.requires), facts(&g.requires));
        if let Some(i) = asks.iter().position(|r| !asked.contains(r)) {
            let msg = format!(
                "`{by}` requires `{}`, which `{name}` does not ask of a caller",
                asks[i]
            );
            self.err(Rule::Override, g.requires[i].span, msg);
            return;
        }
        let facts = |es: &[Ensure]| -> Vec<String> {
            let folded = |e: &Ensure| Ensure {
                guard: e.guard.clone(),
                fact: e.fact.folded(),
            };
            (es.iter().map(|e| print::ensure_text(&folded(e)))).collect()
        };
        let (told, tells) = (facts(&f.ensures), facts(&g.ensures));
        if let Some(e) = told.iter().find(|e| !tells.contains(e)) {
            let msg = format!("`{by}` does not ensure `{e}`, which `{name}` tells its callers");
            self.err(Rule::Override, g.span, msg);
            return;
        }
        if f.public != g.public || g.is_unsafe || g.test || g.export.is_some() {
            let msg = format!("`{by}` is declared `pub` where `{name}` is, and is no root");
            self.err(Rule::Override, o.span, msg);
            return;
        }
        if let Some(why) = self.unknown(f, &s.sub[..n], s) {
            let msg = format!("`{by}` may not run for `{name}`: {why}");
            self.err(Rule::Override, g.span, msg);
        }
    }

    /// Clause 7: a caller of `f` took what a call does by a value of the trait's arguments for
    /// what a clause of the trait may, which keeps and answers no borrow unsaid; `g` knows them.
    /// Which of them, `args`, it knows more of, and why that is refused.
    fn unknown(&self, f: &FnDecl, args: &[(String, Ty)], s: &Served) -> Option<String> {
        let met = facts::met_tparams(&self.idx, &Callee::of_fn(f)).seen;
        let tys = || f.params.iter().map(|p| &p.ty).chain([&f.ret]);
        args.iter().find_map(|(p, t)| {
            let t = s.ty(t);
            let name = &f.name;
            if self.borrows_concretely(&t) {
                return Some(format!(
                    "`{t}` holds a borrow, and a caller of `{name}` was told of none that it keeps there or answers"
                ));
            }
            let named = tys().any(|x| tywalk::names_ty_param(x, std::slice::from_ref(p)));
            (named && !met.contains(p)).then(|| {
                format!(
                    "no op of the trait takes `{t}`, so a caller of `{name}` took it to do nothing by one"
                )
            })
        })
    }

    /// Clause 5, at the end of `g`'s unit: what its body does (`s`) is within what a caller of
    /// each function it runs for reads.
    pub(super) fn check_override_interface(&mut self, g: Callee<'p>, s: &InstSummary) {
        let Some(by) = self.idx.fn_decl(g.name) else {
            return;
        };
        for (c, o) in self.idx.runs_for(g.name).to_vec() {
            // A capability of its own is told where it is declared.
            let Some(f) = (self.idx.fn_decl(&o.provided)).filter(|f| f.caps.len() == by.caps.len())
            else {
                continue;
            };
            let Ok(at) = self.served(c, f, by) else {
                continue;
            };
            // One refused for what it knows is not told what else it does.
            let n = (self.idx.effect_decl(&c.effect))
                .map_or(0, |e| TypeParam::types(&e.tparams).count());
            if self.unknown(f, &at.sub[..n], &at).is_some() {
                continue;
            }
            let of = Callee::of_fn(f);
            let theirs = self.callee_summary(of, g.span);
            let told = self.told_at(&at, &theirs);
            let (mine, all) = (self.idx.body_reach(g.unit), self.idx.reach(of.unit));
            let start = self.declared_bounds(g);
            // A capability its signature admits, and so any `f` is supplied, it takes.
            let narrowed = (s.bounds.iter().zip(&start).zip(&theirs.bounds))
                .position(|((b, start), of)| b != start && !b.admits(of));
            let part = |summary: &InstSummary, ambient: &Reach| {
                Declared::unbounded(summary.clone(), (*ambient.ambient).clone())
            };
            // At its own types it may leave nothing in some parameters that the other's hide.
            let mut does = s.clone();
            let (speaks, _) = self.told_stores(by, s);
            for i in told.gains.keys().filter(|i| !speaks.contains_key(i)) {
                does.gains.insert(*i, BTreeSet::new());
            }
            let within = below(&part(&does, &mine), &part(&told, &all));
            if within && narrowed.is_none() {
                continue;
            }
            let lines = |c: &Self, s: &InstSummary| -> Vec<String> {
                (c.item_interface(g.unit, s).into_iter())
                    .flat_map(|i| i.lines)
                    .map(|l| l.text)
                    .collect()
            };
            let known = lines(self, &told);
            let mut over: Vec<String> = (lines(self, s).into_iter())
                .filter(|l| !known.contains(l) && !l.starts_with("bound "))
                .collect();
            over.retain(|l| ifacetext::ambient_line(l).is_none());
            let atoms = mine.ambient.iter().filter(|a| !all.ambient.contains(*a));
            over.extend(atoms.map(|a| match a.as_str() {
                DIVERGE => "may diverge".to_string(),
                a => format!("runs `{a}` with no capability"),
            }));
            if let Some(i) = narrowed {
                over.push(format!("needs more of `{}`", g.caps[i].name));
            }
            let shown: Vec<String> = over.iter().map(|l| format!("`{l}`")).collect();
            let told = match self.idx.program().interfaces.entries.contains_key(&f.name) {
                true => "; they read its committed entry, which its author may widen",
                false => "",
            };
            let msg = format!(
                "`{}` does more than `{}`, which it runs for, tells its callers: {}{told}",
                g.name,
                f.name,
                shown.join(", ")
            );
            self.err(Rule::Override, g.span, msg);
        }
    }

    /// `s`, the summary callers of a function read, where `at` serves its trait's arguments: in
    /// the type parameters and regions of what runs there.
    fn told_at(&mut self, at: &Served, s: &InstSummary) -> InstSummary {
        let mut out = s.clone();
        let sub: Vec<(String, Ty)> = (at.sub.iter())
            .map(|(n, t)| (n.clone(), at.ty(t)))
            .collect();
        let stored = |c: &Self, set: &BTreeSet<Storage>| -> BTreeSet<Storage> {
            (set.iter())
                .flat_map(|g| match g {
                    Storage::Param(t) => c.param_storage(&sub, t),
                    g => BTreeSet::from([g.clone()]),
                })
                .collect()
        };
        out.puts = stored(self, &s.puts);
        for c in out.callbacks.iter_mut().flatten() {
            c.given_puts = stored(self, &c.given_puts);
        }
        // Everything written ends every loan there, those into its shape too.
        let whole = s.writes.iter().filter(|(_, w)| **w == Footprint::All);
        out.moves.extend(whole.map(|(i, _)| *i));
        out.beside_tasks = tasks::beside_at(&s.beside_tasks, |g| {
            stored(self, &BTreeSet::from([g.clone()]))
        });
        let mut destroyed: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
        for (n, t) in &sub {
            destroyed.insert(n, self.destroyed_within(t));
        }
        let within = |n: &String| destroyed.get(n.as_str()).cloned().unwrap_or_default();
        out.destroys = s.destroys.iter().flat_map(within).collect();
        out.stores = BTreeMap::new();
        for (n, rs) in &s.stores {
            for t in within(n) {
                out.stores.entry(t).or_default().extend(rs.iter().cloned());
            }
        }
        out
    }
}

/// The first place `a` and `b` differ at.
fn first_difference(a: &[String], b: &[String]) -> Option<usize> {
    let n = a.len().max(b.len());
    (0..n).find(|&i| a.get(i) != b.get(i))
}
