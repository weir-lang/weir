//! The declarations check (`check_declarations`): names, kinds, links, foreign and root
//! handlers, bounds and signatures of every item, before any body. One check per program,
//! above the walk, whose type and well-formedness checks it calls.

use super::*;
use ctypes::CClass;
use std::collections::hash_map::Entry;
use unit::InsideSite;

/// What an item says a C symbol of the program is, on which all that name it agree (W-Link
/// clause 3).
#[derive(PartialEq)]
enum Linked<'p> {
    /// A function, by its C type.
    Function(Vec<CClass>),
    /// Storage of one type, a thread's own or not.
    Storage(&'p Ty, bool),
}

/// `tps` with every type parameter at `forget`: R-Kinds clause 3 at the declaration judges a
/// field or payload by what it is whatever the arguments (clause 5 joins the rest per instance).
fn at_forget(tps: &[TypeParam]) -> Vec<TypeParam> {
    (tps.iter().cloned())
        .map(|mut tp| {
            tp.bound.destr = Some(Destr::Forget);
            tp
        })
        .collect()
}

impl<'p> Checker<'p> {
    /// W-Name: a name declared twice in one list would be shadowed silently. Covers fields,
    /// parameters, capability parameters, clauses and bounds (prelude ones included).
    fn check_unique_names(&mut self) {
        let prog = self.idx.program();
        for h in &prog.handlers {
            let Some(r) = &h.attrs.region_from else {
                continue;
            };
            let msg = match h.caps.iter().find(|c| c.name == *r) {
                None => format!("`region {r}` names no capability parameter of `{}`", h.name),
                Some(c) if !self.idx.role(&c.effect).allocator() => format!(
                    "`region {r}` names `{r}: {}`, which serves no region: only an `Alloc` or `Free` does",
                    c.effect
                ),
                Some(_) => continue,
            };
            self.err(Rule::Name, h.span, msg);
        }
        let params = |ps: &'p [Param]| ps.iter().map(|p| (p.name.as_str(), p.span));
        let caps = |ps: &'p [CapParam]| ps.iter().map(|p| (p.name.as_str(), p.span));
        let tps = |ps: &'p [TypeParam]| ps.iter().map(|p| (p.name.as_str(), p.span));
        // A region parameter binds in the values' namespace, so a call reads a signature's
        // regions by spelling only while its binders are spelled apart (R-Home clause 6).
        let rps = |ps: &'p [TypeParam]| {
            let region = |p: &&TypeParam| p.bound.sort == ParamSort::Region;
            ps.iter().filter(region).map(|p| (p.name.as_str(), p.span))
        };
        for e in &prog.effects {
            // The ground atoms are no effect's: a written row spells them by their names (`heap`,
            // `block`, `io`, `halt`, `thread`, `diverge`, `foreign`), which no effect may take,
            // so a row atom is one or the other (decision 5423).
            if GroundAtom::from_name(&e.name).is_some() {
                let msg = format!(
                    "`{}` is reserved for a ground atom, which no effect may be named",
                    e.name
                );
                self.err(Rule::Name, e.span, msg);
            }
            self.once_each(tps(&e.tparams), || {
                format!("effect `{}` declares type parameter", e.name)
            });
            for o in &e.ops {
                self.once_each(params(&o.params), || {
                    format!("op `{}` declares parameter", o.name)
                });
            }
        }
        for s in &prog.structs {
            self.once_each(tps(&s.tparams), || {
                format!("`{}` declares type parameter", s.name)
            });
            self.once_each(params(&s.fields), || format!("`{}` declares field", s.name));
            if let Some(d) = &s.drop {
                self.once_each(caps(&d.caps), || {
                    format!("the drop glue of `{}` declares capability", s.name)
                });
            }
        }
        for e in &prog.enums {
            self.once_each(tps(&e.tparams), || {
                format!("`{}` declares type parameter", e.name)
            });
            for v in e.variants.iter().filter(|v| !v.names.is_empty()) {
                let fields = v.names.iter().zip(&v.fields);
                self.once_each(fields.map(|(n, (_, at))| (n.as_str(), *at)), || {
                    format!("variant `{}` declares field", v.name)
                });
            }
        }
        for f in &prog.fns {
            self.once_each(tps(&f.tparams), || {
                format!("`{}` declares type parameter", f.name)
            });
            self.once_each(
                rps(&f.tparams)
                    .chain(caps(&f.caps))
                    .chain(params(&f.params)),
                || format!("`{}` declares parameter", f.name),
            );
        }
        for x in &prog.externs {
            self.once_each(params(&x.params), || {
                format!("`{}` declares parameter", x.name)
            });
        }
        for h in &prog.handlers {
            self.once_each(tps(&h.tparams), || {
                format!("handler `{}` declares type parameter", h.name)
            });
            let binders = rps(&h.tparams)
                .chain(caps(&h.caps))
                .chain(params(&h.fields));
            self.once_each(binders, || {
                format!("handler `{}` declares parameter", h.name)
            });
            self.once_each(h.clauses.iter().map(|c| (c.op.as_str(), c.span)), || {
                format!("handler `{}` declares a clause for op", h.name)
            });
            for c in &h.clauses {
                let cont = c.cont.as_deref().map(|k| (k, c.span));
                self.once_each(params(&c.params).chain(cont), || {
                    format!("the `{}` clause of `{}` declares parameter", c.op, h.name)
                });
            }
        }
        self.once_each(
            prog.limits.iter().map(|b| (b.name.as_str(), b.span)),
            || "the program declares limit".into(),
        );
    }

    /// W-Name at each name of `names`, one list of declarations, that an earlier one spells;
    /// `what` says what the list's owner declares.
    fn once_each<'n>(
        &mut self,
        names: impl IntoIterator<Item = (&'n str, Span)>,
        what: impl Fn() -> String,
    ) {
        let mut seen = HashSet::new();
        for (n, span) in names {
            if !seen.insert(n) {
                self.err(Rule::Name, span, format!("{} `{n}` twice", what()));
            }
        }
    }

    /// R-FrameAlloc clauses 6–7: a clause that resumes outside its tail position keeps its
    /// frame across the resumed body, which may perform again and nest another, so the
    /// handler's Δ_inst supplies the `Alloc` those frames come from. A fact of the declaration's
    /// syntax.
    fn check_frame_alloc_clauses(&mut self) {
        for h in &self.idx.program().handlers {
            let frames = self.idx.handler_frames(h);
            if frames.cap.is_some() {
                continue;
            }
            for cl in &h.clauses {
                for at in non_tail_resumes(&cl.body) {
                    self.err(
                        Rule::FrameAlloc,
                        at,
                        format!("clause `{}` resumes outside its tail position, so its frame lives across the resumed body and nests once per perform: `{}` takes an `Alloc` capability for those frames", cl.op, h.name),
                    );
                }
            }
        }
    }

    /// W-Align: a declaration's `align(N)` is a power of two from 1 to `Align::MAX`.
    fn check_align(&mut self, align: Option<Align>) {
        if let Some(a) = align
            && a.bytes().is_none()
        {
            let msg = format!(
                "`align({})`: an alignment is a power of two from 1 to {}",
                a.n,
                Align::MAX
            );
            self.err(Rule::Align, a.span, msg);
        }
    }

    /// Every declaration's check; returns where each `const`'s evaluation reported
    /// (`check_const_decls`).
    pub(in crate::check) fn check_decls(&mut self) -> Vec<EvalSlot> {
        let prog = self.idx.program();
        self.check_unique_names();
        self.check_binders();
        self.check_frame_alloc_clauses();
        self.check_finite_types();
        self.check_finite_instances();
        let evals = self.check_const_decls();
        self.check_canon_decls();
        self.check_op_ensures();
        for e in &prog.effects {
            self.scope = UnitScope {
                tparams: ScopeTParams::borrowed(&e.tparams),
                ..UnitScope::default()
            };
            self.check_tparams_wf(&e.tparams, None, false, "an effect");
            // An effect named twice among the parents, and two ops of one name, are W-Name: at
            // the parent that brought the later op (two included effects declare it), else at
            // the effect.
            for (i, p) in e.parents.iter().enumerate() {
                if e.parents[..i].iter().any(|q| q.name == p.name) {
                    self.err(
                        Rule::Name,
                        p.span,
                        format!("effect `{}` included twice", p.name),
                    );
                }
            }
            let brought_by = (e.parents.iter()).flat_map(|p| std::iter::repeat_n(Some(p), p.ops));
            let mut seen = HashSet::new();
            for (o, p) in e.ops.iter().zip(brought_by.chain(std::iter::repeat(None))) {
                if !seen.insert(&o.name) {
                    let (at, msg) = match p {
                        Some(p) => (
                            p.span,
                            format!(
                                "op `{}` declared twice: `{}` brings one too",
                                o.name, p.name
                            ),
                        ),
                        None => (e.span, format!("op `{}` declared twice", o.name)),
                    };
                    self.err(Rule::Name, at, msg);
                }
                // An effect binds no region and a perform instantiates none, so a named one
                // would match whatever the clause or the performer calls by that name (R-Home).
                for p in &o.params {
                    self.check_ty_wf(&p.ty, p.ty_span);
                    self.resolve_written(None, Site::Effect, &p.ty, p.ty_span);
                    self.check_held_group(o, p);
                }
                self.check_ty_wf(&o.ret, o.ret_span);
                self.resolve_written(None, Site::Effect, &o.ret, o.ret_span);
                self.check_sig_origins(&o.ret, &o.params, true, o.ret_span);
            }
        }
        self.scope = UnitScope::default();
        for b in &prog.limits {
            if self.check_bound_names(&b.expr, b.span) && self.idx.named_bound(&b.name).is_none() {
                let msg = format!("limit `{}` is defined through itself", b.name);
                self.err(Rule::Name, b.span, msg);
            }
        }
        for s in &prog.structs {
            self.scope = UnitScope {
                tparams: ScopeTParams::borrowed(&s.tparams),
                ..UnitScope::default()
            };
            self.check_tparams_wf(&s.tparams, None, false, "a struct");
            self.check_align(s.align);
            for f in &s.fields {
                self.check_ty_wf(&f.ty, f.ty_span);
                self.group_not_stored(&f.ty, f.ty_span, "a struct field");
                self.layout_not_stored(
                    &f.ty,
                    f.ty_span,
                    &format!("field `{}` of `{}`", f.name, s.name),
                );
                self.resolve_written(None, Site::Field, &f.ty, f.ty_span);
            }
            // A region owner field owns the struct's home, so a struct has at most one
            // (R-Home clause 15).
            if let [_, second, ..] = self.idx.home_owner_fields(s).as_slice() {
                let msg = format!(
                    "`{}` holds a second region owner in `{}`: a struct's one owner field owns its home region",
                    s.name, second.name
                );
                self.err(Rule::Home, second.span, msg);
            }
            // Without a glue body every field is left to the destruction, in declaration order;
            // a glue's body is checked at its end (`destroy_left_fields`).
            if s.drop.is_none() {
                self.destroy_fields(s);
            }
            self.check_kinds(s);
            // An invariant compares integer fields of the struct itself (R-Invariant).
            for r in &s.invariant {
                for t in [&r.lhs, &r.rhs] {
                    match t.path.as_slice() {
                        [] => {}
                        [f] => match s.fields.iter().find(|d| d.name == *f) {
                            None => {
                                let msg = format!(
                                    "`{f}` in `{}`'s invariant is not a field of it",
                                    s.name
                                );
                                self.err(Rule::Name, r.span, msg);
                            }
                            Some(d) if factstate::int_range(&d.ty).is_none() => {
                                let msg = format!(
                                    "`{f}` in `{}`'s invariant has type `{}`, not an integer type",
                                    s.name, d.ty
                                );
                                self.err(Rule::Type, r.span, msg);
                            }
                            Some(_) => {}
                        },
                        _ => {
                            let msg = format!(
                                "`{}` in `{}`'s invariant reaches into a field: an invariant names the struct's own fields",
                                t.path.join("."),
                                s.name
                            );
                            self.err(Rule::Type, r.span, msg);
                        }
                    }
                }
            }
            for p in s.unsafe_portable.iter().flatten() {
                if !s.tparams.iter().any(|tp| tp.name == *p) {
                    let msg = format!(
                        "`unsafe portable({p})` names no type parameter of `{}`",
                        s.name
                    );
                    self.err(Rule::Name, s.span, msg);
                }
            }
            if let Some(d) = &s.drop {
                self.check_cap_params_wf(&d.caps);
                self.cap_regions_named(&[], &d.caps);
                self.check_declared_bounds(&d.caps, InsideSite::Elsewhere);
            }
            if let Some(g) = &s.on_abort {
                self.check_canonical_decl(s, g);
            }
        }
        for e in &prog.enums {
            self.scope = UnitScope {
                tparams: ScopeTParams::borrowed(&e.tparams),
                ..UnitScope::default()
            };
            self.check_tparams_wf(&e.tparams, None, false, "an enum");
            self.check_align(e.align);
            for v in &e.variants {
                for (ty, ty_span) in &v.fields {
                    self.check_ty_wf(ty, *ty_span);
                    self.group_not_stored(ty, *ty_span, "an enum variant's field");
                    self.layout_not_stored(
                        ty,
                        *ty_span,
                        &format!("variant `{}` of `{}`", v.name, e.name),
                    );
                    self.resolve_written(None, Site::Field, ty, *ty_span);
                }
            }
            self.check_enum_kinds(e);
        }
        for f in &prog.fns {
            self.scope = UnitScope {
                tparams: ScopeTParams::borrowed(&f.tparams),
                ..UnitScope::default()
            };
            self.check_tparams_wf(&f.tparams, Some((&f.name, &f.caps)), true, "a function");
            for p in &f.params {
                self.check_ty_wf(&p.ty, p.ty_span);
                self.group_not_stored(&p.ty, p.ty_span, "a function's parameter");
                // A parameter's borrow names no origins: its referent is the argument's.
                if let Ty::Borrow(_, _, Some(_)) = p.ty {
                    let msg = format!(
                        "parameter `{}` declares origins; a parameter's type names none",
                        p.name
                    );
                    self.err(Rule::Type, p.ty_span, msg);
                }
            }
            self.check_ty_wf(&f.ret, f.ret_span);
            self.group_not_stored(&f.ret, f.ret_span, "a function's result");
            self.check_sig_origins(&f.ret, &f.params, false, f.ret_span);
            if matches!(f.ret, Ty::Fn(..)) {
                self.err_dyn(
                    Rule::Escape,
                    f.ret_span,
                    "closures are second-class and cannot be returned; return a boxed closure, `Box<dyn Fn(…) -> …>`",
                    Some(f.ret_span),
                );
            }
            self.check_cap_params_wf(&f.caps);
            self.cap_regions_named(&[], &f.caps);
            self.check_declared_bounds(&f.caps, InsideSite::Fn(&f.params));
            if let Some(b) = &f.limit {
                self.check_bound_names(b, f.limit_span);
            }
        }
        for h in &prog.handlers {
            self.scope = UnitScope {
                tparams: ScopeTParams::borrowed(&h.tparams),
                ..UnitScope::default()
            };
            self.check_tparams_wf(&h.tparams, Some((&h.name, &h.caps)), true, "a handler");
            self.check_cap_params_wf(&h.caps);
            self.cap_regions_named(&[], &h.caps);
            self.check_declared_bounds(&h.caps, InsideSite::Elsewhere);
            // A region owner field owns the instance's `_`, so a handler has at most one, as a
            // struct has (R-Home clause 15): two would give two regions one name. An allocator's
            // owner fields own no `_`: it introduces a region of its own.
            let owners = h.fields.iter().filter(|f| matches!(f.ty, Ty::Owner(..)));
            if !self.idx.role(&h.effect).allocator()
                && let Some(second) = owners.clone().nth(1)
            {
                let first = owners.clone().next().map_or("", |f| f.name.as_str());
                let msg = format!(
                    "`{}` holds a second region owner in `{}`: a handler's one owner field `{first}` owns the instance's region `_`; hold `{}` in a handler of its own, installed beside this one",
                    h.name, second.name, second.name
                );
                self.err(Rule::Home, second.span, msg);
            }
            let Some(eff_decl) = self.idx.effect_decl(h.effect.as_str()) else {
                self.err(Rule::Name, h.span, format!("unknown effect `{}`", h.effect));
                continue;
            };
            let what = format!("effect `{}`", h.effect);
            let targs = TypeArgs::Written(&h.effect_args);
            self.type_args_ok(None, &what, &eff_decl.tparams, targs, h.span);
            for (t, s) in &h.effect_args {
                self.resolve_written(None, Site::Code { glue: false }, t, *s);
            }
            // A handler of an effect including a root-only one would serve its capabilities
            // (W-Cap clause 7), so it is one of that effect's too.
            let root_only = (prelude::root_effects())
                .find(|r| r.root_only() && self.idx.includes(&h.effect, r.name()));
            if let Some(r) = root_only {
                let which = match r.name() == h.effect {
                    true => String::new(),
                    false => format!(", which `{}` includes", h.effect),
                };
                self.err(
                    Rule::Root,
                    h.span,
                    format!("only the root implements `{r}`{which}: {}", r.authority()),
                );
            }
            // An owner enters its backing at `Alloc`'s own ops, and every place that asks what a
            // backing writes or runs asks it of an `Alloc` capability: one effect allocates.
            if self.idx.role(&h.effect) != Role::Alloc
                && self.idx.includes(&h.effect, RootEffect::Alloc.name())
            {
                self.err(
                    Rule::Cap,
                    h.span,
                    format!("`{}` includes `Alloc`, so a capability of it would back owners, and only a handler of `Alloc` itself does: write one handler `for Alloc` and one for an effect with the other ops, and hand both on (W-Cap clause 7)", h.effect),
                );
            }
            // A feature capability is the proof that the CPU has the feature, which only the
            // prelude's handler gives, asking the root's `Cpu` (W-Root clause 1).
            // The widest first, so a handler of a feature effect names that feature.
            let feature = (prelude::Feature::ALL.into_iter().rev())
                .find(|f| self.idx.includes(&h.effect, f.effect()));
            if let Some(f) = feature
                && h.span.file != FileId::Prelude
            {
                let which = match f.effect() == h.effect {
                    true => String::new(),
                    false => format!(", which `{}` includes", h.effect),
                };
                self.err(
                    Rule::Root,
                    h.span,
                    format!("only the prelude's `{}` implements `{f}`{which}: its installation asks the root's `Cpu`, and a capability of `{f}` is the proof that the CPU has it", f.handler()),
                );
            }
            // An `Isa` capability selects its holder's instructions, and only the prelude
            // knows what each of its handlers proved: `Widest`'s level, a feature handler's
            // feature (W-Root clause 9).
            if feature.is_none()
                && h.span.file != FileId::Prelude
                && self.idx.includes(&h.effect, prelude::ISA)
            {
                let which = match h.effect == prelude::ISA {
                    true => String::new(),
                    false => format!(", which `{}` includes", h.effect),
                };
                self.err(
                    Rule::Root,
                    h.span,
                    format!("only the prelude's `Widest` and `Has…` handlers implement `Isa`{which}: a capability of `Isa` names the instruction set its holder is compiled for"),
                );
            }
            for p in &h.fields {
                self.check_ty_wf(&p.ty, p.ty_span);
            }
            for cl in &h.clauses {
                for p in &cl.params {
                    self.check_ty_wf(&p.ty, p.ty_span);
                }
                if self.idx.op(&h.effect, &cl.op).is_none() {
                    self.err(
                        Rule::Name,
                        cl.span,
                        format!("effect `{}` has no op `{}`", h.effect, cl.op),
                    );
                }
                if cl.kind.suspends() != cl.cont.is_some() {
                    let k = cl.kind;
                    let has = if k.suspends() { "needs a" } else { "takes no" };
                    let msg = format!("a `{k}` clause {has} continuation binder (`cont k`)");
                    self.err(Rule::Cont, cl.span, msg);
                }
            }
        }
        self.scope = UnitScope::default();
        for x in &prog.externs {
            for p in &x.params {
                self.check_ty_wf(&p.ty, p.ty_span);
            }
            self.check_ty_wf(&x.ret, x.ret_span);
            for a in x.row.iter().flatten() {
                if !self.row_atom_declared(a) {
                    let msg = format!("unknown effect `{a}` in the row of `{}`", x.name);
                    self.err(Rule::Name, x.span, msg);
                }
            }
        }
        self.check_links();
        self.check_handles();
        self.check_uncalled_unsafe();
        self.check_foreign();
        evals
    }

    /// R-Held clause 11: `f: held(g) fn() -> T` names a parameter `g: &Group` of the same op,
    /// the group the task joins.
    fn check_held_group(&mut self, o: &OpDecl, p: &Param) {
        let Some(g) = &p.group else { return };
        let group_ref = Ty::Borrow(Mutability::Shared, Box::new(Ty::Group), None);
        let named = (o.params.iter()).any(|q| q.name == *g && q.ty == group_ref);
        if !named || !matches!(p.ty, Ty::Fn(..)) {
            let msg = format!(
                "`{}: held({g}) …` takes a `fn` and names a parameter `{g}: &Group` of `{}`, the group its task joins",
                p.name, o.name
            );
            self.err(Rule::Held, p.span, msg);
        }
    }

    /// W-Type: a `Group` is never `what` (R-Held clause 11): held there it could outlive the
    /// `with` whose `finally` joins its tasks.
    fn group_not_stored(&mut self, ty: &Ty, span: Span, what: &str) {
        if *ty == Ty::Group {
            let msg = format!(
                "a `Group` is never {what}: it is only an op's parameter or result, or a handler's field, so that the `with` whose `finally` joins its tasks outlives it"
            );
            self.err(Rule::Type, span, msg);
        }
    }

    /// W-Link: a linked extern is a C function called natively, so its form and types are C's.
    fn check_links(&mut self) {
        let prog = self.idx.program();
        // Every item of a symbol two disagree on is reported, so the verdict is independent of
        // item order.
        let externs = prog.externs.iter().filter_map(|x| {
            Some(match (&x.link, x.as_static()) {
                (Some(ExternLink::Symbol(sym)), _) => {
                    let ty = ctypes::signature(&x.params, &x.ret);
                    (sym, Linked::Function(ty), false)
                }
                (_, Some((s, t))) => (s.sym.as_ref()?, Linked::Storage(t, s.thread), !s.external),
                _ => return None,
            })
        });
        let exports = prog.fns.iter().filter_map(|f| {
            let ty = ctypes::signature(&f.params, &f.ret);
            Some((f.export.as_ref()?, Linked::Function(ty), true))
        });
        // Each symbol's first item, and whether one of those read defines it.
        let mut links: HashMap<&'p str, (Linked<'p>, bool)> = HashMap::new();
        let mut clash: HashSet<&str> = HashSet::new();
        for (sym, what, defines) in externs.chain(exports) {
            match links.entry(sym) {
                Entry::Vacant(e) => _ = e.insert((what, defines)),
                Entry::Occupied(mut e) => {
                    let (first, defined) = e.get_mut();
                    if *first != what || *defined && defines {
                        clash.insert(sym);
                    }
                    *defined |= defines;
                }
            }
        }
        for f in &prog.fns {
            if let Some(sym) = &f.export {
                self.check_symbol(Rule::Export, sym, &clash, f.span);
                self.check_export(f);
            }
        }
        for x in &prog.externs {
            if let Some((s, t)) = x.as_static() {
                self.check_static(x, s, t);
                if let Some(sym) = &s.sym {
                    self.check_symbol(Rule::Link, sym, &clash, x.span);
                    if sym == "main" && !s.external && self.idx.fn_decl("main").is_none() {
                        let msg = "`link \"main\"`: `main` is the start of the program this library goes into, a function";
                        self.err(Rule::Link, x.span, msg);
                    }
                }
                continue;
            }
            match &x.link {
                Some(ExternLink::Symbol(sym)) => self.check_symbol(Rule::Link, sym, &clash, x.span),
                Some(ExternLink::Pointer(p)) => self.check_pointer(x, p),
                _ => continue,
            }
            if x.abi != crate::syntax::Abi::C {
                let msg = format!(
                    "`{}` links a symbol, which only `extern \"C\"` may: a `\"C-unwind\"` symbol's unwinding is not linked",
                    x.name
                );
                self.err(Rule::Link, x.span, msg);
            }
            match (&x.row, &x.body) {
                (None, _) => {
                    let msg = format!(
                        "`{}` links a symbol, so its row is declared: `with {{}}` when it is pure, its effects when it has authority",
                        x.name
                    );
                    self.err(Rule::Link, x.span, msg);
                }
                (Some(r), None) if r.is_empty() => {
                    let msg = format!(
                        "`{}` is pure (`with {{}}`), so its block is its model: write one in place of `;`",
                        x.name
                    );
                    self.err(Rule::Link, x.span, msg);
                }
                (Some(r), Some(_)) if !r.is_empty() => {
                    let msg = format!(
                        "`{}` has authority (`with {{{}}}`), so its model is its effect's `model` handler: write `;` in place of the block",
                        x.name,
                        r.join(", ")
                    );
                    self.err(Rule::Link, x.span, msg);
                }
                _ => {}
            }
            for p in &x.params {
                if !self.idx.c_param(&p.ty) {
                    let msg = format!(
                        "`{}` passes `{}: {}` to C: a linked extern's parameter is an integer, a float, `Bool`, `Str`, a `&`, `&mut` or `Ptr` to C storage (a number, an `Atomic` of one, a `Ptr` to C storage, or an array or struct of these, not declared `export \"C\"`), an `Option` of such a pointer (null for `None`), or a view of C storage (`&Slice T`, passed as its address and length)",
                        x.name, p.name, p.ty
                    );
                    self.err(Rule::Link, p.ty_span, msg);
                }
            }
            if !self.idx.c_result(&x.ret) {
                let msg = format!(
                    "`{}` takes `{}` from C: a linked extern's result is an integer, a float, `Bool`, `Unit`, `!`, or a `Ptr[foreign] T` or `Option<Ptr[foreign] T>` to C storage (memory no Weir region owns, null for `None`)",
                    x.name, x.ret
                );
                self.err(Rule::Link, x.ret_span, msg);
            }
        }
    }

    /// W-Link clause 7: `link *p` calls the C function at `p`, the first parameter, whatever
    /// that does, so it has authority.
    fn check_pointer(&mut self, x: &ExternDecl, p: &str) {
        let first = x.params.first().filter(|q| q.name == p);
        let addr = |t: &Ty| matches!(t, Ty::Ptr(r, u) if r == FOREIGN_REGION && **u == Ty::Fixed(IntTy::U8));
        if !first.is_some_and(|q| addr(&q.ty)) {
            let msg = format!(
                "`link *{p}`: `{}` calls the C function at its first parameter, a `Ptr[foreign] u8` named `{p}`",
                x.name
            );
            self.err(Rule::Link, x.span, msg);
        }
        if x.row.as_ref().is_some_and(Vec::is_empty) {
            let msg = format!(
                "`{}` calls whatever function `{p}` is the address of, so no model is that function's: declare the row it may perform, `with {{ block }}`",
                x.name
            );
            self.err(Rule::Link, x.span, msg);
        }
    }

    /// W-Export, R-ExportRoot and R-ExportType: `f` is called by C, which supplies no capability
    /// and only C values, and to which no abort or suspension leaves.
    fn check_export(&mut self, f: &FnDecl) {
        let name = &f.name;
        if let Some(r) = f.requires.first() {
            let msg = format!(
                "`{name}` is exported, and C proves no `requires`: test it in the body, and answer or panic where it fails"
            );
            self.err(Rule::Export, r.span, msg);
        }
        if f.test || name == "main" || !f.tparams.is_empty() {
            let msg = format!(
                "`{name}` is exported, so C calls it: it is not `main` nor a `#[test]`, and has no type or region parameter, which C could not choose"
            );
            self.err(Rule::Export, f.span, msg);
        }
        for cp in &f.caps {
            use RootEffect as R;
            let link = self.idx.foreign_handler(&cp.effect, Foreign::Link);
            let why = match (R::from_name(&cp.effect), link) {
                (
                    Some(
                        R::Alloc | R::Free | R::Panic | R::Fatal | R::Process | R::Stdout
                        | R::Stderr | R::Cpu,
                    ),
                    _,
                ) => continue,
                (_, Some(h)) if h.attrs.recv == Recv::Shared => continue,
                (_, Some(h)) => format!(
                    "its `link` handler `{}` is exclusive, and C may call on several threads at once: declare it `shared`",
                    h.name
                ),
                (Some(R::Throw | R::Exit), _) => {
                    "it would unwind into C: handle it in the body and answer a value".to_string()
                }
                _ => "the root supplies an export `Alloc`, `Free`, `Panic`, `Fatal`, `Process`, `Stdout`, `Stderr`, `Cpu` and foreign effects, which need no start".to_string(),
            };
            let msg = format!("export `{name}` takes `{}: {}`: {why}", cp.name, cp.effect);
            self.err(Rule::ExportRoot, cp.span, msg);
        }
        // A type parameter was refused; what it would be says nothing of the types naming it.
        if !f.tparams.is_empty() {
            return;
        }
        for p in &f.params {
            let unended = (self.idx.c_made(&p.ty))
                .filter(|e| self.idx.c_value(&p.ty) && !self.idx.c_plain(e));
            if let Some(e) = unended {
                let msg = format!(
                    "export `{name}` takes `{}: {}` from C, which makes the elements of a view or an array, and could end no `{e}`",
                    p.name, p.ty
                );
                self.err(Rule::ExportType, p.ty_span, msg);
            } else if p.out || self.idx.handle(&p.ty).is_none() && !self.idx.c_value(&p.ty) {
                let msg = format!(
                    "export `{name}` takes `{}: {}` from C: a parameter is an integer, a float, `Bool`, a `&`, `&mut` or `Ptr` to C storage, a view of it, which C passes as an address and a length, or a handle, of a `struct` or `enum` declared `export \"C\"` or a `&` or `&mut` of one",
                    p.name, p.ty
                );
                let mark = self.idx.unmarked(&p.ty, f.span);
                self.err_helped(Rule::ExportType, p.ty_span, msg, mark);
            }
        }
        if self.idx.handed(&f.ret).is_some() {
            return;
        }
        let c = self.idx.c_result(&f.ret) || f.ret == Ty::Str;
        if !c || ctypes::c_nullable(&f.ret).is_some() {
            let msg = format!(
                "export `{name}` answers C a `{}`: a result is an integer, a float, `Bool`, `Str`, `Unit`, `!`, a `Ptr[foreign] T` to C storage, or a handle, of a `struct` or `enum` declared `export \"C\"` or an `Option` of one",
                f.ret
            );
            let mark = self.idx.unmarked(&f.ret, f.span);
            self.err_helped(Rule::ExportType, f.ret_span, msg, mark);
        }
    }

    /// R-UnsafeScope clause 12: an `unsafe fn` is run by no one who answers for nothing.
    fn check_uncalled_unsafe(&mut self) {
        let prog = self.idx.program();
        let consumers = prog.structs.iter().filter_map(|s| s.on_abort.as_deref());
        let consumers: HashSet<&str> = consumers.collect();
        for f in prog.fns.iter().filter(|f| f.is_unsafe) {
            let runs = match f.name.as_str() {
                "main" => "the root starts `main`",
                _ if f.test => "`weir test` starts a `#[test]`",
                n if consumers.contains(n) => "an abort calls a `linear` struct's consumer",
                _ => continue,
            };
            let msg = format!(
                "{runs} in no `unsafe` block, so `{}` is no `unsafe fn`",
                f.name
            );
            self.err(Rule::UnsafeScope, f.span, msg);
        }
    }

    /// W-Link clause 3, W-Export clause 2: `sym` is a C identifier, and the items that name it
    /// agree on what it is (`clash` holds the symbols they do not).
    fn check_symbol(&mut self, rule: Rule, sym: &str, clash: &HashSet<&str>, span: Span) {
        let ident = sym.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
            && sym.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
        if !ident {
            let msg = format!("`link \"{sym}\"`: a linked symbol is a C identifier");
            self.err(rule, span, msg);
        } else if sym == "main" && (rule == Rule::Export || self.idx.fn_decl("main").is_some()) {
            let msg = format!("`link \"{sym}\"`: `main` is the program's own symbol, its start");
            self.err(rule, span, msg);
        } else if clash.contains(sym) {
            let msg = format!(
                "`link \"{sym}\"`: another item names `{sym}` too: the items of one symbol have one C type, parameter by parameter and in the result, and at most one of them, an export or a `static`, defines it"
            );
            self.err(rule, span, msg);
        }
    }

    /// W-Static: a `static` starts as zeros, so they are a value of its type `t`; nothing it
    /// could borrow or that ownership tracks outlives the calls that would put it there.
    fn check_static(&mut self, x: &ExternDecl, s: &StaticStore, t: &Ty) {
        let name = &x.name;
        if s.external {
            if s.sym.is_none() {
                let msg = format!(
                    "`{name}` is C's (`extern static`), so `link \"sym\"` names its symbol"
                );
                self.err(Rule::Static, x.span, msg);
            }
            if !self.idx.c_storage(t) {
                let msg = format!(
                    "`{name}` is storage C defines, so its type is one C lays out, a number, a `Ptr` to such a type, or an array or struct of them: `{t}` is none"
                );
                self.err(Rule::Static, x.ret_span, msg);
            }
            return;
        }
        let mut regions = Vec::new();
        t.regions(&mut regions);
        if let Some(what) = self.opaque_part(t, self.idx.walk().top()) {
            let msg = format!(
                "`{name}` holds {what}, which its owner's end releases: a `static` has no owner"
            );
            self.err(Rule::Static, x.ret_span, msg);
        } else if self.carries_borrow(t) {
            let msg = format!(
                "`{name}` is a `{t}`, which may hold a borrow: a `static` outlives whatever it would borrow"
            );
            self.err(Rule::Static, x.ret_span, msg);
        } else if let Some(r) =
            (regions.iter()).find(|r| *r != prelude::HEAP && *r != FOREIGN_REGION)
        {
            let msg = format!(
                "`{name}` names the region `{r}`: a `static` outlives every region but `heap`"
            );
            self.err(Rule::Static, x.ret_span, msg);
        } else if let Some(why) = self.idx.no_zeros(t, &mut Vec::new()) {
            let msg = format!("`{name}` starts as zeros, and {why}");
            self.err(Rule::Static, x.ret_span, msg);
        }
    }

    /// W-Root clause 6 and W-Link clause 2: a foreign effect's `link` and `model` handlers have a
    /// shape the root can supply, only the root installs the linked one, and a linked extern with
    /// authority is called only in a `link` handler, so only through its effect's ops.
    fn check_foreign(&mut self) {
        let prog = self.idx.program();
        for h in &prog.handlers {
            let Some(role) = h.foreign else { continue };
            let what = format!("`{}` handler `{}`", role.keyword(), h.name);
            let link = self.idx.foreign_handler(&h.effect, Foreign::Link);
            if self
                .idx
                .foreign_handler(&h.effect, role)
                .is_some_and(|f| !std::ptr::eq(f, h))
            {
                let msg = format!(
                    "{what}: effect `{}` has one `{}` handler, the one the root supplies",
                    h.effect,
                    role.keyword()
                );
                self.err(Rule::Root, h.span, msg);
            }
            match link {
                None if role == Foreign::Model => {
                    let msg = format!(
                        "{what}: a model stands in for a linked handler, and effect `{}` has no `link` handler",
                        h.effect
                    );
                    self.err(Rule::Root, h.span, msg);
                }
                Some(l) if role == Foreign::Model && l.attrs != h.attrs => {
                    let msg = format!(
                        "{what}: a model declares the attributes of the linked handler `{}`, so both installations are one capability",
                        l.name
                    );
                    self.err(Rule::Root, h.span, msg);
                }
                _ => {}
            }
            if let Some(t) = h.tparams.first() {
                let msg =
                    format!("{what} takes no type parameters: the root supplies one instance");
                self.err(Rule::Root, t.span, msg);
            }
            if let Some((_, s)) = h.effect_args.first() {
                let msg = format!(
                    "{what} handles its effect at no type arguments: the root supplies one instance"
                );
                self.err(Rule::Root, *s, msg);
            }
            if let Some(p) = h.fields.first() {
                let msg = format!(
                    "{what} has no fields: the root installs it with no state, and a model keeps its simulation behind the handles its ops return"
                );
                self.err(Rule::Root, p.span, msg);
            }
            for cp in &h.caps {
                let supplied = prelude::root(&cp.effect, &[])
                    .filter(|r| !r.effect.root_only())
                    .is_some_and(|r| r.kinds.iter().all(|(_, k)| k.edges() == Edges::default()));
                if !supplied {
                    let msg = format!(
                        "{what} takes `{}: {}`, which the root does not supply it: its capability parameters are root effects whose ops take no edge and are not root-only",
                        cp.name, cp.effect
                    );
                    self.err(Rule::Root, cp.span, msg);
                }
            }
            let ops = self
                .idx
                .effect_decl(h.effect.as_str())
                .map_or(&[][..], |e| &e.ops);
            if let Some(op) = ops
                .iter()
                .find(|o| !matches!(o.kind, Kind::Tail | Kind::Terminal))
            {
                let msg = format!(
                    "{what}: a foreign effect's ops are calls of C, `tail` or `terminal`, and `{}` is declared `{}`",
                    op.name, op.kind
                );
                self.err(Rule::Root, h.span, msg);
            }
        }
        let authority: HashSet<&str> = (prog.externs.iter())
            .filter(|x| x.link.is_some() && x.row.as_ref().is_some_and(|r| !r.is_empty()))
            .map(|x| x.name.as_str())
            .collect();
        let linked: HashSet<&str> = (prog.handlers.iter())
            .filter(|h| h.foreign == Some(Foreign::Link))
            .map(|h| h.name.as_str())
            .collect();
        if authority.is_empty() && linked.is_empty() {
            return;
        }
        let mut found = Vec::new();
        for (unit, _, bodies) in index::unit_bodies(prog) {
            let in_link = matches!(unit, Unit::Handler(n) if linked.contains(n));
            for (_, b) in bodies {
                walk_block(b, &mut |e| match &e.kind {
                    ExprKind::Call { callee, .. }
                        if !in_link && authority.contains(callee.as_str()) =>
                    {
                        let msg = format!(
                            "`{callee}` has authority, so it is called only in a `link` handler: code reaches it through its foreign effect's ops, which the root supplies"
                        );
                        found.push((Rule::Link, e.span, msg));
                    }
                    ExprKind::With {
                        handler,
                        handler_span,
                        ..
                    } if linked.contains(handler.as_str()) => {
                        let msg = format!(
                            "`{handler}` is a `link` handler, which only the root installs: name its effect in `main`'s capabilities, or install its model or a handler of your own"
                        );
                        found.push((Rule::Root, *handler_span, msg));
                    }
                    _ => {}
                });
            }
        }
        for c in prog
            .canons
            .iter()
            .filter(|c| linked.contains(c.handler.as_str()))
        {
            let msg = format!(
                "`{}` is a `link` handler, which only the root installs, so no `canon` names it",
                c.handler
            );
            found.push((Rule::Root, c.handler_span, msg));
        }
        for (rule, span, msg) in found {
            self.err(rule, span, msg);
        }
    }

    /// W-Name: the binders of each code unit are not spelled `self`, a value or capability is
    /// not spelled like an enum variant or a `const`, nor a value like a reserved region, and no
    /// name binds in two namespaces of one unit. The interpreter resolves every name in one
    /// lexical environment; the checker resolves values, capabilities, types, items and `self`
    /// each by its own lookup, so a spelling shared by two of them that meet in one position
    /// reads differently. A type parameter may be spelled like an item: every side reads a
    /// written type name as the innermost type parameter first (decision 3793).
    fn check_binders(&mut self) {
        let prog = self.idx.program();
        let tps = |ps: &'p [TypeParam]| {
            let ns = |p: &TypeParam| match p.bound.sort {
                ParamSort::Region => Ns::Value,
                ParamSort::Type => Ns::Type,
            };
            ps.iter().map(move |p| (p.name.as_str(), p.span, ns(p)))
        };
        let caps = |ps: &'p [CapParam]| ps.iter().map(|p| (p.name.as_str(), p.span, Ns::Cap));
        let vals = |ps: &'p [Param]| ps.iter().map(|p| (p.name.as_str(), p.span, Ns::Value));
        // A prelude item's binders are its own: no user item is in scope inside it, so
        // `struct T` in a program reads nothing differently there. So are those of the std
        // modules the program loads, which name only std's and the prelude's items.
        let user =
            |span: Span| span.file != FileId::Prelude && !prog.std_files.contains(&span.file);
        // Each unit by how messages name it (`handler ` before a handler's name) and its binders.
        let mut units: Vec<(&str, &str, Vec<Binder>)> = Vec::new();
        for f in prog.fns.iter().filter(|f| user(f.span)) {
            let mut bs: Vec<_> = tps(&f.tparams)
                .chain(caps(&f.caps))
                .chain(vals(&f.params))
                .collect();
            binders_in_block(&f.body, &mut bs);
            units.push(("", &f.name, bs));
        }
        for x in prog.externs.iter().filter(|x| user(x.span)) {
            let mut bs: Vec<_> = vals(&x.params).collect();
            x.body.iter().for_each(|b| binders_in_block(b, &mut bs));
            units.push(("", &x.name, bs));
        }
        for h in prog.handlers.iter().filter(|h| user(h.span)) {
            let mut bs: Vec<_> = tps(&h.tparams).chain(caps(&h.caps)).collect();
            for c in &h.clauses {
                bs.extend(vals(&c.params));
                bs.extend(c.cont.as_deref().map(|k| (k, c.span, Ns::Value)));
                binders_in_block(&c.body, &mut bs);
            }
            if let Some(b) = &h.finally {
                bs.extend(h.finally_cap.as_deref().map(|c| (c, b.span, Ns::Cap)));
                binders_in_block(b, &mut bs);
            }
            units.push(("handler ", &h.name, bs));
        }
        for s in prog.structs.iter().filter(|s| user(s.span)) {
            let mut bs: Vec<_> = tps(&s.tparams).collect();
            if let Some(d) = &s.drop {
                bs.extend(caps(&d.caps));
                binders_in_block(&d.body, &mut bs);
            }
            units.push(("", &s.name, bs));
        }
        for c in prog.consts.iter().filter(|c| user(c.span)) {
            let mut bs = Vec::new();
            binders_in_block(&c.body, &mut bs);
            units.push(("", &c.name, bs));
        }
        for (what, unit, bs) in units {
            let mut ns_of: HashMap<&str, Ns> = HashMap::new();
            for (n, span, ns) in bs.into_iter().filter(|&(_, span, _)| user(span)) {
                // A value is never named like a variant or a `const`, so a name that is one
                // reads as it everywhere (`ExprKind::Const`); nor like a reserved region, which
                // a written type reads before any binder (`resolve_region_in`). `_` binds
                // nothing (a wildcard), so it shadows no region.
                let item = match ns {
                    Ns::Type => None,
                    Ns::Value | Ns::Cap => (self.idx.variant(n).map(|_| "variant"))
                        .or_else(|| self.idx.const_decl(n).is_some().then_some("const"))
                        .or_else(|| {
                            let reserved =
                                ns == Ns::Value && n != AMBIENT && RESERVED_REGIONS.contains(&n);
                            reserved.then_some("reserved region")
                        }),
                };
                let msg = if n == "self" {
                    format!("{ns} `self`: `self` names the state of a handler or drop glue")
                } else if let Some(item) = item {
                    let read = match item {
                        "reserved region" => "a type's region",
                        _ => "a bare",
                    };
                    format!(
                        "{ns} `{n}` is named like the {item} `{n}`: rename it, {read} `{n}` is the {item}"
                    )
                } else {
                    match *ns_of.entry(n).or_insert(ns) {
                        first if first != ns => {
                            format!("`{n}` names a {first} and a {ns} in {what}`{unit}`")
                        }
                        _ => continue,
                    }
                };
                self.err(Rule::Name, span, msg);
            }
        }
    }

    /// The roots of `ret`'s declared origins name parameters, or, on an op (`op`), `self`: the
    /// handler instance (R-HandOut clause 6). They are declared on one borrow: the result, or
    /// one inside its type arguments (`Option<&{v} T>`).
    fn check_sig_origins(&mut self, ret: &Ty, params: &[Param], op: bool, span: Span) {
        fn declaring(t: &Ty) -> usize {
            match t {
                Ty::Borrow(_, t, d) => usize::from(d.is_some()) + declaring(t),
                Ty::Named(_, _, args) => args.iter().map(declaring).sum(),
                scalar_ty!()
                | Ty::Array(..)
                | Ty::Boxed(..)
                | Ty::RRef(..)
                | Ty::Ptr(..)
                | Ty::Mem(_)
                | Ty::Slice(..)
                | Ty::Gen(..)
                | Ty::Rc(..)
                | Ty::Cont(..)
                | Ty::Queue(..)
                | Ty::Atomic(_)
                | Ty::Mutex(_)
                | Ty::Slots(..)
                | Ty::Owner(..)
                | Ty::Fn(_)
                | Ty::Dyn(..)
                | Ty::Param(_) => 0,
            }
        }
        if declaring(ret) > 1 {
            let msg = format!(
                "`{ret}` declares origins on more than one borrow; a result's value has one set of origins, declared once"
            );
            self.err(Rule::Type, span, msg);
        }
        if let Some(origs) = ret.declared_origins() {
            for path in origs {
                let Some(root) = path.path.first() else {
                    continue;
                };
                if op && root == "self" {
                    if path.path.len() > 1 || path.range.is_some() {
                        let msg = "the origin `self` names the handler instance whole".to_string();
                        self.err(Rule::Type, span, msg);
                    }
                    continue;
                }
                let Some(p) = params.iter().find(|p| p.name == *root) else {
                    self.err(
                        Rule::Name,
                        span,
                        format!(
                            "result origin `{}` names no parameter of this signature",
                            path.path.join(".")
                        ),
                    );
                    continue;
                };
                let mut cur = p.ty.clone();
                for step in &path.path[1..] {
                    let Some((sname, home, args)) = self.deref_struct(&cur, &mut Eff::default())
                    else {
                        self.err(Rule::Type, span, format!("`{cur}` has no fields"));
                        break;
                    };
                    match self.idx.field_ty_at(sname, home, args, step) {
                        Some(ft) => cur = ft,
                        None => {
                            self.err(Rule::Name, span, format!("`{sname}` has no field `{step}`"));
                            break;
                        }
                    }
                }
            }
        }
    }

    /// R-Kinds: the kind record's fields are independent; only the stated implications hold.
    pub(in crate::check) fn check_kinds(&mut self, s: &StructDecl) {
        if s.destr == Destr::Linear && s.drop.is_some() {
            self.err(
                Rule::Kinds,
                s.span,
                format!(
                    "`{}` is linear: it is consumed explicitly and cannot have a destructor",
                    s.name
                ),
            );
        }
        // Skipping or implicitly destroying the parent would do the same to the field, unless the
        // parent's destructor consumes a linear field (checked with the drop body). A field is
        // judged with every type parameter at `forget`: what an argument adds, each instance
        // joins (R-Kinds clause 5), so only what the field is whatever the arguments counts here.
        let tps = at_forget(&s.tparams);
        for f in &s.fields {
            let fd = self.idx.destr_with(&f.ty, (&tps).into());
            let consumed_by_drop =
                fd == Destr::Linear && s.destr == Destr::Destruct && s.drop.is_some();
            if fd > s.destr && !consumed_by_drop {
                self.err(
                    Rule::Kinds,
                    f.span,
                    format!(
                        "`{}` is `{}`, but its field `{}: {}` is `{}`",
                        s.name, s.destr, f.name, f.ty, fd
                    ),
                );
            }
        }
        if !s.copy {
            return;
        }
        if s.destr != Destr::Forget || s.drop.is_some() {
            self.err(
                Rule::Kinds,
                s.span,
                format!("bitcopy `{}` must be `forget` with no drop glue", s.name),
            );
        }
        // A bare `T` field follows `T` at each instance (R-Kinds clause 5), as an enum payload
        // does: `Tuple2<A, B>` is `copy` exactly where `A` and `B` are (`Index::is_copy_with`).
        let not_copy = |f: &&Param| !matches!(f.ty, Ty::Param(_)) && !self.is_copy(&f.ty);
        if let Some(f) = s.fields.iter().find(not_copy) {
            self.err(
                Rule::Kinds,
                s.span,
                format!(
                    "bitcopy `{}` requires every field to be bitcopy, and its field `{}: {}` is not",
                    s.name, f.name, f.ty
                ),
            );
        }
    }

    pub(in crate::check) fn check_enum_kinds(&mut self, e: &EnumDecl) {
        // As `check_kinds`: a payload counts with every type parameter at `forget`.
        let tps = at_forget(&e.tparams);
        for v in &e.variants {
            for (ty, span) in &v.fields {
                let fd = self.idx.destr_with(ty, (&tps).into());
                if fd > e.destr {
                    self.err(
                        Rule::Kinds,
                        *span,
                        format!(
                            "`{}` is `{}`, but variant `{}` holds `{ty}`, which is `{fd}`",
                            e.name, e.destr, v.name
                        ),
                    );
                }
            }
        }
        if !e.copy {
            return;
        }
        if e.destr != Destr::Forget {
            self.err(
                Rule::Kinds,
                e.span,
                format!("bitcopy `{}` must be `forget` with no drop glue", e.name),
            );
        }
        if e.variants
            .iter()
            .flat_map(|v| &v.fields)
            .any(|(ty, _)| !matches!(ty, Ty::Param(_)) && !self.is_copy(ty))
        {
            self.err(
                Rule::Kinds,
                e.span,
                format!(
                    "bitcopy `{}` requires every variant payload to be bitcopy",
                    e.name
                ),
            );
        }
    }

    pub(in crate::check) fn check_canonical_decl(&mut self, s: &StructDecl, g: &str) {
        if s.destr != Destr::Linear {
            self.err(
                Rule::Canonical,
                s.span,
                format!("`#[on_abort = {g}]` requires a linear type; `{}` already has a destruction policy", s.name),
            );
        }
        let Some(f) = self.idx.fn_decl(g) else {
            self.err(
                Rule::Canonical,
                s.span,
                format!("canonical consumer `{g}` is not a function"),
            );
            return;
        };
        let takes_self =
            f.params.len() == 1 && matches!(&f.params[0].ty, Ty::Named(n, _, _) if *n == s.name);
        if !takes_self {
            self.err(
                Rule::Canonical,
                f.span,
                format!(
                    "canonical consumer `{g}` must take exactly one `{}` by value",
                    s.name
                ),
            );
        }
        if f.ret != Ty::Unit {
            self.err(
                Rule::Canonical,
                f.span,
                format!(
                    "canonical consumer `{g}` must return `Unit`, not `{}`",
                    f.ret
                ),
            );
        }
    }

    /// W-Root: the shape of `main` and of each `#[test]`, and a root handler for each of their
    /// capabilities; the roots the root supplies every capability of, each then checked under
    /// the root's signatures.
    pub(in crate::check) fn check_root(&mut self) -> BTreeSet<&'p str> {
        let main = self.idx.fn_decl("main");
        // A library has no `main` (`weir check --lib`).
        if main.is_none() && !self.idx.program().interfaces.lib {
            // The user's first item, after the prelude and std's modules; `Span::default()`,
            // line 1 of the user's file, if it has none.
            let prog = self.idx.program();
            let own = |s: &Span| s.file != FileId::Prelude && !prog.std_files.contains(&s.file);
            let at = namespace(prog).map(|(_, s)| s).filter(own).min();
            self.err(Rule::Name, at.unwrap_or_default(), "no `main` function");
        }
        let tests = self.idx.program().fns.iter().filter(|f| f.test);
        let mut roots = BTreeSet::new();
        for f in main.into_iter().chain(tests) {
            let what = if f.test {
                format!("test `{}`", f.name)
            } else {
                "`main`".to_string()
            };
            if let Some(t) = f.tparams.first() {
                self.err(
                    Rule::Root,
                    t.span,
                    format!("{what} takes no type parameters"),
                );
            }
            if let Some(p) = f.params.first() {
                let msg = format!("{what} takes only capability parameters");
                self.err(Rule::Root, p.span, msg);
            }
            if f.test && f.ret != Ty::Unit {
                self.err(Rule::Root, f.ret_span, format!("{what} must return `Unit`"));
            }
            if let (true, Some(r)) = (f.test, f.requires.first()) {
                self.err(
                    Rule::Root,
                    r.span,
                    format!("{what} may not have `requires`"),
                );
            }
            let missing = (f.caps.iter()).find_map(|cp| {
                let args = self.cap_param_args(cp, &[]);
                let foreign = args.is_empty()
                    && self
                        .idx
                        .foreign_handler(&cp.effect, Foreign::Link)
                        .is_some();
                let supplied = prelude::root(&cp.effect, &args).is_some() || (foreign && !f.test);
                (!supplied).then_some((cp, args, foreign))
            });
            if let Some((cp, args, foreign)) = &missing {
                let msg = if *foreign {
                    format!(
                        "the root supplies foreign effect `{}` to `main` only: a test installs its model or a handler of its own",
                        cp.effect
                    )
                } else {
                    format!(
                        "the root supplies no handler for `{}`",
                        fmt_effect(&cp.effect, args)
                    )
                };
                self.err(Rule::Root, cp.span, msg);
            } else {
                roots.insert(f.name.as_str());
            }
        }
        roots
    }
}
