//! What a program's text leaves implicit, derived from its AST once the AST is final: the
//! `const` reads (`Program::const_refs`), a `const` initialiser's capabilities
//! (`ConstDecl::caps`) and the functions whose `unsafe` code may panic
//! (`Program::unsafe_panics`). The parser and elaboration both build them here, so a parsed and
//! an elaborated program agree on them.

use super::*;
use std::collections::{HashMap, HashSet};

/// Fills `prog.const_refs`, `prog.unsafe_panics` and every `const`'s `caps` from the AST.
pub fn derive_tables(prog: &mut Program) {
    let mut refs = Refs {
        out: Vec::new(),
        raw: HashSet::new(),
    };
    for c in &mut prog.consts {
        c.caps = const_caps(&c.body, c.span);
    }
    for e in &prog.effects {
        let item = e.span.item;
        refs.tparams(item, &e.tparams);
        for o in &e.ops {
            refs.params(item, &o.params);
            refs.ty(item, &o.ret, o.ret_span);
            for e in &o.ensures {
                refs.reqs(item, std::slice::from_ref(&e.fact));
            }
        }
    }
    for s in &prog.structs {
        let item = s.span.item;
        refs.tparams(item, &s.tparams);
        refs.params(item, &s.fields);
        refs.reqs(item, &s.invariant);
        if let Some(d) = &s.drop {
            refs.caps(item, &d.caps);
            refs.block(item, &d.body);
        }
    }
    for e in &prog.enums {
        let item = e.span.item;
        refs.tparams(item, &e.tparams);
        for (t, at) in e.variants.iter().flat_map(|v| &v.fields) {
            refs.ty(item, t, *at);
        }
    }
    for f in &prog.fns {
        let item = f.span.item;
        refs.tparams(item, &f.tparams);
        refs.caps(item, &f.caps);
        refs.params(item, &f.params);
        refs.ty(item, &f.ret, f.ret_span);
        refs.reqs(item, &f.requires);
        for e in &f.ensures {
            refs.reqs(item, std::slice::from_ref(&e.fact));
        }
        refs.block(item, &f.body);
    }
    for x in &prog.externs {
        let item = x.span.item;
        refs.params(item, &x.params);
        refs.ty(item, &x.ret, x.ret_span);
        if let Some(b) = &x.body {
            refs.block(item, b);
        }
    }
    for h in &prog.handlers {
        let item = h.span.item;
        refs.tparams(item, &h.tparams);
        refs.caps(item, &h.caps);
        refs.targs(item, &h.effect_args);
        refs.params(item, &h.fields);
        for c in &h.clauses {
            refs.params(item, &c.params);
            refs.block(item, &c.body);
        }
        if let Some(b) = &h.finally {
            refs.block(item, b);
        }
    }
    for c in &prog.consts {
        let item = c.span.item;
        refs.ty(item, &c.ty, c.ty_span);
        refs.block(item, &c.body);
    }
    for c in &prog.canons {
        let item = c.span.item;
        refs.tparams(item, &c.tparams);
        refs.targs(item, &c.effect_args);
        refs.targs(item, &c.targs);
    }
    prog.unsafe_panics = unsafe_panics(prog, &refs.raw);
    prog.const_refs = refs.out;
}

/// Each `pub` function with a `Panic` whose kind it leaves undeclared that writes `unsafe`, or
/// reaches a private function or a handler of its own file that does, through others such. What
/// it reaches need not panic: it may free what a panic of the `pub` function's own leaves
/// dangling. One that declares its `Panic`'s kind answers for the code it runs. `raw`: the items
/// that write `unsafe`.
///
/// A generic function or handler is walked at each instance it is reached at: which handler a
/// `canon` of a type parameter installs, a closure's among them, is its caller's type argument.
fn unsafe_panics(prog: &Program, raw: &HashSet<ItemId>) -> Vec<String> {
    if raw.is_empty() {
        return Vec::new();
    }
    let mut units: Vec<RawUnit> = Vec::new();
    for f in prog.fns.iter().filter(|f| !answers(&f.caps)) {
        units.push(RawUnit {
            code: Code::Fn(&f.name),
            span: f.span,
            public: f.public,
            open: f.caps.iter().any(CapParam::infers_halt),
            tparams: &f.tparams,
            blocks: vec![&f.body],
        });
    }
    for h in prog.handlers.iter().filter(|h| !answers(&h.caps)) {
        units.push(RawUnit {
            code: Code::Handler(&h.name),
            span: h.span,
            public: false,
            open: false,
            tparams: &h.tparams,
            blocks: (h.clauses.iter().map(|c| &c.body))
                .chain(&h.finally)
                .collect(),
        });
    }
    let files: HashSet<FileId> = (units.iter())
        .filter(|u| raw.contains(&u.span.item))
        .map(|u| u.span.file)
        .collect();
    if files.is_empty() {
        return Vec::new();
    }
    units.retain(|u| files.contains(&u.span.file));
    let mut canons: HashMap<&str, Vec<RawCanon>> = HashMap::new();
    for c in &prog.canons {
        // The types are not filled yet: a parameter is still a bare name, as `subst_ty` reads.
        let params: Vec<(&str, Ty)> = TypeParam::types(&c.tparams)
            .map(|tp| (tp.name.as_str(), Ty::Param(tp.name.clone())))
            .collect();
        canons.entry(&c.effect).or_default().push(RawCanon {
            decl: c,
            this: (c.effect_args.first())
                .map_or_else(any_ty, |(t, _)| placeless(t.subst_ty(&params))),
        });
    }
    let sites: Vec<Vec<Site>> = (units.iter())
        .map(|u| {
            let mut out = Vec::new();
            u.blocks
                .iter()
                .for_each(|b| Child::Block(b).sites(&mut out));
            out
        })
        .collect();
    let walk = RawWalk {
        private: (units.iter().enumerate().filter(|(_, u)| !u.public))
            .map(|(k, u)| (u.code, k))
            .collect(),
        units: &units,
        canons,
    };
    // Every instance the `pub` functions reach, the ones each is reached from, and those that
    // write `unsafe`: what reaches one of these is found from it backwards.
    let mut ids: HashMap<(usize, Vec<Ty>), usize> = HashMap::new();
    let mut nodes: Vec<(usize, Vec<Ty>)> = Vec::new();
    let mut from: Vec<Vec<usize>> = Vec::new();
    let mut instances = vec![0; units.len()];
    let roots = (units.iter().enumerate()).filter(|(_, u)| u.public && u.open);
    for (k, u) in roots {
        let node = (k, unknown(u.tparams));
        ids.insert(node.clone(), nodes.len());
        nodes.push(node);
        from.push(Vec::new());
    }
    let roots = nodes.len();
    let mut at = 0;
    while at < nodes.len() {
        let (k, args) = nodes[at].clone();
        let sub: Vec<(&str, Ty)> = TypeParam::types(units[k].tparams)
            .map(|tp| tp.name.as_str())
            .zip(args)
            .collect();
        for site in &sites[k] {
            for mut node in walk.reached(site, &sub, units[k].span.file) {
                if !ids.contains_key(&node) {
                    instances[node.0] += 1;
                    if instances[node.0] > RAW_INSTANCES {
                        node.1 = unknown(units[node.0].tparams);
                    }
                }
                let id = *ids.entry(node.clone()).or_insert_with(|| {
                    nodes.push(node);
                    from.push(Vec::new());
                    nodes.len() - 1
                });
                from[id].push(at);
            }
        }
        at += 1;
    }
    let mut work: Vec<usize> = (0..nodes.len())
        .filter(|&n| raw.contains(&units[nodes[n].0].span.item))
        .collect();
    let mut found = vec![false; nodes.len()];
    while let Some(n) = work.pop() {
        if !std::mem::replace(&mut found[n], true) {
            work.append(&mut from[n]);
        }
    }
    (0..roots)
        .filter(|&n| found[n])
        .map(|n| match units[nodes[n].0].code {
            Code::Fn(n) | Code::Handler(n) => n.to_string(),
        })
        .collect()
}

/// A type `unsafe_panics` knows nothing of.
fn any_ty() -> Ty {
    Ty::Param("_".to_string())
}

/// Type arguments nothing is known of, one per type parameter of `tparams`.
fn unknown(tparams: &[TypeParam]) -> Vec<Ty> {
    TypeParam::types(tparams).map(|_| any_ty()).collect()
}

/// The largest type argument an instance is told apart by, in type constructors, and the most
/// instances of one unit: past either, nothing is known of the arguments, so a recursion at ever
/// other types is walked at few.
const RAW_SIZE: usize = 64;
const RAW_INSTANCES: usize = 4096;

/// `t` naming no region and no home, written or not: two spellings of one type are equal.
fn placeless(t: Ty) -> Ty {
    fn strip(t: &mut Ty) {
        if let Ty::Named(_, home, _) = t {
            *home = None;
        }
        t.children_mut().for_each(strip);
    }
    let mut t = t.erase_regions();
    strip(&mut t);
    t
}

/// How many type constructors `t` writes.
fn size(t: &Ty) -> usize {
    1 + t.children().map(size).sum::<usize>()
}

/// Whether some instance of the `canon` pattern `pat` may be `t`, whose unknown parts may be
/// anything; binds each parameter of `pat` to the part of `t` it stands for.
fn may_be<'a>(pat: &'a Ty, t: &Ty, sub: &mut Vec<(&'a str, Ty)>) -> bool {
    match (pat, t) {
        (Ty::Param(p), _) => {
            if !sub.iter().any(|(n, _)| n == p) {
                sub.push((p, t.clone()));
            }
            true
        }
        (_, Ty::Param(_)) => true,
        _ => {
            pat.same_head(t) && (pat.args().zip(t.args())).all(|((_, p), (_, t))| may_be(p, t, sub))
        }
    }
}

/// A `canon` declaration as `unsafe_panics` resolves one: `this`, its `Self` pattern.
struct RawCanon<'a> {
    decl: &'a CanonDecl,
    this: Ty,
}

/// What `unsafe_panics` walks: a program's units in the files that write `unsafe`.
struct RawWalk<'a> {
    units: &'a [RawUnit<'a>],
    /// The unit each private function and handler is, by name.
    private: HashMap<Code<'a>, usize>,
    /// Each trait effect's `canon` declarations.
    canons: HashMap<&'a str, Vec<RawCanon<'a>>>,
}

impl RawWalk<'_> {
    /// The instances of private units of `file` that `site` runs, its unit's type parameters
    /// being `sub`: the one it names, or for a `canon` each its `Self` type may resolve to.
    fn reached(&self, site: &Site, sub: &[(&str, Ty)], file: FileId) -> Vec<(usize, Vec<Ty>)> {
        let here =
            |c: Code| (self.private.get(&c).copied()).filter(|&k| self.units[k].span.file == file);
        let instance = |k: usize, args: Vec<Ty>| {
            let tparams = self.units[k].tparams;
            match args.len() == TypeParam::types(tparams).count() {
                true => (k, args),
                false => (k, unknown(tparams)),
            }
        };
        let at = |ts: &[(Ty, Span)], sub: &[(&str, Ty)]| -> Vec<Ty> {
            (ts.iter())
                .map(|(t, _)| {
                    let t = placeless(t.subst_ty(sub));
                    match size(&t) <= RAW_SIZE {
                        true => t,
                        false => any_ty(),
                    }
                })
                .collect()
        };
        match *site {
            Site::Code(code, targs) => (here(code).into_iter())
                .map(|k| instance(k, at(targs, sub)))
                .collect(),
            Site::Canon(effect, targs) => {
                let this = at(targs, sub).into_iter().next().unwrap_or_else(any_ty);
                (self.canons.get(effect).into_iter().flatten())
                    .filter_map(|c| {
                        let k = here(Code::Handler(&c.decl.handler))?;
                        let mut sub = Vec::new();
                        may_be(&c.this, &this, &mut sub).then(|| {
                            // A parameter `Self` does not bind is unknown here.
                            let rest = TypeParam::types(&c.decl.tparams);
                            sub.extend(rest.map(|tp| (tp.name.as_str(), any_ty())));
                            instance(k, at(&c.decl.targs, &sub))
                        })
                    })
                    .collect()
            }
        }
    }
}

/// Whether `caps` holds a `Panic`, and each it holds declares its kind.
fn answers(caps: &[CapParam]) -> bool {
    let mut panics = caps.iter().filter(|c| c.effect == "Panic").peekable();
    panics.peek().is_some() && panics.all(|c| !c.infers_halt())
}

/// Code a body runs by naming it.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Code<'a> {
    Fn(&'a str),
    Handler(&'a str),
}

/// A function or handler, as `unsafe_panics` reads it.
struct RawUnit<'a> {
    code: Code<'a>,
    span: Span,
    public: bool,
    /// Whether it has a `Panic` whose kind it leaves undeclared.
    open: bool,
    tparams: &'a [TypeParam],
    blocks: Vec<&'a Block>,
}

/// Where a body runs code by name, or installs a trait effect's canonical handler, with the
/// type arguments it writes.
enum Site<'a> {
    Code(Code<'a>, &'a [(Ty, Span)]),
    Canon(&'a str, &'a [(Ty, Span)]),
}

impl<'a> Child<'a> {
    /// What `self` calls and installs at any depth, closures included.
    fn sites(self, out: &mut Vec<Site<'a>>) {
        if let Child::Expr(e) = self {
            match &e.kind {
                ExprKind::Call { callee, targs, .. } => {
                    out.push(Site::Code(Code::Fn(callee), targs));
                }
                ExprKind::With { handler, targs, .. } => {
                    out.push(Site::Code(Code::Handler(handler), targs));
                }
                ExprKind::WithCanon { effect, targs, .. } => {
                    out.push(Site::Canon(effect, targs));
                }
                _ => {}
            }
        }
        self.children(|c| c.sites(out));
    }
}

/// The name of trait effect `effect`'s bound handler (`Program::canon_bounds`).
fn canon_bound_name(effect: &str) -> String {
    format!("canon {effect}")
}

/// Fills `prog.canon_bounds`: per trait effect (one a `canon` declaration, or a `canon` or
/// `reflect` bound, names, or one with an op declaring a `row`), the handler a `canon`
/// installation is checked as (R-Canon clause 4).
/// Its type parameters are the effect's, its capabilities one per effect of the trait row (named
/// after it, in row order), and the clause for each op, at the op's kind, may perform every op
/// of every row capability that takes no S edge and, unless the clause is `fallible`, no A edge,
/// on arguments of their types, then diverges. Its nodes are numbered in the effect's item,
/// which has none of its own. Run once the types are filled (`fill_homes`, `fill_values`).
///
/// A trait whose row names no effect is *stateless* (R-Canon clause 10): its canonical handlers
/// have no fields and a Δ_inst of nested capabilities of stateless traits only, so there is no
/// state a use could borrow. Their receiver, and the bound's, is `shared` whatever they declare.
pub(super) fn derive_canon_bounds(prog: &mut Program) {
    let mut traits: HashSet<&str> = prog.canons.iter().map(|c| c.effect.as_str()).collect();
    // What elaboration left out unreached still makes an effect a trait one, as it would in the
    // whole program.
    traits.extend(prog.unreached.traits.iter().map(String::as_str));
    let tparams = (prog.effects.iter().flat_map(|e| &e.tparams))
        .chain(prog.structs.iter().flat_map(|s| &s.tparams))
        .chain(prog.enums.iter().flat_map(|e| &e.tparams))
        .chain(prog.fns.iter().flat_map(|f| &f.tparams))
        .chain(prog.handlers.iter().flat_map(|h| &h.tparams))
        .chain(prog.canons.iter().flat_map(|c| &c.tparams));
    for tp in tparams {
        let reflect = tp.bound.reflect.iter().flat_map(|r| &r.traits);
        traits.extend(reflect.map(|(n, _)| n.as_str()));
        traits.extend(tp.bound.canon.iter().map(|c| c.effect.as_str()));
    }
    // Each name's first effect, as a scan in program order finds it.
    let mut effect_named: HashMap<&str, &EffectDecl> = HashMap::with_capacity(prog.effects.len());
    for e in &prog.effects {
        effect_named.entry(e.name.as_str()).or_insert(e);
    }
    let mut bounds = Vec::new();
    for e in &prog.effects {
        // An op's declared `row { … }`, empty included, makes its effect a trait effect.
        let declared = e.ops.iter().any(|o| o.row.is_some());
        if !declared && !traits.contains(&e.name.as_str()) {
            continue;
        }
        // A trait's span covers its provided methods' bodies, which no clause here reads.
        let at = Span {
            hi: e.span.lo,
            ..e.span
        };
        let mut syn = Synth {
            item: e.span.item,
            span: at,
            exprs: 0,
            blocks: 0,
        };
        let mut row: Vec<&EffectDecl> = Vec::new();
        let mut in_row: HashSet<&str> = HashSet::new();
        for (n, _) in e.ops.iter().flat_map(|o| o.row.iter().flatten()) {
            if let Some(&x) = effect_named.get(n.as_str())
                && in_row.insert(x.name.as_str())
            {
                row.push(x);
            }
        }
        let caps = (row.iter())
            .map(|x| CapParam {
                name: x.name.clone(),
                effect: x.name.clone(),
                region: None,
                // A canonical clause holds its borrow arguments across its row's ops, which
                // therefore may not move the thread (R-Canon clause 3).
                bound: BoundDecl {
                    attrs: vec![BoundAttr::Any],
                    ..BoundDecl::default()
                },
                span: at,
                binder: None,
                effect_args: Vec::new(),
                reserve: false,
            })
            .collect();
        let clauses = (e.ops.iter())
            .map(|o| {
                let mut stmts = Vec::new();
                for x in &row {
                    let sub: Vec<(String, Ty)> = (TypeParam::types(&x.tparams))
                        .filter_map(|tp| Some((tp.name.clone(), tp.default.as_ref()?.0.clone())))
                        .collect();
                    for xo in &x.ops {
                        let edges = xo.kind.edges();
                        if edges.s || (edges.a && !o.kind.edges().a) {
                            continue;
                        }
                        stmts.push(Stmt::Expr(syn.perform(&x.name, xo, &sub)));
                    }
                }
                let forever = syn.block(Vec::new(), None);
                let diverge = syn.expr(ExprKind::Loop(None, forever));
                Clause {
                    kind: o.kind,
                    inline: None,
                    op: o.name.clone(),
                    params: o.params.clone(),
                    cont: None,
                    body: syn.block(stmts, Some(diverge)),
                    span: at,
                }
            })
            .collect();
        let effect_args = (TypeParam::types(&e.tparams))
            .map(|tp| (Ty::Param(tp.name.clone()), at))
            .collect();
        bounds.push((
            syn.item,
            ItemNodes {
                exprs: syn.exprs,
                blocks: syn.blocks,
            },
            HandlerDecl {
                name: canon_bound_name(&e.name),
                effect: e.name.clone(),
                caps,
                fields: Vec::new(),
                attrs: HandlerAttrs {
                    recv: if row.is_empty() {
                        Recv::Shared
                    } else {
                        Recv::Excl
                    },
                    ..HandlerAttrs::default()
                },
                clauses,
                finally: None,
                finally_cap: None,
                foreign: None,
                span: at,
                open: Span::default(),
                tparams: e.tparams.clone(),
                effect_args,
            },
        ));
    }
    let stateless: Vec<&str> = (bounds.iter())
        .filter(|(_, _, h)| h.caps.is_empty())
        .map(|(_, _, h)| h.effect.as_str())
        .collect();
    let canonical: Vec<&str> = (prog.canons.iter())
        .filter(|c| stateless.contains(&c.effect.as_str()))
        .map(|c| c.handler.as_str())
        .collect();
    for h in (prog.handlers.iter_mut()).filter(|h| canonical.contains(&h.name.as_str())) {
        h.attrs.recv = Recv::Shared;
    }
    prog.canon_bounds.clear();
    for (item, nodes, h) in bounds {
        if let Some(n) = prog.items.get_mut(item.index()) {
            *n = nodes;
        }
        prog.canon_bounds.push(h);
    }
}

/// Builds a bound handler's clause bodies, numbering their nodes in one item.
struct Synth {
    item: ItemId,
    span: Span,
    exprs: u32,
    blocks: u32,
}

impl Synth {
    fn expr(&mut self, kind: ExprKind) -> Expr {
        self.exprs += 1;
        Expr {
            kind,
            span: self.span,
            id: ExprId {
                item: self.item,
                local: self.exprs - 1,
            },
        }
    }
    fn block(&mut self, stmts: Vec<Stmt>, tail: Option<Expr>) -> Block {
        self.blocks += 1;
        Block {
            stmts,
            tail: tail.map(Box::new),
            span: self.span,
            end: self.span,
            id: BlockId {
                item: self.item,
                local: self.blocks - 1,
            },
        }
    }
    /// `if coin() { let a0: τ0 = uninit; …; cap.op(a0, …); } else { () }`: the perform, on
    /// some path, with arguments of the op's parameter types at the effect's defaults `sub`.
    fn perform(&mut self, cap: &str, op: &OpDecl, sub: &[(String, Ty)]) -> Expr {
        let mut stmts = Vec::new();
        let mut args = Vec::new();
        for (i, p) in op.params.iter().enumerate() {
            let name = format!("__a{i}");
            let init = self.expr(ExprKind::Uninit);
            stmts.push(Stmt::Let {
                name: name.clone(),
                ty: Some(p.ty.subst_ty(sub)),
                ty_span: self.span,
                init,
                span: self.span,
            });
            args.push(self.expr(ExprKind::Var(name)));
        }
        let perform = self.expr(ExprKind::Perform {
            cap: cap.to_string(),
            op: op.name.clone(),
            args,
        });
        stmts.push(Stmt::Expr(perform));
        let coin = self.expr(ExprKind::Call {
            callee: "coin".to_string(),
            targs: Vec::new(),
            caps: Vec::new(),
            args: Vec::new(),
        });
        let then = self.block(stmts, None);
        let unit = self.expr(ExprKind::Unit);
        let otherwise = self.block(Vec::new(), Some(unit));
        self.expr(ExprKind::If(Box::new(coin), then, otherwise))
    }
}

/// The `const` reads of a program, each at the nearest span that holds it.
struct Refs {
    out: Vec<ConstRef>,
    /// The items that write `unsafe`.
    raw: HashSet<ItemId>,
}

impl Refs {
    fn push(&mut self, item: ItemId, name: &str, span: Span, role: ConstRole) {
        self.out.push(ConstRef {
            name: name.to_string(),
            item,
            span,
            role,
        });
    }

    fn term(&mut self, item: ItemId, t: &FactTerm, at: Span) {
        for c in &t.consts {
            self.push(item, &c.name, at, ConstRole::Fact);
        }
    }

    fn reqs(&mut self, item: ItemId, rs: &[Require]) {
        for r in rs {
            self.term(item, &r.lhs, r.span);
            self.term(item, &r.rhs, r.span);
        }
    }

    fn ty(&mut self, item: ItemId, t: &Ty, at: Span) {
        if let Ty::Simd(Len::Const(c, _), _)
        | Ty::Mask(Len::Const(c, _), _)
        | Ty::Array(Len::Const(c, _), _) = t
        {
            self.push(item, c, at, ConstRole::Len);
        }
        t.children().for_each(|t| self.ty(item, t, at));
        if let Ty::Borrow(_, _, origins) = t {
            for (lo, hi) in origins.iter().flatten().filter_map(|o| o.range.as_ref()) {
                self.term(item, lo, at);
                self.term(item, hi, at);
            }
        }
    }

    fn targs(&mut self, item: ItemId, ts: &[(Ty, Span)]) {
        ts.iter().for_each(|(t, at)| self.ty(item, t, *at));
    }

    fn tparams(&mut self, item: ItemId, tps: &[TypeParam]) {
        for (t, at) in tps.iter().filter_map(|tp| tp.default.as_ref()) {
            self.ty(item, t, *at);
        }
        for c in tps.iter().flat_map(|tp| &tp.bound.canon) {
            self.targs(item, &c.args);
        }
    }

    fn params(&mut self, item: ItemId, ps: &[Param]) {
        ps.iter().for_each(|p| self.ty(item, &p.ty, p.ty_span));
    }

    fn caps(&mut self, item: ItemId, cs: &[CapParam]) {
        cs.iter().for_each(|c| self.targs(item, &c.effect_args));
    }

    fn block(&mut self, item: ItemId, b: &Block) {
        for s in &b.stmts {
            match s {
                Stmt::Let {
                    ty, ty_span, init, ..
                } => {
                    if let Some(t) = ty {
                        self.ty(item, t, *ty_span);
                    }
                    self.expr(item, init);
                }
                Stmt::Expr(e) => self.expr(item, e),
            }
        }
        if let Some(t) = &b.tail {
            self.expr(item, t);
        }
    }

    fn expr(&mut self, item: ItemId, e: &Expr) {
        match &e.kind {
            ExprKind::Const(c, _) => self.push(item, c, e.span, ConstRole::Value),
            ExprKind::Hole(_, Some((t, at)))
            | ExprKind::Reflect(ReflectQuery::TypeName(t, at))
            | ExprKind::FieldLoop {
                domain: LoopDomain::Variants(t, at) | LoopDomain::Fields(t, at),
                ..
            }
            | ExprKind::ReflectLit {
                domain: LoopDomain::Variants(t, at) | LoopDomain::Fields(t, at),
                ..
            } => self.ty(item, t, *at),
            ExprKind::StructLit(_, ts, _)
            | ExprKind::New { targs: ts, .. }
            | ExprKind::Call { targs: ts, .. }
            | ExprKind::With { targs: ts, .. }
            | ExprKind::WithCanon { targs: ts, .. } => self.targs(item, ts),
            ExprKind::Closure {
                caps, params, ret, ..
            } => {
                self.caps(item, caps);
                self.params(item, params);
                self.ty(item, ret, e.span);
            }
            ExprKind::Unsafe(_) => {
                self.raw.insert(item);
            }
            _ => {}
        }
        Child::Expr(e).children(|c| match c {
            Child::Expr(x) => self.expr(item, x),
            Child::Block(b) => self.block(item, b),
        });
    }
}

/// A `const`'s capabilities, spanning `span`: the compile-time root's `Alloc`, `Free` and
/// `Panic`, then each other root effect its initialiser `body` names as a capability without
/// binding it, in first-use order.
fn const_caps(body: &Block, span: Span) -> Vec<CapParam> {
    let mut names = Names::default();
    names.block(body);
    let mut out: Vec<&str> = vec!["Alloc", "Free", "Panic"];
    for n in &names.used {
        if !out.contains(&n.as_str())
            && !names.bound.contains(n)
            && RootEffect::from_name(n).is_some()
        {
            out.push(n);
        }
    }
    (out.into_iter())
        .map(|n| CapParam {
            name: n.to_string(),
            effect: n.to_string(),
            region: None,
            bound: BoundDecl::default(),
            span,
            binder: None,
            effect_args: Vec::new(),
            reserve: false,
        })
        .collect()
}

/// The capability names a body uses (in first-use order) and binds.
#[derive(Default)]
struct Names {
    used: Vec<String>,
    bound: std::collections::HashSet<String>,
}

impl Names {
    fn use_(&mut self, n: &str) {
        self.used.push(n.to_string());
    }

    fn cap_args(&mut self, cs: &[CapArg]) {
        for c in cs {
            self.cap_arg(c);
        }
    }

    fn cap_arg(&mut self, c: &CapArg) {
        match &c.kind {
            CapArgKind::Name(n) | CapArgKind::Region(n, _) => self.use_(n),
        }
    }

    fn binders(&mut self, cs: &[CapParam]) {
        for c in cs {
            self.bound.insert(c.name.clone());
            c.effect_args.iter().for_each(|(t, _)| self.ty(t));
        }
    }

    fn ty(&mut self, t: &Ty) {
        if let Ty::Fn(f) | Ty::Dyn(_, _, _, f) = t {
            self.bound.extend(f.caps.iter().map(|c| c.name.clone()));
        }
        t.children().for_each(|t| self.ty(t));
    }

    fn targs(&mut self, ts: &[(Ty, Span)]) {
        ts.iter().for_each(|(t, _)| self.ty(t));
    }

    fn block(&mut self, b: &Block) {
        for s in &b.stmts {
            match s {
                Stmt::Let { ty, init, .. } => {
                    if let Some(t) = ty {
                        self.ty(t);
                    }
                    self.expr(init);
                }
                Stmt::Expr(e) => self.expr(e),
            }
        }
        if let Some(t) = &b.tail {
            self.expr(t);
        }
    }

    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Destroy { caps: Some(cs), .. } | ExprKind::Deref(_, cs) => self.cap_args(cs),
            ExprKind::Hole(_, Some((t, _)))
            | ExprKind::Reflect(ReflectQuery::TypeName(t, _))
            | ExprKind::FieldLoop {
                domain: LoopDomain::Variants(t, _) | LoopDomain::Fields(t, _),
                ..
            }
            | ExprKind::ReflectLit {
                domain: LoopDomain::Variants(t, _) | LoopDomain::Fields(t, _),
                ..
            } => self.ty(t),
            ExprKind::StructLit(_, ts, _) => self.targs(ts),
            ExprKind::New { cap, targs, .. } => {
                self.cap_arg(cap);
                self.targs(targs);
            }
            ExprKind::Dyn { cap, .. } => self.cap_arg(cap),
            ExprKind::Call { targs, caps, .. } => {
                self.targs(targs);
                self.cap_args(caps);
            }
            ExprKind::Perform { cap, .. } => self.use_(cap),
            ExprKind::With {
                cap, targs, caps, ..
            }
            | ExprKind::WithCanon {
                cap, targs, caps, ..
            } => {
                self.bound.insert(cap.clone());
                self.targs(targs);
                self.cap_args(caps);
            }
            ExprKind::Closure {
                caps, params, ret, ..
            } => {
                self.binders(caps);
                params.iter().for_each(|p| self.ty(&p.ty));
                self.ty(ret);
            }
            _ => {}
        }
        Child::Expr(e).children(|c| match c {
            Child::Expr(x) => self.expr(x),
            Child::Block(b) => self.block(b),
        });
    }
}
