//! Demand-driven lowering (surface.md §11 "What a program elaborates of std", decision 11040):
//! which items `lower_program` emits. A root is lowered whatever names it; any other item only
//! once an emitted one names it, so its body is lowered only when reached, and an item never
//! reached is left out whole (`Program::unreached`). With `Std::Reached` the roots are the items
//! of the files outside std; with `Std::Whole`, every item but a header's functions, as before.

use std::collections::BTreeSet;

use super::super::unused::Bits;
use crate::fxhash::{FxMap, FxSet};

use crate::syntax::{
    Block, BoundDecl, BoundExpr, BoundRowAtom, CanonBound, CanonDecl, CapParam, Child, Clause,
    ConstDecl, DropDecl, EffectDecl, EffectParent, EnumDecl, Expr, ExprKind, ExternDecl, FactTerm,
    FileId, FnDecl, FnTy, Guard, HandlerDecl, Inside, Len, LimitItem, LoopDomain, MatchArm, Moved,
    OpDecl, Param, RawOp, ReflectBound, ReflectQuery, Require, Stmt, StructDecl, Ty, TypeBoundDecl,
    TypeParam, VariantDecl, VariantPat,
};

/// A body pass of `lower_program`, in the order they run: each takes the items it lowers from
/// its own list.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Pass {
    Handler,
    Impl,
    Struct,
    Fn,
    Template,
    Extern,
    Const,
}

impl Pass {
    const ALL: [Pass; 7] = [
        Pass::Handler,
        Pass::Impl,
        Pass::Struct,
        Pass::Fn,
        Pass::Template,
        Pass::Extern,
        Pass::Const,
    ];
}

/// One `T` for each body pass, its field by the pass's list.
#[derive(Default)]
pub(super) struct PerPass<T> {
    pub(super) handlers: T,
    pub(super) impls: T,
    pub(super) structs: T,
    pub(super) fns: T,
    pub(super) templates: T,
    pub(super) externs: T,
    pub(super) consts: T,
}

impl<T> PerPass<T> {
    fn get(&self, pass: Pass) -> &T {
        match pass {
            Pass::Handler => &self.handlers,
            Pass::Impl => &self.impls,
            Pass::Struct => &self.structs,
            Pass::Fn => &self.fns,
            Pass::Template => &self.templates,
            Pass::Extern => &self.externs,
            Pass::Const => &self.consts,
        }
    }

    fn get_mut(&mut self, pass: Pass) -> &mut T {
        match pass {
            Pass::Handler => &mut self.handlers,
            Pass::Impl => &mut self.impls,
            Pass::Struct => &mut self.structs,
            Pass::Fn => &mut self.fns,
            Pass::Template => &mut self.templates,
            Pass::Extern => &mut self.externs,
            Pass::Const => &mut self.consts,
        }
    }

    /// Each pass with its `T`, in the order the passes run.
    pub(super) fn iter(&self) -> impl Iterator<Item = (Pass, &T)> {
        Pass::ALL.into_iter().map(|p| (p, self.get(p)))
    }

    fn map<U>(self, mut f: impl FnMut(Pass, T) -> U) -> PerPass<U> {
        let PerPass {
            handlers,
            impls,
            structs,
            fns,
            templates,
            externs,
            consts,
        } = self;
        PerPass {
            handlers: f(Pass::Handler, handlers),
            impls: f(Pass::Impl, impls),
            structs: f(Pass::Struct, structs),
            fns: f(Pass::Fn, fns),
            templates: f(Pass::Template, templates),
            externs: f(Pass::Extern, externs),
            consts: f(Pass::Const, consts),
        }
    }
}

/// An item `lower_program` may leave out: a body pass's, by its position in that pass's list,
/// or a declaration lowered before any body, by its position in `Early`'s.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Item {
    Body(Pass, usize),
    Bound(usize),
    Enum(usize),
    Effect(usize),
    Canon(usize),
}

/// How many lists `Named` numbers its items across: each body pass's, then the early ones.
const LISTS: usize = Pass::ALL.len() + 4;

impl Item {
    /// Its list in `Named`'s numbering, each body pass's by `Pass` order, then the bounds',
    /// enums', effects' and canons' (the order `Demand::new` counts them in), and its index.
    fn list(self) -> (usize, usize) {
        const EARLY: usize = Pass::ALL.len();
        match self {
            Item::Body(pass, i) => (pass as usize, i),
            Item::Bound(i) => (EARLY, i),
            Item::Enum(i) => (EARLY + 1, i),
            Item::Effect(i) => (EARLY + 2, i),
            Item::Canon(i) => (EARLY + 3, i),
        }
    }
}

/// The declarations lowered before any body (passes 2a to 4b), held apart while the bodies
/// are lowered so the reach can name them, and kept when reached (`Demand::finish`).
#[derive(Default)]
pub(super) struct Early {
    pub(super) bounds: Vec<LimitItem>,
    pub(super) enums: Vec<EnumDecl>,
    pub(super) effects: Vec<EffectDecl>,
    pub(super) canons: Vec<CanonDecl>,
}

/// An item of a body pass's list, as `Demand::new` reads it.
pub(super) struct Entry<'n, 'e> {
    pub(super) name: &'n str,
    /// The file declaring it.
    pub(super) file: FileId,
    /// Lowered whether or not anything names it.
    pub(super) root: bool,
    /// A `link` or `model` handler's effect: reaching the effect reaches it (W-Root clause 6).
    pub(super) foreign_of: Option<&'e str>,
}

impl<'n> Entry<'n, '_> {
    /// An item no `link` or `model` handler is.
    pub(super) fn new(name: &'n str, file: FileId, root: bool) -> Self {
        Entry {
            name,
            file,
            root,
            foreign_of: None,
        }
    }
}

/// What the reach kept, kind by kind: per body pass the names of the items it left out, and
/// per `Early` list whether each item was reached; and what each item names (`Named`).
pub(super) struct Kept<'n> {
    pub(super) left_out: PerPass<Vec<&'n str>>,
    pub(super) bounds: Vec<bool>,
    pub(super) enums: Vec<bool>,
    pub(super) effects: Vec<bool>,
    pub(super) canons: Vec<bool>,
    pub(super) named: Named,
}

/// Each item by a dense index, the private items of judged files (`candidates`), and the
/// candidates each item's declaration names (`edges`, `(from, to)`): a by-product of the reach,
/// which `unused::unreached` reads.
pub(super) struct Named {
    /// Where each list's items start (`Item::list`), then the end.
    base: [u32; LISTS + 1],
    pub(super) candidates: Bits,
    pub(super) edges: Vec<(u32, u32)>,
    /// The candidates code no item owns names (an effect-generic handler's glue).
    pub(super) rooted: Bits,
    /// The file declaring each item.
    files: Vec<FileId>,
    /// Each pair of files such that an item of the first names one of the second: what a `use`
    /// of the second in the first is used by, a module it loads lending its methods and impls.
    crossed: FxSet<(FileId, FileId)>,
}

impl Named {
    pub(super) fn dense(&self, item: Item) -> u32 {
        let (list, i) = item.list();
        self.base[list] + i as u32
    }

    /// How many items there are.
    pub(super) fn len(&self) -> usize {
        self.base[LISTS] as usize
    }

    /// Whether an item of `from` names one of `to`.
    pub(super) fn crossed(&self, from: FileId, to: FileId) -> bool {
        self.crossed.contains(&(from, to))
    }

    /// Item `from` names an item of file `to`.
    fn cross(&mut self, from: u32, to: FileId) {
        let f = self.files[from as usize];
        if f != to {
            self.crossed.insert((f, to));
        }
    }
}

/// The reach: every item emitted or to be, from the roots through each name an emitted item
/// mentions. A trait effect reached reaches every `canon` declaration of it, whose handler and
/// `Self` type that names: the checker's call graph enters each from a `with canon` of the
/// effect (R-NoAmbient), so its body is needed wherever the effect is.
pub(super) struct Demand<'n> {
    /// Each item by its Core W name, an enum's variants by the enum's.
    named: FxMap<&'n str, Item>,
    /// The linked externs and the exports by their C symbols, which `fn_addr` names.
    symbols: FxMap<String, Vec<Item>>,
    /// Per `Early` effect, what reaching it reaches: its `canon` declarations and its `link`
    /// and `model` handlers.
    with_effect: Vec<Vec<Item>>,
    reached: FxSet<Item>,
    /// Each body pass's items by their names, in list order.
    names: PerPass<Vec<&'n str>>,
    /// Reached bodies not yet lowered, per pass, in list order.
    pending: PerPass<BTreeSet<usize>>,
    /// Reached `Early` declarations not yet scanned.
    early: Vec<Item>,
    /// The unwritten `canon` of each `copy` type, by the type's item.
    copies: FxMap<Item, usize>,
    /// What runs for each function not reached yet at types of reached `canon`s, which its
    /// reach reaches (R-Override).
    overrides: FxMap<Item, Vec<Item>>,
    /// The first unwritten `canon`.
    unwritten: usize,
    /// Whether `Clone` is reached: from the start where an earlier set declares it, whose
    /// items may resolve it at a type of this one.
    clone: bool,
    /// The item whose declaration is scanned (`enter`), by its dense index, and what each one
    /// scanned names.
    from: Option<u32>,
    edges: Named,
    /// The file declaring each item an earlier set of the program lowered (std's, under a
    /// program's own files): what a name of this set's code reaching one crosses into.
    prior: &'n FxMap<String, FileId>,
    /// With imports read by their entries, what a `const`'s run may enter: the items reached
    /// from an initialiser, those of them reached before they were known to be, and whether the
    /// item scanned is one.
    runs: Option<Runs>,
}

#[derive(Default)]
struct Runs {
    items: FxSet<Item>,
    late: Vec<Item>,
    scanning: bool,
}

impl<'n> Demand<'n> {
    /// The reach over `early` and the body passes' lists (`bodies`), its roots marked: every
    /// root entry, every `Early` declaration `early_root` holds of, and a `canon` or
    /// `link`/`model` handler serving an effect no `Early` list holds (the prelude's). A
    /// `canon` from index `unwritten` on, a `copy` type's `Clone` that no impl writes
    /// (`impls::copy_clones`), is reached where its type and `Clone` are, whoever asks for it.
    pub(super) fn new(
        early: &'n Early,
        bodies: PerPass<Vec<Entry<'n, '_>>>,
        early_root: impl Fn(crate::syntax::Span) -> bool,
        unwritten: usize,
        symbols: FxMap<String, Vec<Item>>,
        prior: &'n FxMap<String, FileId>,
    ) -> Self {
        let mut named: FxMap<&'n str, Item> = FxMap::default();
        for (i, b) in early.bounds.iter().enumerate() {
            named.insert(&b.name, Item::Bound(i));
        }
        for (i, e) in early.enums.iter().enumerate() {
            named.insert(&e.name, Item::Enum(i));
            for v in &e.variants {
                named.insert(&v.name, Item::Enum(i));
            }
        }
        let mut effect_ix: FxMap<&str, usize> = FxMap::default();
        for (i, e) in early.effects.iter().enumerate() {
            named.insert(&e.name, Item::Effect(i));
            effect_ix.insert(&e.name, i);
        }
        let mut with_effect: Vec<Vec<Item>> = vec![Vec::new(); early.effects.len()];
        let mut roots: Vec<Item> = Vec::new();
        let mut serve =
            |effect: &str, item: Item, roots: &mut Vec<Item>| match effect_ix.get(effect) {
                Some(&e) => with_effect[e].push(item),
                None => roots.push(item),
            };
        for (i, c) in early.canons[..unwritten].iter().enumerate() {
            serve(&c.effect, Item::Canon(i), &mut roots);
        }
        for (pass, list) in bodies.iter() {
            for (i, e) in list.iter().enumerate() {
                named.insert(e.name, Item::Body(pass, i));
                if e.root {
                    roots.push(Item::Body(pass, i));
                }
                if let Some(effect) = e.foreign_of {
                    serve(effect, Item::Body(pass, i), &mut roots);
                }
            }
        }
        roots.extend(
            (early.bounds.iter().enumerate())
                .filter(|(_, b)| early_root(b.span))
                .map(|(i, _)| Item::Bound(i)),
        );
        roots.extend(
            (early.enums.iter().enumerate())
                .filter(|(_, e)| early_root(e.span))
                .map(|(i, _)| Item::Enum(i)),
        );
        roots.extend(
            (early.effects.iter().enumerate())
                .filter(|(_, e)| early_root(e.span))
                .map(|(i, _)| Item::Effect(i)),
        );
        roots.extend(
            (early.canons[..unwritten].iter().enumerate())
                .filter(|(_, c)| early_root(c.span))
                .map(|(i, _)| Item::Canon(i)),
        );
        let mut files: Vec<FileId> = Vec::new();
        for (_, list) in bodies.iter() {
            files.extend(list.iter().map(|e| e.file));
        }
        files.extend(early.bounds.iter().map(|b| b.span.file));
        files.extend(early.enums.iter().map(|e| e.span.file));
        files.extend(early.effects.iter().map(|e| e.span.file));
        files.extend(early.canons.iter().map(|c| c.span.file));
        let mut base = [0u32; LISTS + 1];
        let lens = (Pass::ALL.iter().map(|&p| bodies.get(p).len())).chain([
            early.bounds.len(),
            early.enums.len(),
            early.effects.len(),
            early.canons.len(),
        ]);
        for (k, n) in lens.enumerate() {
            base[k + 1] = base[k] + n as u32;
        }
        let copies: FxMap<Item, usize> = (early.canons.iter().enumerate().skip(unwritten))
            .filter_map(|(i, c)| match &c.effect_args[0].0 {
                Ty::Named(n, ..) => Some((*named.get(&**n)?, i)),
                _ => None,
            })
            .collect();
        let clone = !copies.is_empty() && !named.contains_key(super::impls::CLONE);
        let mut demand = Demand {
            named,
            symbols,
            with_effect,
            reached: FxSet::default(),
            names: bodies.map(|_, list| list.iter().map(|e| e.name).collect()),
            pending: PerPass::default(),
            early: Vec::new(),
            copies,
            overrides: FxMap::default(),
            unwritten,
            clone,
            from: None,
            edges: Named {
                base,
                candidates: Bits::default(),
                edges: Vec::new(),
                rooted: Bits::default(),
                files,
                crossed: FxSet::default(),
            },
            prior,
            runs: None,
        };
        for r in roots {
            demand.mark(r);
        }
        demand
    }

    /// The item named `n`, if any is.
    pub(super) fn item(&self, n: &str) -> Option<Item> {
        self.named.get(n).copied()
    }

    /// `item` is judged: what names it is recorded from here on. Its index in the reach.
    pub(super) fn judge(&mut self, item: Item) -> u32 {
        let i = self.edges.dense(item);
        self.edges.candidates.insert(i);
        i
    }

    /// Notes, when `on`, what a `const`'s run may enter (`next_run`).
    pub(super) fn follow_runs(&mut self, on: bool) {
        self.runs = on.then(Runs::default);
    }

    /// A function a `const`'s run may enter, or another item it may that was reached before it
    /// was known to: what it names is to be scanned again, once no body waits.
    pub(super) fn next_run(&mut self) -> Option<Item> {
        self.runs.as_mut()?.late.pop()
    }

    /// Lowers or scans `item`, reached already, once more.
    pub(super) fn again(&mut self, item: Item) {
        match item {
            Item::Body(pass, i) => _ = self.pending.get_mut(pass).insert(i),
            Item::Bound(_) | Item::Enum(_) | Item::Effect(_) | Item::Canon(_) => {
                self.early.push(item)
            }
        }
    }

    /// What is scanned next is `item`'s declaration, or, with `None`, code no item owns.
    pub(super) fn enter(&mut self, item: Option<Item>) {
        if let Some(r) = &mut self.runs {
            r.scanning = item
                .is_some_and(|i| matches!(i, Item::Body(Pass::Const, _)) || r.items.contains(&i));
        }
        self.from = item.map(|i| self.edges.dense(i));
    }

    fn mark(&mut self, item: Item) {
        let new = self.reached.insert(item);
        // An effect's `canon`s and handlers run where it does.
        let mut run_now = false;
        if let Some(r) = &mut self.runs
            && r.scanning
            && r.items.insert(item)
        {
            run_now = true;
            // A function's body may be left out: `lower_set` decides once it is known to run.
            if !new || matches!(item, Item::Body(Pass::Fn, _)) {
                r.late.push(item);
            }
        }
        if !new {
            if run_now && let Item::Effect(e) = item {
                for k in 0..self.with_effect[e].len() {
                    self.mark(self.with_effect[e][k]);
                }
            }
            return;
        }
        if self.clone
            && let Some(&i) = self.copies.get(&item)
        {
            self.mark(Item::Canon(i));
        }
        for by in self.overrides.remove(&item).unwrap_or_default() {
            self.mark(by);
        }
        match item {
            Item::Body(pass, i) => {
                self.pending.get_mut(pass).insert(i);
            }
            Item::Effect(e) => {
                self.early.push(item);
                for k in 0..self.with_effect[e].len() {
                    self.mark(self.with_effect[e][k]);
                }
                if self.named.get(super::impls::CLONE) == Some(&item) {
                    self.clone = true;
                    let copies: Vec<usize> = (self.copies.iter())
                        .filter(|(t, _)| self.reached.contains(t))
                        .map(|(_, &i)| i)
                        .collect();
                    copies.into_iter().for_each(|i| self.mark(Item::Canon(i)));
                }
            }
            Item::Bound(_) | Item::Enum(_) | Item::Canon(_) => self.early.push(item),
        }
    }

    /// Reaches the item named `n`, if any is: a name an emitted item mentions, or one the
    /// lowering's own generated code will (an effect-generic handler's glue, surface.md §3).
    pub(super) fn reach(&mut self, n: &str) {
        let Some(&item) = self.named.get(n) else {
            if let (Some(from), Some(&file)) = (self.from, self.prior.get(n)) {
                self.edges.cross(from, file);
            }
            return;
        };
        self.reach_item(item);
    }

    fn reach_item(&mut self, item: Item) {
        let to = self.edges.dense(item);
        if let Some(from) = self.from {
            let file = self.edges.files[to as usize];
            self.edges.cross(from, file);
        }
        if self.edges.candidates.contains(to) {
            match self.from {
                Some(from) if from != to && self.edges.edges.last() != Some(&(from, to)) => {
                    self.edges.edges.push((from, to))
                }
                Some(_) => {}
                None => self.edges.rooted.insert(to),
            }
        }
        self.mark(item);
    }

    /// The next reached body of `pass` not yet lowered, in list order.
    pub(super) fn next(&mut self, pass: Pass) -> Option<usize> {
        self.pending.get_mut(pass).pop_first()
    }

    /// Whether a reached body waits to be lowered.
    pub(super) fn waiting(&self) -> bool {
        self.pending.iter().any(|(_, p)| !p.is_empty())
    }

    /// Scans each reached `Early` declaration not yet scanned, and what that reaches in turn.
    pub(super) fn scan_early(&mut self, early: &Early) {
        let outer = self.from;
        while let Some(item) = self.early.pop() {
            self.enter(Some(item));
            match item {
                Item::Bound(i) => self.bound_item(&early.bounds[i]),
                Item::Enum(i) => self.enum_decl(&early.enums[i]),
                Item::Effect(i) => self.effect_decl(&early.effects[i]),
                Item::Canon(i) if self.unwritten <= i => self.unwritten_canon(&early.canons[i]),
                Item::Canon(i) => self.canon_decl(&early.canons[i]),
                Item::Body(..) => unreachable!("a body is pending, not early"),
            }
        }
        self.from = outer;
    }

    /// The file declaring each item of this set, by its Core W name: what a later set's reach
    /// reads (`prior`).
    pub(super) fn item_files(&self) -> impl Iterator<Item = (String, FileId)> + '_ {
        (self.named.iter()).map(|(n, &item)| {
            (
                n.to_string(),
                self.edges.files[self.edges.dense(item) as usize],
            )
        })
    }

    /// Which items were reached, once no body waits (`waiting`).
    pub(super) fn finish(self, early: &Early) -> Kept<'n> {
        debug_assert!(!self.waiting() && self.early.is_empty());
        let Demand {
            names,
            reached,
            edges,
            ..
        } = self;
        let list =
            |n: usize, f: &dyn Fn(usize) -> Item| (0..n).map(|i| reached.contains(&f(i))).collect();
        Kept {
            left_out: names.map(|p, names| {
                (names.into_iter().enumerate())
                    .filter(|&(i, _)| !reached.contains(&Item::Body(p, i)))
                    .map(|(_, n)| n)
                    .collect()
            }),
            bounds: list(early.bounds.len(), &Item::Bound),
            enums: list(early.enums.len(), &Item::Enum),
            effects: list(early.effects.len(), &Item::Effect),
            canons: list(early.canons.len(), &Item::Canon),
            named: edges,
        }
    }

    // What each lowered item names: every name in a position that may name an item (types,
    // callees, handlers, variants, effects, bounds, `const`s, `canon` uses), each destructure
    // exhaustive so that a new field is decided here.

    pub(super) fn fn_decl(&mut self, f: &FnDecl) {
        let FnDecl {
            public: _,
            evaluable: _,
            is_unsafe: _,
            export: _,
            test: _,
            inline: _,
            name: _,
            caps,
            params,
            ret,
            ret_span: _,
            limit: bound,
            limit_span: _,
            requires,
            ensures,
            body,
            span: _,
            tparams,
        } = f;
        self.tparams(tparams);
        self.caps(caps);
        self.params(params);
        self.ty(ret);
        if let Some(b) = bound {
            self.bound_expr(b);
        }
        self.reqs(requires);
        for e in ensures {
            self.reqs(std::slice::from_ref(&e.fact));
        }
        self.block(body);
    }

    pub(super) fn handler_decl(&mut self, h: &HandlerDecl) {
        let HandlerDecl {
            name: _,
            effect,
            caps,
            fields,
            attrs: _,
            foreign: _,
            clauses,
            finally,
            finally_cap: _,
            span: _,
            open: _,
            tparams,
            effect_args,
        } = h;
        self.reach(effect);
        self.tparams(tparams);
        self.caps(caps);
        self.params(fields);
        self.targs(effect_args);
        for c in clauses {
            let Clause {
                kind: _,
                inline: _,
                op: _,
                params,
                cont: _,
                body,
                span: _,
            } = c;
            self.params(params);
            self.block(body);
        }
        if let Some(b) = finally {
            self.block(b);
        }
    }

    pub(super) fn struct_decl(&mut self, s: &StructDecl) {
        let StructDecl {
            exported: _,
            name: _,
            shown: _,
            destr: _,
            fix: _,
            affine: _,
            copy: _,
            align: _,
            unsafe_portable: _,
            invariant,
            fields,
            on_abort,
            drop,
            span: _,
            tparams,
        } = s;
        self.tparams(tparams);
        self.params(fields);
        self.reqs(invariant);
        if let Some(n) = on_abort {
            self.reach(n);
        }
        if let Some(DropDecl { caps, body }) = drop {
            self.caps(caps);
            self.block(body);
        }
    }

    pub(super) fn extern_decl(&mut self, x: &ExternDecl) {
        let ExternDecl {
            abi: _,
            name: _,
            params,
            ret,
            ret_span: _,
            row,
            link: _,
            body,
            span: _,
        } = x;
        self.params(params);
        self.ty(ret);
        for e in row.iter().flatten() {
            self.reach(e);
        }
        if let Some(b) = body {
            self.block(b);
        }
    }

    pub(super) fn const_decl(&mut self, c: &ConstDecl) {
        let ConstDecl {
            public: _,
            name: _,
            ty,
            ty_span: _,
            caps,
            body,
            span: _,
            eval: _,
        } = c;
        self.ty(ty);
        self.caps(caps);
        self.block(body);
    }

    fn bound_item(&mut self, b: &LimitItem) {
        let LimitItem {
            name: _,
            expr,
            span: _,
        } = b;
        self.bound_expr(expr);
    }

    fn enum_decl(&mut self, e: &EnumDecl) {
        let EnumDecl {
            exported: _,
            name: _,
            shown: _,
            destr: _,
            fix: _,
            affine: _,
            copy: _,
            align: _,
            variants,
            span: _,
            tparams,
        } = e;
        self.tparams(tparams);
        for v in variants {
            let VariantDecl {
                name: _,
                shown: _,
                fields,
                names: _,
                span: _,
            } = v;
            self.targs(fields);
        }
    }

    fn effect_decl(&mut self, e: &EffectDecl) {
        let EffectDecl {
            name: _,
            parents,
            ops,
            span: _,
            tparams,
        } = e;
        for EffectParent {
            name,
            span: _,
            ops: _,
        } in parents
        {
            self.reach(name);
        }
        self.tparams(tparams);
        for o in ops {
            let OpDecl {
                kind: _,
                name: _,
                params,
                ret,
                ret_span: _,
                row,
                terminates: _,
                ensures,
                span: _,
            } = o;
            self.params(params);
            self.ty(ret);
            for e in ensures {
                self.reqs(std::slice::from_ref(&e.fact));
            }
            for (e, _) in row.iter().flatten() {
                self.reach(e);
            }
        }
    }

    /// Reaches what `c`, a `canon` no impl writes, names; no code of the program names it, so
    /// nothing it names is thereby used (`edges`).
    fn unwritten_canon(&mut self, c: &CanonDecl) {
        let bounds = (c.tparams.iter()).flat_map(|tp| tp.bound.canon.iter().map(|b| &b.effect));
        for n in [&c.effect, &c.handler].into_iter().chain(bounds) {
            if let Some(&item) = self.named.get(n.as_str()) {
                self.mark(item);
            }
        }
    }

    pub(super) fn canon_decl(&mut self, c: &CanonDecl) {
        let CanonDecl {
            tparams,
            effect,
            effect_span: _,
            effect_args,
            handler,
            handler_span: _,
            targs,
            overrides,
            span: _,
        } = c;
        self.reach(effect);
        self.reach(handler);
        for o in overrides {
            match (self.item(&o.provided), self.item(&o.by)) {
                // One of a file judged is held to what it runs for.
                (Some(f), Some(by)) if self.reached.contains(&by) => self.mark(f),
                (Some(f), Some(by)) if !self.reached.contains(&f) => {
                    self.overrides.entry(f).or_default().push(by)
                }
                _ => self.reach(&o.by),
            }
        }
        self.tparams(tparams);
        self.targs(effect_args);
        self.targs(targs);
    }

    fn tparams(&mut self, tps: &[TypeParam]) {
        for tp in tps {
            let TypeParam {
                name: _,
                bound,
                default,
                span: _,
            } = tp;
            let TypeBoundDecl {
                sort: _,
                destr: _,
                copy: _,
                portable: _,
                fix: _,
                owned: _,
                drops,
                reflect,
                canon,
                span: _,
                kept: _,
            } = bound;
            for (e, _) in drops.iter().flatten() {
                self.reach(e);
            }
            if let Some(ReflectBound {
                structs_only: _,
                traits,
            }) = reflect
            {
                traits.iter().for_each(|(t, _)| self.reach(t));
            }
            for CanonBound {
                effect,
                args,
                span: _,
            } in canon
            {
                self.reach(effect);
                self.targs(args);
            }
            if let Some((t, _)) = default {
                self.ty(t);
            }
        }
    }

    fn caps(&mut self, cs: &[CapParam]) {
        for c in cs {
            let CapParam {
                name: _,
                effect,
                region: _,
                bound,
                span: _,
                binder: _,
                effect_args,
                reserve: _,
            } = c;
            self.reach(effect);
            self.bound_decl(bound);
            self.targs(effect_args);
        }
    }

    fn bound_decl(&mut self, b: &BoundDecl) {
        let BoundDecl {
            kinds: _,
            attrs: _,
            opt_in: _,
            row,
            inside,
            span: _,
        } = b;
        for a in row.iter().flatten() {
            match a {
                BoundRowAtom::Name(n) => self.reach(n),
                BoundRowAtom::Rest { except, ground: _ } => {
                    except.iter().flatten().for_each(|n| self.reach(n));
                }
            }
        }
        for i in inside {
            match i {
                Inside::Name(n) => self.reach(n),
                Inside::Captures => {}
            }
        }
    }

    fn bound_expr(&mut self, b: &BoundExpr) {
        for n in b.bound_names().chain(b.effect_names()) {
            self.reach(n);
        }
    }

    fn reqs(&mut self, rs: &[Require]) {
        for Require {
            lhs,
            op: _,
            rhs,
            span: _,
        } in rs
        {
            self.term(lhs);
            self.term(rhs);
        }
    }

    fn term(&mut self, t: &FactTerm) {
        let FactTerm {
            path: _,
            offset: _,
            consts,
        } = t;
        for c in consts {
            self.reach(&c.name);
        }
    }

    fn params(&mut self, ps: &[Param]) {
        for Param {
            name: _,
            ty,
            held: _,
            keep: _,
            group: _,
            mutable: _,
            out: _,
            span: _,
            ty_span: _,
        } in ps
        {
            self.ty(ty);
        }
    }

    fn targs(&mut self, ts: &[(Ty, crate::syntax::Span)]) {
        ts.iter().for_each(|(t, _)| self.ty(t));
    }

    fn ty(&mut self, t: &Ty) {
        match t {
            Ty::Named(n, _, _) => self.reach(n),
            Ty::Fn(f) | Ty::Dyn(_, _, _, f) => {
                let FnTy {
                    rparams: _,
                    caps,
                    params: _,
                    ret: _,
                    limit: env,
                    portable: _,
                } = &**f;
                self.caps(caps);
                if let Some(b) = env {
                    self.bound_expr(b);
                }
            }
            Ty::Simd(Len::Const(c, _), _)
            | Ty::Mask(Len::Const(c, _), _)
            | Ty::Array(Len::Const(c, _), _) => self.reach(c),
            // A borrow's declared origins keep their written names, which name no std item
            // (a `const` in a range is the file's own); a region, an owner's home or a type
            // parameter names none either.
            Ty::Unit
            | Ty::Int
            | Ty::Bool
            | Ty::Char
            | Ty::Str
            | Ty::Never
            | Ty::Error
            | Ty::Boxed(_, _)
            | Ty::Borrow(_, _, _)
            | Ty::RRef(_, _)
            | Ty::Ptr(_, _)
            | Ty::Mem(_)
            | Ty::Slice(_)
            | Ty::Gen(_, _)
            | Ty::Rc(_, _, _)
            | Ty::Cont(_, _)
            | Ty::Queue(_, _)
            | Ty::NewQueue
            | Ty::Waker
            | Ty::Fd
            | Ty::Group
            | Ty::Atomic(_)
            | Ty::Mutex(_)
            | Ty::Slots(_, _)
            | Ty::NewSlots
            | Ty::Answer(_)
            | Ty::Owner(_, _, _)
            | Ty::Param(_)
            | Ty::Fixed(_)
            | Ty::Float(_)
            | Ty::Simd(Len::Lit(_), _)
            | Ty::Mask(Len::Lit(_), _)
            | Ty::Array(Len::Lit(_), _) => {}
        }
        for c in t.children() {
            self.ty(c);
        }
    }

    pub(super) fn block(&mut self, b: &Block) {
        for s in &b.stmts {
            match s {
                Stmt::Let {
                    name: _,
                    ty,
                    ty_span: _,
                    init,
                    span: _,
                } => {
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

    /// What `e` itself names; its subexpressions and blocks are walked after (`Child`).
    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::StructLit(n, ts, _)
            | ExprKind::New {
                cap: _,
                name: n,
                targs: ts,
                init: _,
            } => {
                self.reach(n);
                self.targs(ts);
            }
            ExprKind::Call {
                callee,
                targs,
                caps: _,
                args,
            } => {
                self.reach(callee);
                self.targs(targs);
                if callee == RawOp::FnAddr.name()
                    && let [
                        Expr {
                            kind: ExprKind::Str(s),
                            ..
                        },
                    ] = &args[..]
                {
                    for item in self.symbols.get(s).cloned().unwrap_or_default() {
                        self.reach_item(item);
                    }
                }
            }
            ExprKind::With {
                cap: _,
                handler,
                handler_span: _,
                targs,
                caps: _,
                args: _,
                body: _,
            } => {
                self.reach(handler);
                self.targs(targs);
            }
            ExprKind::WithCanon {
                cap: _,
                effect,
                effect_span: _,
                targs,
                caps: _,
                body: _,
            } => {
                self.reach(effect);
                self.targs(targs);
            }
            ExprKind::Var(n) | ExprKind::Const(n, _) => self.reach(n),
            ExprKind::Match {
                mode: _,
                scrutinee: _,
                arms,
            } => {
                for MatchArm {
                    pats,
                    body: _,
                    span: _,
                } in arms
                {
                    for VariantPat {
                        variant,
                        variant_span: _,
                        binders: _,
                        has_parens: _,
                    } in pats
                    {
                        self.reach(variant);
                    }
                }
            }
            ExprKind::OnAbort(_, Guard::Canonical(n, _)) => self.reach(n),
            ExprKind::Closure {
                rparams: _,
                caps,
                params,
                ret,
                body: _,
                moves,
            } => {
                self.caps(caps);
                self.params(params);
                self.ty(ret);
                for Moved {
                    name: _,
                    span: _,
                    guard,
                } in moves
                {
                    if let Some(Guard::Canonical(n, _)) = guard {
                        self.reach(n);
                    }
                }
            }
            ExprKind::Within(b, _) => self.bound_expr(b),
            ExprKind::Hole(_, Some((t, _)))
            | ExprKind::Reflect(ReflectQuery::TypeName(t, _))
            | ExprKind::FieldLoop {
                var: _,
                var_span: _,
                domain: LoopDomain::Variants(t, _) | LoopDomain::Fields(t, _),
                body: _,
            }
            | ExprKind::ReflectLit {
                domain: LoopDomain::Variants(t, _) | LoopDomain::Fields(t, _),
                clause: _,
            } => self.ty(t),
            // A field or variant loop binder, a capability, a local, a label or an op names no
            // item.
            ExprKind::Hole(_, None)
            | ExprKind::OnAbort(_, Guard::Block(_))
            | ExprKind::Unit
            | ExprKind::Int(_)
            | ExprKind::IntLit(_, _)
            | ExprKind::FloatLit(_, _)
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::ByteStr(_)
            | ExprKind::ArrayLit(_)
            | ExprKind::Field(_, _)
            | ExprKind::Borrow(_, _)
            | ExprKind::Deref(_, _)
            | ExprKind::Assign(_, _)
            | ExprKind::Perform {
                cap: _,
                op: _,
                args: _,
            }
            | ExprKind::If(_, _, _)
            | ExprKind::Activate { region: _, body: _ }
            | ExprKind::Discard(_)
            | ExprKind::Forget(_)
            | ExprKind::Destroy { caps: _, var: _ }
            | ExprKind::Event(_)
            | ExprKind::Loop(_, _)
            | ExprKind::For {
                label: _,
                var: _,
                var_span: _,
                lo: _,
                hi: _,
                inclusive: _,
                body: _,
            }
            | ExprKind::Block(_)
            | ExprKind::Shield(_)
            | ExprKind::Unsafe(_)
            | ExprKind::Dyn {
                cap: _,
                mutability: _,
                holds: _,
                closure: _,
            }
            | ExprKind::Binary(_, _, _)
            | ExprKind::Resume(_, _)
            | ExprKind::Cancel(_)
            | ExprKind::Abort(_)
            | ExprKind::Par {
                cap: _,
                cap_span: _,
                var: _,
                n: _,
                body: _,
            }
            | ExprKind::Return(_)
            | ExprKind::Break(_, _)
            | ExprKind::Continue(_)
            | ExprKind::Uninit
            | ExprKind::FieldLoop {
                var: _,
                var_span: _,
                domain: LoopDomain::VariantFields(_, _),
                body: _,
            }
            | ExprKind::ReflectLit {
                domain: LoopDomain::VariantFields(_, _),
                clause: _,
            }
            | ExprKind::ReflectField(_, _)
            | ExprKind::Reflect(ReflectQuery::Name(_) | ReflectQuery::Index(_))
            | ExprKind::VariantMatch {
                mutability: _,
                scrutinee: _,
                variant: _,
                variant_span: _,
                binder: _,
                then: _,
                otherwise: _,
            }
            | ExprKind::ReflectMatch {
                mutability: _,
                scrutinee: _,
                variant: _,
                variant_span: _,
                binder: _,
                arm: _,
            } => {}
        }
        Child::Expr(e).children(|c| match c {
            Child::Expr(x) => self.expr(x),
            Child::Block(b) => self.block(b),
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each list `Named` numbers is its own: a body pass's, the bounds', enums', effects' and
    /// canons' take the `LISTS` numbers once each, so no two items share a dense id.
    #[test]
    fn each_list_has_its_own_number() {
        let mut lists: Vec<usize> = (Pass::ALL.iter().map(|&p| Item::Body(p, 0)))
            .chain([
                Item::Bound(0),
                Item::Enum(0),
                Item::Effect(0),
                Item::Canon(0),
            ])
            .map(|item| item.list().0)
            .collect();
        lists.sort_unstable();
        assert_eq!(lists, (0..LISTS).collect::<Vec<_>>());
    }
}
