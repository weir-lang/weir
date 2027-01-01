//! Multi-pass item declaration and body lowering (surface.md §3, §4, §8): the passes in order
//! (`lower_program`) over the item lists pass 2 collects (`Decls`); the signatures in
//! `sigs.rs`, the type-level items in `types.rs`, `impl` blocks in `impls.rs`, the bodies in
//! `bodies.rs`, each calling only those before it.

mod bodies;
mod demand;
mod impls;
mod materialise;
mod sigs;
mod types;

use crate::fxhash::{FxMap, FxSet};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use super::super::nav::{Nav, Target};
use super::super::{ExprTypes, PRELUDE_TYPE_MODULES, SRule, SourceFile, SurfaceError, read::ast};
use super::Output;
use super::caps::{CapEffect, CapEntry, CapFrom};
use super::env::rows::{RowImpl, norm};
use super::env::{
    Env, FnSig, GeneratedItem, HandlerAnswer, HandlerSig, Head, InherentConst, InherentMethod,
    ProvidedMethod, StaticMethodSig, TParamBinder, Template, TraitImplInfo, TraitMethodSig,
    TraitSig, TypeAttrs, choose_cap_name, first_index, handler_attrs, handler_foreign, subst_for,
    ty_head,
};
use super::expr::{BodyContext, BodyLowerer, BodyOf, BodySpec};
use super::forward;
use super::generic;
use super::infer::InferTable;
use super::ity::{ITy, subst_ty_to_ity};
use super::ty::{
    BoundSite, LimitSlot, RowSite, TpNames, TyScope, lower_bound_expr, lower_row, lower_tparams,
    lower_tparams_full, lower_ty, refuse_within,
};
use super::unused::{ItemKind, Unused};
use super::{assoc, rows};
use crate::syntax::{
    AMBIENT, BoundDecl, BoundOptIn, CanonBound, CanonDecl, CapArgKind, CapParam, Clause, ConstDecl,
    ConstEval, DropDecl, EffectDecl, EffectParent, EnumDecl, ExternDecl, FileId, FnDecl, HOME,
    HandlerAttrs, HandlerDecl, ItemId, Kind, LimitItem, Mutability, OpDecl, Override, Param,
    ParamSort, Program, SELF_PARAM, SourceMap, Span, SpansMut, StructDecl, Ty, TypeBoundDecl,
    TypeParam, VariantDecl, included_ops,
};

use super::Std;
use crate::syntax::Unreached;
use bodies::{
    bind_param, first_binders, lower_const_item, lower_extern_item, lower_handler_item,
    lower_struct_item, lower_trait_impl_item, opaque_fn,
};
use demand::{Demand, Early, Entry, Item, Kept, Named, Pass, PerPass};
pub(super) use impls::may_borrow;
use impls::{absent_impls, copy_clones, generic_methods, lower_impls};
use materialise::{Materialised, materialise};
use sigs::{
    header_sig, lower_extern_sig, lower_fn_sig, lower_handler_sig, override_sig, provided_sig,
    register_template,
};
use types::{
    complete_effect, complete_trait, effect_default, effect_parents, insert_effect_header,
    lower_enum_decl, lower_struct_decl, parent_first,
};

struct InherentMethodTask<'a> {
    item_id: ItemId,
    file: FileId,
    core_name: String,
    self_ty: Ty,
    method: &'a ast::Fn,
    /// It runs for a method its trait provides: used wherever the impl is.
    provided: bool,
}

struct TraitImplTask<'a> {
    item_id: ItemId,
    handler_name: String,
    self_ty: Ty,
    imp: &'a ast::Impl,
}

/// A surface item of kind `T`, with the `ItemId` and Core W name pass 2 gives it.
struct Decl<'a, T> {
    id: ItemId,
    file: FileId,
    cname: String,
    public: bool,
    /// `#[test]` on a `fn` (S-Test elsewhere): a root, checked as `main` is.
    test: bool,
    ast: &'a T,
    span: Span,
}

/// An `impl`, with the items pass 2 gives it: one per inherent method, in order, or a trait
/// impl's handler and `canon` declaration (`Decls::collect`), and what the passes take of it.
struct ImplDecl<'a> {
    file: FileId,
    ast: &'a ast::Impl,
    span: Span,
    ids: Vec<ItemId>,
    /// A trait impl: whether it is taken; an inherent impl: whether each method, then each
    /// const, is (`materialise`).
    taken: Vec<bool>,
}

/// A provided trait method, with the `ItemId` of the function `Tr__m` it elaborates to.
struct ProvidedDecl<'a> {
    id: ItemId,
    file: FileId,
    /// The trait's Core W name.
    trait_: String,
    trait_ast: &'a ast::Trait,
    public: bool,
    ast: &'a ast::Fn,
}

/// Every surface item, by kind, in file and declaration order.
struct Decls<'a> {
    effects: Vec<Decl<'a, ast::Effect>>,
    bounds: Vec<Decl<'a, ast::Limit>>,
    /// Each `row` item by its Core W name: it lowers to nothing.
    rows: Vec<(String, &'a ast::RowItem)>,
    structs: Vec<Decl<'a, ast::Struct>>,
    enums: Vec<Decl<'a, ast::Enum>>,
    fns: Vec<Decl<'a, ast::Fn>>,
    externs: Vec<Decl<'a, ast::Extern>>,
    handlers: Vec<Decl<'a, ast::Handler>>,
    /// Effect-generic handlers (surface.md §3), each with the `ItemId` of its generic function.
    templates: Vec<Decl<'a, ast::Handler>>,
    traits: Vec<Decl<'a, ast::Trait>>,
    consts: Vec<Decl<'a, ast::Const>>,
    impls: Vec<ImplDecl<'a>>,
    provided: Vec<ProvidedDecl<'a>>,
    /// Each Core W item's id with the surface item it comes from: what its spans are rebased
    /// onto (`surface::elaborate`).
    origins: Vec<(ItemId, Span)>,
    /// Where each file's first item is in `origins`: no item before it lies in that file.
    file_starts: crate::fxhash::FxMap<FileId, usize>,
}

/// How many functions the methods of trait impl `imp` of `file` are, `provided` being the methods
/// each trait provides: one for each with type parameters, and for each its trait provides.
fn functions(
    env: &Env,
    provided: &FxMap<String, Vec<&str>>,
    file: FileId,
    imp: &ast::Impl,
) -> usize {
    let of = (imp.trait_.as_ref())
        .and_then(|(t, _)| env.scope.peek_item(file, t))
        .and_then(|t| provided.get(&t));
    let own = |m: &ast::Fn| of.is_some_and(|names| names.contains(&m.name.name.as_str()));
    (imp.methods.iter())
        .filter(|(_, m)| !m.tparams.is_empty() || own(m))
        .count()
}

impl<'a> Decls<'a> {
    /// Allocates the `ItemId`s of `files`' items in `prog`, in file and source order: one per
    /// item, one per inherent method, one per trait impl and one per provided method, after
    /// those the earlier sets anchored at `origins`. A trait impl `expanded` holds (by file and
    /// item index) is lowered as that. Of the items, those `taken` holds are collected, whole;
    /// the Core W names of the others, which a std file may hold as declarations alone
    /// (`ast::Bodies::Skip`), are added to `left_out`.
    fn collect(
        env: &Env,
        prog: &mut Program,
        origins: Vec<(ItemId, Span)>,
        files: &'a [ast::File],
        expanded: &'a HashMap<(usize, usize), ast::Impl>,
        taken: &'a Materialised,
        left_out: &mut FxSet<String>,
    ) -> Self {
        fn decl<'a, T>(
            env: &Env,
            id: ItemId,
            file: FileId,
            item: &ast::Item,
            name: &ast::Ident,
            ast: &'a T,
        ) -> Decl<'a, T> {
            Decl {
                id,
                file,
                cname: env.scope.mangle(file, &name.name),
                public: item.public,
                test: item.test.is_some(),
                ast,
                span: item.span,
            }
        }
        // What each trait with provided methods calls them.
        let mut provided: FxMap<String, Vec<&str>> = FxMap::default();
        for f in files {
            for item in &f.items {
                if let ast::ItemKind::Trait(t) = &item.kind
                    && !t.provided.is_empty()
                {
                    let names = t.provided.iter().map(|m| m.name.name.as_str()).collect();
                    provided.insert(env.scope.mangle(f.file, &t.name.name), names);
                }
            }
        }
        let mut d = Decls {
            effects: Vec::new(),
            bounds: Vec::new(),
            rows: Vec::new(),
            structs: Vec::new(),
            enums: Vec::new(),
            fns: Vec::new(),
            externs: Vec::new(),
            handlers: Vec::new(),
            templates: Vec::new(),
            traits: Vec::new(),
            consts: Vec::new(),
            impls: Vec::new(),
            provided: Vec::new(),
            origins,
            file_starts: Default::default(),
        };
        for (fi, file) in files.iter().enumerate() {
            let f = file.file;
            for ii in 0..taken.count(files, fi) {
                let whole = taken.whole(files, fi, ii);
                let own = whole.is_some();
                let Some(item) = whole.or(file.items.get(ii)) else {
                    unreachable!("a lifted `const` is taken")
                };
                let mut alloc = || {
                    let id = ItemId(prog.items.len() as u32);
                    prog.items.push(Default::default());
                    d.origins.push((id, item.span));
                    id
                };
                let mut leave = |name: &ast::Ident| {
                    left_out.insert(env.scope.mangle(f, &name.name));
                };
                match &item.kind {
                    ast::ItemKind::Effect(e) => {
                        let id = alloc();
                        match own {
                            true => d.effects.push(decl(env, id, f, item, &e.name, e)),
                            false => leave(&e.name),
                        }
                    }
                    ast::ItemKind::Limit(b) => {
                        let id = alloc();
                        match own {
                            true => d.bounds.push(decl(env, id, f, item, &b.name, b)),
                            false => leave(&b.name),
                        }
                    }
                    ast::ItemKind::Struct(s) => {
                        let id = alloc();
                        match own {
                            true => d.structs.push(decl(env, id, f, item, &s.name, s)),
                            false => leave(&s.name),
                        }
                    }
                    ast::ItemKind::Enum(e) => {
                        let id = alloc();
                        if own {
                            d.enums.push(decl(env, id, f, item, &e.name, e));
                            continue;
                        }
                        let core = env.scope.mangle(f, &e.name.name);
                        let variants = e.variants.iter().filter_map(|v| {
                            Some(env.decls.variant_core(&core, &v.name.name)?.to_string())
                        });
                        left_out.extend(variants);
                        left_out.insert(core);
                    }
                    ast::ItemKind::Fn(x) => {
                        let id = alloc();
                        match own {
                            true => d.fns.push(decl(env, id, f, item, &x.name, x)),
                            false => leave(&x.name),
                        }
                    }
                    ast::ItemKind::Extern(x) => {
                        let id = alloc();
                        match own {
                            true => d.externs.push(decl(env, id, f, item, &x.name, x)),
                            false => leave(&x.name),
                        }
                    }
                    ast::ItemKind::Handler(h) => {
                        let id = alloc();
                        if !own {
                            leave(&h.name);
                            continue;
                        }
                        let hd = decl(env, id, f, item, &h.name, h);
                        match h.effect_param {
                            Some(_) => d.templates.push(hd),
                            None => d.handlers.push(hd),
                        }
                    }
                    ast::ItemKind::Trait(t) => {
                        let id = alloc();
                        let td = decl(env, id, f, item, &t.name, t);
                        for (k, m) in t.provided.iter().enumerate() {
                            let id = alloc();
                            match taken.part(fi, ii, k) {
                                true => d.provided.push(ProvidedDecl {
                                    id,
                                    file: f,
                                    trait_: td.cname.clone(),
                                    trait_ast: t,
                                    public: item.public,
                                    ast: m,
                                }),
                                false => {
                                    _ = left_out.insert(format!("{}__{}", td.cname, m.name.name))
                                }
                            }
                        }
                        match own {
                            true => d.traits.push(td),
                            false => _ = left_out.insert(td.cname),
                        }
                    }
                    ast::ItemKind::Const(c) => {
                        let id = alloc();
                        match own {
                            true => d.consts.push(decl(env, id, f, item, &c.name, c)),
                            false => leave(&c.name),
                        }
                    }
                    // Lowers to nothing (surface.md §3 "Built-in declarations").
                    ast::ItemKind::Builtin(_) => {}
                    ast::ItemKind::Row(r) => match own {
                        true => {
                            // A second of one name is reported where the names are declared.
                            let core = env.scope.mangle(f, &r.name.name);
                            if !d.rows.iter().any(|(c, _)| *c == core) {
                                d.rows.push((core, r));
                            }
                        }
                        false => _ = left_out.insert(env.scope.mangle(f, &r.name.name)),
                    },
                    // An impl of `#[builtin]` methods alone documents the compiler's methods of
                    // its type, which no coherence or declaration pass reads.
                    ast::ItemKind::Impl(imp)
                        if imp.methods.is_empty()
                            && imp.consts.is_empty()
                            && !imp.builtins.is_empty() => {}
                    ast::ItemKind::Impl(imp) => {
                        let imp = expanded.get(&(fi, ii)).unwrap_or(imp);
                        // A trait impl is its handler and its `canon` declaration, and a function
                        // per method with type parameters (no op: `complete_trait`); a named impl
                        // only the first, an impl `= H` only the second.
                        let (n, taken) = match imp.trait_ {
                            Some(_) if imp.name.is_some() || imp.alias.is_some() => (1, vec![own]),
                            Some(_) => {
                                // Of one left out nothing is taken out as an override: it has
                                // as many items all the same, so an item's number does not say
                                // what else the program reaches.
                                let fns = match own {
                                    true => generic_methods(imp).count() + imp.overrides.len(),
                                    false => functions(env, &provided, f, imp),
                                };
                                (2 + fns, vec![own])
                            }
                            None => {
                                let n = imp.methods.len() + imp.consts.len();
                                (n, (0..n).map(|k| taken.part(fi, ii, k)).collect())
                            }
                        };
                        let ids = (0..n).map(|_| alloc()).collect();
                        d.impls.push(ImplDecl {
                            file: f,
                            ast: imp,
                            span: item.span,
                            ids,
                            taken,
                        });
                    }
                }
            }
        }
        for (i, (_, at)) in d.origins.iter().enumerate() {
            d.file_starts.entry(at.file).or_insert(i);
        }
        d
    }
}

impl Decls<'_> {
    /// The span of the surface item Core W item `id` comes from.
    fn origin(&self, id: ItemId) -> Span {
        let i =
            (self.origins.binary_search_by_key(&id, |&(i, _)| i)).expect("allocated by collect");
        self.origins[i].1
    }

    /// The first item in `origins` whose surface item holds `s`.
    fn holding(&self, s: Span) -> Option<(ItemId, Span)> {
        let from = self
            .file_starts
            .get(&s.file)
            .map_or(self.origins.len(), |&i| i);
        let within = |at: &Span| at.file == s.file && at.lo <= s.lo && s.hi <= at.hi;
        self.origins[from..]
            .iter()
            .copied()
            .find(|(_, at)| within(at))
    }

    /// `decl`, lowered as item `item`, with each span counted from the start (the anchor) of the
    /// surface item it lies in, as the Core W parser counts an item's, so an edit elsewhere moves
    /// none: `item`'s own, or for a span lowering copied from another declaration (a callback
    /// type's capabilities on the closure passed for it), that one's item. Prelude spans and
    /// `Span::default()` stay as they are.
    fn rebased<T: SpansMut>(&self, mut decl: T, item: ItemId) -> T {
        let own = (item, self.origin(item));
        decl.spans_mut(&mut |s| {
            if *s == Span::default() || s.file == FileId::Prelude {
                return;
            }
            debug_assert_eq!(s.item, ItemId::FILE, "lowering spans are file offsets");
            let within =
                |&(_, at): &(ItemId, Span)| at.file == s.file && at.lo <= s.lo && s.hi <= at.hi;
            let anchor = (Some(own).filter(within)).or_else(|| self.holding(*s));
            let Some((id, at)) = anchor else {
                debug_assert!(false, "a span of item {item:?} in no surface item: {s:?}");
                return;
            };
            *s = Span {
                file: s.file,
                item: id,
                lo: s.lo - at.lo,
                hi: s.hi - at.lo,
            };
        });
        decl
    }
}

/// Lowers `files` in one set (`Lowering::lower_files`) over the prelude.
#[allow(clippy::too_many_arguments)]
pub fn lower_program(
    source_files: &[SourceFile],
    sources: &SourceMap,
    files: &[ast::File],
    prelude: Program,
    opaque: &super::Opaque,
    left_out: &super::LeftOut,
    std: Std<'_>,
    judged: &[FileId],
) -> (
    Nav,
    super::super::Names,
    Vec<SurfaceError>,
    Result<super::Lowered, super::Failed>,
) {
    let lowering = Lowering::new(prelude);
    let lowering =
        lowering.lower_files(source_files, sources, files, opaque, left_out, std, judged);
    lowering.finish(sources)
}

/// A program's lowering by sets of its files, each set's passes run whole before the next's
/// (`lower_files`): the environment and the Core W program so far, and what the next set's
/// passes read of the earlier sets' (each item's anchor, what `rows::instantiate` copied).
/// Std's files, lowered first as a set of their own, make a `StdBase`, which a program's own
/// files are lowered over (`over`).
pub(crate) struct Lowering {
    pub(in crate::surface::lower) env: Env,
    pub(in crate::surface::lower) out: Output,
    /// Each Core W item's id with the surface item it comes from, in `ItemId` order.
    pub(in crate::surface::lower) origins: Vec<(ItemId, Span)>,
    pub(in crate::surface::lower) copied: super::rows::Copied,
    /// Whether a set was lowered: a later set's passes leave the earlier items alone.
    pub(in crate::surface::lower) sets: usize,
    /// The leading items of each list whose implicit drops are elaborated (std's, over a base).
    pub(in crate::surface::lower) elaborated: super::Prefix,
    /// The file declaring each item the sets so far lowered, by Core W name, when `export`
    /// asked for them: what a later set's code crossing into them reads (`unused`'s rescue of
    /// a `use` that loads a module for its methods).
    pub(in crate::surface::lower) item_files: Arc<FxMap<String, FileId>>,
    pub(in crate::surface::lower) export: bool,
}

impl Lowering {
    /// A lowering of no file yet, over `prelude`.
    pub(crate) fn new(mut prelude: Program) -> Lowering {
        let env = Env::new(&prelude);
        if prelude.items.is_empty() {
            prelude.items.push(Default::default());
        }
        Lowering {
            env,
            out: Output {
                prog: prelude,
                types: ExprTypes::default(),
                try_exits: HashSet::new(),
                closures: Vec::new(),
                instances: Vec::new(),
                failed_bodies: Vec::new(),
            },
            origins: Vec::new(),
            copied: Default::default(),
            sets: 0,
            elaborated: super::Prefix::default(),
            item_files: Arc::default(),
            export: false,
        }
    }

    /// The lowering, each set's items' files kept for a later set (`item_files`): std's, which
    /// a program's own files are lowered after.
    pub(crate) fn exporting(self) -> Lowering {
        Lowering {
            export: true,
            ..self
        }
    }

    /// The lowering with `files`, one set of a program's files (their texts in `sources`, each
    /// described in `source_files`), lowered after the sets before: every pass over them, their
    /// items numbered after those lowered so far, through the instantiation of the rows their
    /// items reach, without what `left_out` says, and of std what `std` says; the code of the
    /// files `judged` lists judged for what it leaves unused (design decision 91).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn lower_files(
        self,
        source_files: &[SourceFile],
        sources: &SourceMap,
        files: &[ast::File],
        opaque: &super::Opaque,
        left_out: &super::LeftOut,
        std: Std<'_>,
        judged: &[FileId],
    ) -> Lowering {
        let Lowering {
            env,
            out,
            origins,
            copied,
            sets,
            elaborated,
            mut item_files,
            export,
        } = self;
        let set = SetOf {
            source_files,
            sources,
            files,
            judged,
            prior: &item_files,
            export,
        };
        let (env, out, origins, copied, exported) = lower_set(
            env,
            out,
            origins,
            copied,
            sets > 0,
            set,
            opaque,
            left_out,
            std,
        );
        if export {
            Arc::make_mut(&mut item_files).extend(exported);
        }
        Lowering {
            env,
            out,
            origins,
            copied,
            sets: sets + 1,
            elaborated,
            item_files,
            export,
        }
    }

    /// The lowering with the implicit drops of the items lowered so far elaborated: std's, which
    /// read std's declarations alone, never a program's lowered after them (whose W-Type
    /// expansive cycle keys every type walk by declaration, and whose type `T` a header
    /// signature's parameter `T`, written as a name until `fill_homes`, would read as). `None`
    /// on an error.
    pub(crate) fn elaborate_drops(mut self) -> Option<Lowering> {
        let out = &mut self.out;
        let done = self.elaborated;
        let errors =
            crate::surface::drops::elaborate(&mut out.prog, &mut out.types, &out.try_exits, done);
        self.elaborated = super::Prefix::of(&out.prog);
        errors.is_empty().then_some(self)
    }

    /// What the sets lowered: the navigation index, the Core W names and the warnings, with the
    /// lowered program or its errors.
    pub(crate) fn finish(
        self,
        sources: &SourceMap,
    ) -> (
        Nav,
        super::super::Names,
        Vec<SurfaceError>,
        Result<super::Lowered, super::Failed>,
    ) {
        let Lowering {
            mut env,
            out,
            origins,
            elaborated,
            ..
        } = self;
        let reported = env.report.finish();
        let lowered = super::Lowered {
            program: out.prog,
            types: out.types,
            origins,
            try_exits: out.try_exits,
            elaborated,
        };
        let result = match reported.errors {
            Ok(()) => Ok(lowered),
            Err(errors) => Err(super::Failed {
                errors,
                lowered,
                failed_bodies: out.failed_bodies,
            }),
        };
        let names = env.names();
        let mut nav = std::mem::take(&mut env.nav);
        // A name an alias binds resolved to its item: each written so is the alias's use.
        for (_, m) in env.scope.modules() {
            for (alias, name) in &m.item_aliases {
                let spelled = |s| sources.slice(s) == Some(alias.name.as_str());
                nav.retarget(alias.span, name.span, spelled);
            }
        }
        nav.finish();
        (nav, names, reported.warnings, result)
    }
}

/// One set of a program's files (`Lowering::lower_files`), with what its lints read: the
/// files whose code is judged, the files of the earlier sets' items, and whether this set's
/// are kept for a later one.
struct SetOf<'a> {
    source_files: &'a [SourceFile],
    sources: &'a SourceMap,
    files: &'a [ast::File],
    judged: &'a [FileId],
    prior: &'a FxMap<String, FileId>,
    export: bool,
}

/// What `lower_set` hands back: the environment, output and anchors it carried on, what
/// `rows::instantiate` copied, and the file of each of its items when exported.
type SetLowered = (
    Env,
    Output,
    Vec<(ItemId, Span)>,
    super::rows::Copied,
    Vec<(String, FileId)>,
);

/// The passes over one set of files (`Lowering::lower_files`), `later` when sets were lowered
/// before it; with the file of each of its items when `set.export` asks.
#[allow(clippy::too_many_arguments)]
fn lower_set(
    mut env: Env,
    out: Output,
    origins: Vec<(ItemId, Span)>,
    mut copied: super::rows::Copied,
    later: bool,
    set: SetOf<'_>,
    opaque: &super::Opaque,
    left_out: &super::LeftOut,
    std: Std<'_>,
) -> SetLowered {
    let SetOf {
        source_files,
        sources,
        files,
        judged,
        prior,
        export,
    } = set;
    for &f in judged {
        env.uses.judge(f);
    }
    // Pass 1: register every user item name per module, then resolve each file's `use`
    // declarations (surface.md §11).
    env.register_names(source_files, files, left_out.removed.clone());
    let Output {
        mut prog,
        types,
        try_exits,
        closures: _,
        instances: _,
        failed_bodies,
    } = out;
    // A later set leaves the earlier sets' items as they are.
    let start = match later {
        true => super::Prefix::of(&prog),
        false => super::Prefix::default(),
    };

    // Pass 2: Collect item lists and allocate ItemIds; associated consts become impl clauses.
    // Of std, only what the program's own files reach by name (`materialise`), built whole: the
    // names of the rest are left out, and a lookup of one is an internal error.
    let taken = match std {
        Std::Whole => Materialised::All,
        Std::Reached(written) => materialise(&env, source_files, files, opaque, written),
    };
    for (file, c) in taken.lifted(files) {
        env.register_lifted(file, c);
    }
    let expanded = super::assoc::expand_impls(&mut env, taken.items(files));
    let mut not_taken = FxSet::default();
    let mut d = Decls::collect(
        &env,
        &mut prog,
        origins,
        files,
        &expanded,
        &taken,
        &mut not_taken,
    );
    // A name a lifted fact operand writes that module scope cannot read is S-Name's: the
    // parameter (`lower_fn_item`) or guard name (`sigs::lower_ensures`) it names is read.
    for c in &d.consts {
        if let Some(ast::Lifted {
            from: ast::LiftedFrom::Fact { unreachable },
            ..
        }) = &c.ast.lifted
        {
            for &at in unreachable {
                if let Some(name) = sources.slice(at) {
                    env.uses.spoken(at, name);
                }
            }
        }
    }
    env.decls.leave_out(not_taken);

    // Pass 2a: Lower effect & trait headers so `lower_row`, `lower_ty`, and trait bounds can
    // resolve them. Every effect and trait is registered first: a type parameter's bound may
    // name one declared later.
    for e in &d.effects {
        insert_effect_header(&mut env, e.cname.clone(), e.span, Vec::new());
    }
    for t in &d.traits {
        insert_effect_header(&mut env, t.cname.clone(), t.span, Vec::new());
        let sig = TraitSig {
            surface_name: t.ast.name.name.clone(),
            file: t.file,
            public: t.public,
            tparams: Vec::new(),
            assoc: Vec::new(),
            methods: Vec::new(),
            statics: Vec::new(),
            row: Vec::new(),
            clause_row: None,
            assoc_row: t.ast.rows.first().map(|r| r.name.clone()),
        };
        env.decls.declare_trait(t.cname.clone(), Arc::new(sig));
        if let Some(r) = t.ast.rows.first() {
            env.rows.declare_trait_row(t.cname.clone(), r.name.clone());
        }
        for r in t.ast.rows.iter().skip(1) {
            env.err(
                SRule::Name,
                r.span,
                "a trait declares at most one associated row",
            );
        }
    }
    for b in &d.bounds {
        let placeholder = LimitItem {
            name: b.cname.clone(),
            expr: crate::syntax::BoundExpr { terms: Vec::new() },
            span: b.span,
        };
        env.decls.announce_bound(b.cname.clone(), placeholder);
    }
    super::named_rows::declare(&mut env, &d.rows);
    for e in &d.effects {
        let tparams = lower_tparams(&mut env, &e.ast.tparams, e.span, None);
        insert_effect_header(&mut env, e.cname.clone(), e.span, tparams);
        if let Some(b) = effect_default(&mut env, e.ast) {
            env.decls.set_effect_default(e.cname.clone(), b);
        }
    }
    for t in &d.traits {
        let mut tparams = vec![TypeParam {
            name: "Self_".to_string(),
            bound: TypeBoundDecl::default(),
            default: None,
            span: t.ast.name.span,
        }];
        tparams.extend(lower_tparams(&mut env, &t.ast.tparams, t.span, None));
        let assoc = super::assoc::trait_assoc_params(&mut env, t.ast, t.span);
        let assoc_names = TpNames::of(&assoc);
        tparams.extend(assoc);
        insert_effect_header(&mut env, t.cname.clone(), t.span, tparams.clone());
        let sig = Arc::make_mut(env.decls.trait_mut(&t.cname).expect("registered"));
        sig.tparams = tparams;
        sig.assoc = assoc_names.into_iter().collect();
    }

    // Every bound is known by now (announced before the named rows), so one may name a later one.
    for b in &d.bounds {
        let bd = LimitItem {
            name: b.cname.clone(),
            expr: lower_bound_expr(&mut env, &b.ast.expr),
            span: b.span,
        };
        env.decls.declare_bound(b.cname.clone(), bd.clone());
        prog.limits.push(d.rebased(bd, b.id));
    }

    // Pass 3: Lower struct and enum declarations, then compute `env.homed` and fill homes in all type declarations.
    for s in &d.structs {
        let sd = lower_struct_decl(&mut env, s);
        env.decls.declare_struct(s.cname.clone(), Arc::new(sd));
    }
    for e in &d.enums {
        let ed = lower_enum_decl(&mut env, e);
        debug_assert_eq!(ed.name, e.cname);
        env.decls.declare_enum(ed);
    }

    let structs = d.structs.iter().map(|s| s.cname.as_str());
    let enums = d.enums.iter().map(|e| e.cname.as_str());
    (env.decls).settle_homes(structs, enums, TpNames::of);
    for e in &d.enums {
        let ed = env.decls.enum_decl(&e.cname).expect("lowered");
        prog.enums.push(d.rebased(EnumDecl::clone(ed), e.id));
    }

    // Complete effect op signatures now that `env.homed` and all types are known; an effect's
    // parents first, whose ops it copies (`effect E : P + Q`).
    let parents = effect_parents(&mut env, &d.effects);
    for i in parent_first(&parents) {
        let e = &d.effects[i];
        let ed = complete_effect(&mut env, e, &parents[i]);
        env.decls
            .declare_effect(e.cname.clone(), Arc::new(ed.clone()));
        prog.effects.push(d.rebased(ed, e.id));
    }
    for t in &d.traits {
        let (ed, sig) = complete_trait(&mut env, t);
        env.decls
            .declare_effect(t.cname.clone(), Arc::new(ed.clone()));
        prog.effects.push(d.rebased(ed, t.id));
        env.decls.declare_trait(t.cname.clone(), Arc::new(sig));
    }

    // The entry's package's modules read by their entries (surface.md §11 "One module"): of
    // each, only what the entry reaches, as of std.
    let imports: FxSet<FileId> = (source_files.iter())
        .filter(|f| f.is_import())
        .map(|f| f.id)
        .collect();

    // Pass 4: Lower function, extern, handler, and impl signatures. A second `fn` of one name
    // is S-Name (pass 1a); its body is not lowered, as the signature its calls see is the first's.
    let mut lowered_fns: FxSet<&str> = FxSet::default();
    let mut duplicate_fns = FxSet::default();
    for f in &d.fns {
        if !lowered_fns.insert(f.cname.as_str()) {
            duplicate_fns.insert(f.id);
            continue;
        }
        let params = super::rows::row_params(&mut env, &f.ast.tparams);
        let generic = env.rows.enter_fn(&mut env.decls, &f.cname, &params);
        let sig = lower_fn_sig(
            &mut env,
            f.ast,
            &f.ast.tparams,
            None,
            f.public,
            &f.cname,
            [f.span; 3],
        );
        env.rows.leave();
        // A header's declared function is called as its committed header says (surface.md §11);
        // one generic in rows is lowered whole, its copies' bodies being its own. An import's
        // entry may be stale: its text says what the function is, as in a whole load.
        let declared = !generic && !imports.contains(&f.file);
        let sig = match opaque.get(f.file, &f.cname).filter(|_| declared) {
            Some((header, lines)) => header_sig(&env, &sig, header, lines).unwrap_or(sig),
            None => sig,
        };
        env.decls.declare_fn(f.cname.clone(), Arc::new(sig));
    }
    // A provided method is the generic function `Tr__m` over `Self_` (surface.md §10).
    let self_param_ty = Ty::Param("Self_".to_string());
    let mut provided_names = Vec::new();
    for p in &d.provided {
        let core_fn = format!("{}__{}", p.trait_, p.ast.name.name);
        env.nav
            .record_decl(Target::Item(core_fn.clone()), p.ast.name.span);
        let t = p.trait_ast;
        let required = (t.methods.iter().map(|m| &m.name.name))
            .chain(t.consts.iter().map(|c| &c.name.name))
            .any(|n| *n == p.ast.name.name);
        if !env.scope.claim_item_name(&core_fn) || required {
            let msg = format!("method `{}` is declared more than once", p.ast.name.name);
            env.err(SRule::Name, p.ast.name.span, msg);
        }
        let mut params = super::rows::row_params(&mut env, &p.ast.tparams);
        if env.rows.has_row(&p.trait_) {
            params.insert(0, ("Self_".to_string(), p.trait_.clone()));
        }
        let generic = env.rows.enter_fn(&mut env.decls, &core_fn, &params);
        let (sig, provided) = provided_sig(
            &mut env,
            &p.trait_,
            p.trait_ast,
            p.ast,
            p.public,
            &core_fn,
            &self_param_ty,
        );
        env.rows.leave();
        let declared = !generic && !imports.contains(&p.file);
        let sig = match opaque.get(p.file, &core_fn).filter(|_| declared) {
            Some((header, lines)) => header_sig(&env, &sig, header, lines).unwrap_or(sig),
            None => sig,
        };
        env.decls.declare_fn(core_fn.clone(), Arc::new(sig));
        (env.decls).declare_provided(p.ast.name.name.clone(), provided);
        provided_names.push(core_fn);
    }
    for x in &d.externs {
        let ext = lower_extern_sig(&mut env, x);
        env.decls.declare_extern(x.cname.clone(), Arc::new(ext));
    }
    for c in &d.consts {
        // A fact's lifted `const` is typed by its initialiser when lowered, and no expression
        // names it.
        let reported = env.report.mark();
        let ty = match &c.ast.ty {
            Some(t) => lower_ty(&mut env, t, TyScope::new(&TpNames::default())),
            None => Ty::Error,
        };
        // A field's default has the field's type, whose lowering in the struct reported what
        // this one would again (surface.md §3).
        if matches!(&c.ast.lifted, Some(l) if l.from == ast::LiftedFrom::Default) {
            env.report.drop_repeats_since(reported);
            // W-Const offers a function named as the `const`, lowercased, to build a value
            // that is not frozen: `default__S__0f` offers `default_s_f`.
            let lower = c.cname.to_lowercase();
            if lower != c.cname {
                let offered = c
                    .ast
                    .name
                    .name
                    .to_lowercase()
                    .replace("__0", "_")
                    .replace("__", "_");
                env.records.len_const(lower, offered);
            }
        }
        env.decls.declare_const(c.cname.clone(), ty);
        env.decls.declare_const_init(&c.cname, &c.ast.init, None);
        if let Some(l) = &c.ast.lifted {
            env.records.len_const(c.cname.clone(), l.shown.clone());
        }
    }
    for h in &d.handlers {
        generic::check_template(&mut env, h.ast);
        let sig = lower_handler_sig(&mut env, h);
        env.decls.declare_handler(h.cname.clone(), Arc::new(sig));
    }
    // Effect-generic handlers (surface.md §3): the generic function each one's clause `_` is,
    // and the row its instances copy.
    let each_fns: Vec<Option<ast::Fn>> = (d.templates.iter())
        .map(|t| generic::each_fn(t.ast))
        .collect();
    let each_names: Vec<String> = (d.templates.iter().zip(&each_fns))
        .map(|(t, f)| register_template(&mut env, t, f.as_ref()))
        .collect();

    // Pass 4b: Lower `impl` blocks (inherent methods -> `T__m` fns; trait impls -> `Tr__T`
    // handlers and `canon` declarations).
    let (inherent_tasks, trait_impl_tasks, canons) =
        lower_impls(&mut env, sources, &d.impls, &mut d.consts);
    for (id, c) in canons {
        prog.canons.push(d.rebased(c, id));
    }
    prog.absent
        .impls
        .extend(absent_impls(&mut env, &left_out.impls));
    let unwritten = prog.canons.len() - start.canons;
    let copies = copy_clones(&mut env, &d);
    // Each has an item of its own: under its type's, the `const` graph sees a cycle through a
    // `const` of that type.
    for (at, c) in copies {
        let id = ItemId(prog.items.len() as u32);
        prog.items.push(Default::default());
        d.origins.push((id, at));
        prog.canons.push(d.rebased(c, id));
    }

    env.report.declared();

    // Passes 5 to 7: the bodies of the items the program reaches (`demand`), each pass's in its
    // list's order: handlers and trait impls first, so that a handler's inferred answer is known
    // to the `with`s after it, then drop glue, functions, effect-generic handlers' functions,
    // externs and `const`s. What a body reaches of an earlier pass is lowered in another round
    // of the passes, and the instances' handlers once no body is left.
    let in_std: FxSet<FileId> = (source_files.iter())
        .filter(|f| crate::stdlib::is_std(std::path::Path::new(&f.name)))
        .map(|f| f.id)
        .collect();
    let root_file = |file: FileId| match std {
        Std::Whole => !imports.contains(&file),
        Std::Reached(_) => !in_std.contains(&file) && !imports.contains(&file),
    };
    // A header's (surface.md §11) declared `pub fn`s get no body; its other functions are
    // lowered only where reached, in the whole program too: its consumers' check reads nothing
    // else of it.
    let header: FxSet<FileId> = (source_files.iter())
        .filter(|f| f.header)
        .map(|f| f.id)
        .collect();
    let tasks: Vec<FnTask> = (d.fns.iter())
        .filter(|f| !duplicate_fns.contains(&f.id))
        .map(|f| FnTask {
            item: f.id,
            file: f.file,
            name: &f.cname,
            self_ty: None,
            test: f.test,
            ast: f.ast,
            // A module's own `main` is the root of the program it is when it is the entry, and an
            // export is C's to call.
            judged_as: (!f.public
                && !f.test
                && f.ast.export.is_none()
                && f.ast.name.name != "main")
                .then_some(ItemKind::Function),
        })
        .chain(inherent_tasks.iter().map(|t| FnTask {
            item: t.item_id,
            file: t.file,
            name: &t.core_name,
            self_ty: Some(&t.self_ty),
            test: false,
            ast: t.method,
            judged_as: (!t.provided).then_some(ItemKind::Method),
        }))
        .chain(
            (d.provided.iter().zip(&provided_names)).map(|(p, name)| FnTask {
                item: p.id,
                file: p.file,
                name,
                self_ty: Some(&self_param_ty),
                test: false,
                ast: p.ast,
                judged_as: None,
            }),
        )
        .collect();
    // A generic function is lowered whatever file holds it when the program's are: the
    // instances generated below call it, which no body names.
    let templates: Vec<FnTask> = (d.templates.iter().zip(&each_fns).zip(&each_names))
        .filter(|((t, _), _)| (env.decls.template(&t.cname).expect("declared")).valid)
        .filter_map(|((t, f), each)| {
            Some(FnTask {
                item: t.id,
                file: t.file,
                name: each,
                self_ty: None,
                test: false,
                ast: f.as_ref()?,
                judged_as: None,
            })
        })
        .collect();
    // A function lowered without its body: one a rejected program's elaboration leaves out,
    // and a header's declared one.
    // An import's with no entry is too: its `.iface` is stale, never its body checked.
    let unentered = |t: &FnTask| {
        imports.contains(&t.file)
            && t.ast.evaluable != crate::syntax::Evaluable::Declared
            && env.decls.fn_sig(t.name).is_some_and(|f| f.public)
    };
    let mut opaque_fns: Vec<bool> = (tasks.iter())
        .map(|t| {
            left_out.absent.contains(&t.ast.body.span)
                || (header.contains(&t.file)
                    && env.rows.slots(t.name).is_none()
                    && (opaque.get(t.file, t.name).is_some() || unentered(t)))
        })
        .collect();
    let fn_root = |(t, opaque): (&FnTask, &bool)| match std {
        _ if imports.contains(&t.file) => false,
        // A header's `const fn` too: a Core W file that imports one names it past this lowering.
        Std::Whole => {
            !header.contains(&t.file)
                || env.rows.slots(t.name).is_some()
                || *opaque
                || t.ast.evaluable == crate::syntax::Evaluable::Declared
        }
        Std::Reached(_) => !in_std.contains(&t.file),
    };
    // A std handler whose answer its clauses may infer is lowered in its place: a `with` of it
    // lowered after it reads that answer.
    let infers = |name: &str| {
        let h = env.decls.handler(name).expect("declared");
        matches!(h.answer, HandlerAnswer::Open)
            && (h.clause_kinds.values())
                .any(|k| matches!(k, Kind::Fallible | Kind::Raise | Kind::Linear | Kind::Once))
    };
    let eager: Vec<usize> = (d.handlers.iter().enumerate())
        .filter(|(_, h)| !root_file(h.file) && infers(&h.cname))
        .map(|(i, _)| i)
        .collect();
    let bodies = PerPass {
        handlers: (d.handlers.iter().enumerate())
            .map(|(i, h)| {
                let sig = env.decls.handler(&h.cname).expect("declared");
                Entry {
                    name: &h.cname,
                    file: h.file,
                    root: root_file(h.file) || eager.contains(&i),
                    foreign_of: sig.foreign.map(|_| sig.effect.as_str()),
                }
            })
            .collect(),
        impls: (trait_impl_tasks.iter())
            .map(|t| {
                let file = d.origin(t.item_id).file;
                Entry::new(&t.handler_name, file, root_file(file))
            })
            .collect(),
        structs: (d.structs.iter())
            .map(|s| Entry::new(&s.cname, s.file, root_file(s.file)))
            .collect(),
        fns: (tasks.iter().zip(&opaque_fns))
            .map(|to| Entry::new(to.0.name, to.0.file, fn_root(to)))
            .collect(),
        templates: (templates.iter())
            .map(|t| Entry::new(t.name, t.file, root_file(t.file)))
            .collect(),
        externs: (d.externs.iter())
            .map(|x| Entry::new(&x.cname, x.file, root_file(x.file)))
            .collect(),
        consts: (d.consts.iter())
            .map(|c| Entry::new(&c.cname, c.file, root_file(c.file)))
            .collect(),
    };
    let early = Early {
        bounds: prog.limits.split_off(start.bounds),
        enums: prog.enums.split_off(start.enums),
        effects: prog.effects.split_off(start.effects),
        canons: prog.canons.split_off(start.canons),
    };
    let prelude_handlers = prog.handlers.len();
    let mut out = Output {
        prog,
        types,
        try_exits,
        closures: Vec::new(),
        instances: Vec::new(),
        failed_bodies,
    };
    let mut symbols: FxMap<String, Vec<Item>> = FxMap::default();
    let linked = (d.externs.iter().enumerate()).filter_map(|(i, x)| {
        let symbol = env.decls.extern_decl(&x.cname)?.symbol()?.to_string();
        Some((symbol, Item::Body(Pass::Extern, i)))
    });
    let exported = (tasks.iter().enumerate()).filter_map(|(i, t)| {
        let symbol = env.decls.fn_sig(t.name)?.export.clone()?;
        Some((symbol, Item::Body(Pass::Fn, i)))
    });
    for (symbol, item) in linked.chain(exported) {
        symbols.entry(symbol).or_default().push(item);
    }
    let mut demand = Demand::new(
        &early,
        bodies,
        |s| root_file(s.file),
        unwritten,
        symbols,
        prior,
    );
    demand.follow_runs(!imports.is_empty());
    // The private items of the judged files, each judged by whether a root reaches it
    // (`unused::unreached`), with what its warning says.
    let judged_items = judge_items(&env, &d, &tasks, &mut demand);
    let mut lowered = Bodies {
        handlers: none_of(d.handlers.len()),
        impls: none_of(trait_impl_tasks.len()),
        structs: none_of(d.structs.len()),
        fns: none_of(tasks.len()),
        templates: none_of(templates.len()),
        externs: none_of(d.externs.len()),
        consts: none_of(d.consts.len()),
    };
    // What the bodies lowered so far made beside their items, scanned.
    let mut made = (0, 0);
    loop {
        demand.scan_early(&early);
        while let Some(i) = demand.next(Pass::Handler) {
            let h = &d.handlers[i];
            // A handler lowered after its place reads the answers of the later handlers as
            // the passes in order would, before they are inferred.
            let masked: Vec<(&str, Ty)> = (eager.iter().filter(|&&j| j > i))
                .filter_map(|&j| {
                    let name = d.handlers[j].cname.as_str();
                    // Read first: only an inferred answer is masked, so a handler still `Open`
                    // is never copied out of its shared `Arc`.
                    match &env.decls.handler(name).expect("declared").answer {
                        HandlerAnswer::Inferred(_) => {}
                        HandlerAnswer::Open => return None,
                        HandlerAnswer::Declared(_) => unreachable!("an eager handler infers"),
                    }
                    let hs = env.decls.handler_mut(name).expect("declared");
                    match std::mem::replace(&mut Arc::make_mut(hs).answer, HandlerAnswer::Open) {
                        HandlerAnswer::Inferred(t) => Some((name, t)),
                        HandlerAnswer::Open | HandlerAnswer::Declared(_) => {
                            unreachable!("read as inferred above")
                        }
                    }
                })
                .collect();
            let h_decl = lower_handler_item(&mut env, &mut out, h.id, &h.cname, h.ast, false);
            for (name, t) in masked {
                let hs = env.decls.handler_mut(name).expect("declared");
                Arc::make_mut(hs).answer = HandlerAnswer::Inferred(t);
            }
            demand.enter(Some(Item::Body(Pass::Handler, i)));
            demand.handler_decl(&h_decl);
            lowered.handlers[i] = Some(d.rebased(h_decl, h.id));
            scan_made(&mut demand, &mut env, &out, &mut made);
        }
        while let Some(k) = demand.next(Pass::Impl) {
            let task = &trait_impl_tasks[k];
            env.rows.enter(&task.handler_name);
            let h_decl = lower_trait_impl_item(&mut env, &mut out, task);
            env.rows.leave();
            demand.enter(Some(Item::Body(Pass::Impl, k)));
            demand.handler_decl(&h_decl);
            lowered.impls[k] = Some(d.rebased(h_decl, task.item_id));
            scan_made(&mut demand, &mut env, &out, &mut made);
        }
        while let Some(i) = demand.next(Pass::Struct) {
            let s = &d.structs[i];
            let s_decl = lower_struct_item(&mut env, &mut out, s.id, &s.cname, s.ast);
            demand.enter(Some(Item::Body(Pass::Struct, i)));
            demand.struct_decl(&s_decl);
            lowered.structs[i] = Some(d.rebased(s_decl, s.id));
            scan_made(&mut demand, &mut env, &out, &mut made);
        }
        while let Some(i) = demand.next(Pass::Fn) {
            let t = &tasks[i];
            let f_decl = match opaque_fns[i] {
                true => {
                    let mut f_decl = opaque_fn(&env, &mut out.prog, t);
                    if left_out.absent.contains(&t.ast.body.span) {
                        f_decl.test = t.test;
                        out.prog.absent.fns.insert(f_decl.name.clone());
                    } else if opaque.get(t.file, t.name).is_none() {
                        out.prog.interfaces.unentered.insert(f_decl.name.clone());
                    }
                    f_decl
                }
                false => t.lower(&mut env, &mut out),
            };
            demand.enter(Some(Item::Body(Pass::Fn, i)));
            demand.fn_decl(&f_decl);
            lowered.fns[i] = Some(d.rebased(f_decl, t.item));
            scan_made(&mut demand, &mut env, &out, &mut made);
        }
        while let Some(i) = demand.next(Pass::Template) {
            let t = &templates[i];
            let f_decl = t.lower(&mut env, &mut out);
            demand.enter(Some(Item::Body(Pass::Template, i)));
            demand.fn_decl(&f_decl);
            lowered.templates[i] = Some(d.rebased(f_decl, t.item));
            scan_made(&mut demand, &mut env, &out, &mut made);
        }
        while let Some(i) = demand.next(Pass::Extern) {
            let x = &d.externs[i];
            let x_decl = lower_extern_item(&mut env, &mut out, x.id, &x.cname, x.ast);
            demand.enter(Some(Item::Body(Pass::Extern, i)));
            demand.extern_decl(&x_decl);
            lowered.externs[i] = Some(d.rebased(x_decl, x.id));
            scan_made(&mut demand, &mut env, &out, &mut made);
        }
        while let Some(i) = demand.next(Pass::Const) {
            let c = &d.consts[i];
            let c_decl = lower_const_item(&mut env, &mut out, c);
            demand.enter(Some(Item::Body(Pass::Const, i)));
            demand.const_decl(&c_decl);
            lowered.consts[i] = Some(d.rebased(c_decl, c.id));
            scan_made(&mut demand, &mut env, &out, &mut made);
        }
        demand.scan_early(&early);
        if demand.waiting() {
            continue;
        }
        // What a `const`'s run may enter has its body, an import's declared function too.
        if let Some(item) = demand.next_run() {
            demand.enter(Some(item));
            match item {
                Item::Body(Pass::Fn, i)
                    if opaque_fns[i] && !left_out.absent.contains(&tasks[i].ast.body.span) =>
                {
                    if imports.contains(&tasks[i].file) {
                        opaque_fns[i] = false;
                        let name = tasks[i].name;
                        out.prog.interfaces.unentered.remove(name);
                        out.prog.interfaces.run.insert(name.to_string());
                        demand.again(item);
                    }
                }
                Item::Body(Pass::Fn, i) => {
                    lowered.fns[i].iter().for_each(|f| demand.fn_decl(f));
                }
                Item::Body(Pass::Template, i) => {
                    (lowered.templates[i].iter()).for_each(|f| demand.fn_decl(f));
                }
                Item::Body(Pass::Handler, i) => {
                    (lowered.handlers[i].iter()).for_each(|h| demand.handler_decl(h));
                }
                Item::Body(Pass::Impl, i) => {
                    (lowered.impls[i].iter()).for_each(|h| demand.handler_decl(h));
                }
                Item::Body(Pass::Struct, i) => {
                    (lowered.structs[i].iter()).for_each(|s| demand.struct_decl(s));
                }
                Item::Body(Pass::Extern, i) => {
                    (lowered.externs[i].iter()).for_each(|x| demand.extern_decl(x));
                }
                Item::Body(Pass::Const, i) => {
                    (lowered.consts[i].iter()).for_each(|c| demand.const_decl(c));
                }
                Item::Bound(_) | Item::Enum(_) | Item::Effect(_) | Item::Canon(_) => {
                    demand.again(item);
                }
            }
            continue;
        }
        if out.instances.is_empty() {
            break;
        }
        // The handlers of each `H::<X>` the bodies install (surface.md §3), anchored at the
        // item of the first `with` installing it.
        let before = out.prog.handlers.len();
        emit_instances(&mut env, &mut out, &d);
        made.1 = 0;
        demand.enter(None);
        for h in &out.prog.handlers[before..] {
            demand.handler_decl(h);
        }
        scan_made(&mut demand, &mut env, &out, &mut made);
    }
    let exported: Vec<(String, FileId)> = match export {
        true => demand.item_files().collect(),
        false => Vec::new(),
    };
    let Kept {
        left_out,
        bounds: kept_bounds,
        enums: kept_enums,
        effects: kept_effects,
        canons: kept_canons,
        named,
    } = demand.finish(&early);
    // What an item reaches, and what a name meant to resolve through an import, is known only
    // once every body lowered; which of them a program with errors reports is
    // `SRule::warns`'s. A program whose files hold no root reports no unused item: all would be.
    // A module the file's code reaches without naming its items (a method, a trait's impls) is
    // loaded by a `use` of it: when no used import of the file loads it, its first import is
    // used, the one that keeps it loaded.
    let rescued: Vec<_> = (env.scope.modules())
        .flat_map(|(file, m)| {
            let targets = &m.import_targets;
            let (uses, named) = (&env.uses, &named);
            (targets.iter().enumerate())
                .filter(move |&(k, &(t, _))| {
                    named.crossed(file, t)
                        && !targets[..k].iter().any(|&(u, _)| u == t)
                        && !(targets.iter()).any(|&(u, j)| u == t && uses.is_imported(j))
                })
                .map(|(_, &(_, i))| i)
        })
        .collect();
    for i in rescued {
        env.uses.use_import(i);
    }
    let (judged_items, rooted) = judged_items;
    let mut unused = match rooted {
        true => unreached_items(named, judged_items),
        false => Vec::new(),
    };
    unused.extend(unwritten_mut_fields(
        &env,
        &d,
        &lowered.handlers,
        &out.failed_bodies,
    ));
    let mut unreached = Unreached::default();
    // A header's function no body calls is left out of the whole program too (§11 "Headers"):
    // no item, as it was before the cut, so only the cut records what it leaves out.
    let cut = matches!(std, Std::Reached(_)) || !imports.is_empty();
    if cut {
        for (pass, names) in left_out.iter() {
            for &name in names {
                unreached.names.insert(name.to_string());
                let tparams = match pass {
                    Pass::Handler | Pass::Impl => env.decls.handler(name).map(|h| &h.tparams[..]),
                    Pass::Struct => env.decls.struct_decl(name).map(|s| &s.tparams[..]),
                    Pass::Fn | Pass::Template => env.decls.fn_sig(name).map(|f| &f.tparams[..]),
                    Pass::Extern | Pass::Const => None,
                };
                unreached_traits(tparams.unwrap_or_default(), &mut unreached.traits);
            }
        }
    }
    drop(tasks);
    // What runs for a function nothing reaches is not reached either.
    let idle: FxSet<String> = (early.canons.iter())
        .flat_map(|c| &c.overrides)
        .filter(|o| left_out.fns.contains(&o.by.as_str()))
        .map(|o| o.by.clone())
        .collect();
    let Early {
        bounds,
        enums,
        effects,
        canons,
    } = early;
    let Bodies {
        handlers,
        impls,
        structs,
        fns,
        templates,
        externs,
        consts,
    } = lowered;
    let p = &mut out.prog;
    for (b, kept) in bounds.into_iter().zip(kept_bounds) {
        match kept {
            true => p.limits.push(b),
            false => _ = unreached.names.insert(b.name),
        }
    }
    for (e, kept) in enums.into_iter().zip(kept_enums) {
        match kept {
            true => p.enums.push(e),
            false => {
                unreached_traits(&e.tparams, &mut unreached.traits);
                unreached
                    .names
                    .extend(e.variants.into_iter().map(|v| v.name));
                unreached.names.insert(e.name);
            }
        }
    }
    for (e, kept) in effects.into_iter().zip(kept_effects) {
        match kept {
            true => p.effects.push(e),
            false => {
                unreached_traits(&e.tparams, &mut unreached.traits);
                unreached.names.insert(e.name);
            }
        }
    }
    for (i, (mut c, kept)) in canons.into_iter().zip(kept_canons).enumerate() {
        c.overrides.retain(|o| !idle.contains(&o.by));
        match kept {
            true => p.canons.push(c),
            // One no impl writes is of the program only where its type is.
            false if unwritten <= i => {}
            false => {
                unreached_traits(&c.tparams, &mut unreached.traits);
                unreached.traits.insert(c.effect);
            }
        }
    }
    let glue = p.handlers.split_off(prelude_handlers);
    p.handlers
        .extend(handlers.into_iter().chain(impls).flatten());
    p.handlers.extend(glue);
    p.structs.extend(structs.into_iter().flatten());
    p.fns.extend(fns.into_iter().chain(templates).flatten());
    p.externs.extend(externs.into_iter().flatten());
    p.consts.extend(consts.into_iter().flatten());
    p.unreached = std::sync::Arc::new(unreached);

    // The items closure literals at closure-trait bounds elaborated to (surface.md §5), their
    // spans anchored at the item each literal is written in.
    for g in std::mem::take(&mut out.closures) {
        out.prog.structs.push(d.rebased(g.strukt, g.enclosing));
        out.prog.handlers.push(d.rebased(g.handler, g.enclosing));
        out.prog.canons.push(d.rebased(g.canon, g.enclosing));
    }

    env.report.account_error_nodes();

    // Each trait effect at its row's instance, each item generic in rows copied per row
    // (design decision 74).
    if !env.report.has_errors() {
        super::rows::instantiate(&mut env, &mut out.prog, &mut d.origins, &mut copied, start);
    }
    // What the declaration passes did not take is left out too, named as what `demand` cut.
    if cut {
        let unreached = std::sync::Arc::get_mut(&mut out.prog.unreached).expect("not shared");
        unreached.names.extend(env.decls.take_left_out());
    }
    // What the judged files wrote that does nothing (design decision 91), reported last;
    // the set's uses taken, so a later set judges its own.
    let uses = std::mem::take(&mut env.uses);
    uses.unread_binders(sources, &mut unused);
    uses.unused_imports(sources, &mut unused);
    uses.maps(sources, &mut unused);
    let warnings = unused.iter().map(|u| u.warning(sources)).collect();
    env.report.body(Vec::new(), warnings);
    let origins = std::mem::take(&mut d.origins);
    (env, out, origins, copied, exported)
}

/// The declarations the body passes lowered, by each pass's list: `None` where none was
/// reached.
struct Bodies {
    handlers: Vec<Option<HandlerDecl>>,
    impls: Vec<Option<HandlerDecl>>,
    structs: Vec<Option<StructDecl>>,
    fns: Vec<Option<FnDecl>>,
    templates: Vec<Option<FnDecl>>,
    externs: Vec<Option<ExternDecl>>,
    consts: Vec<Option<ConstDecl>>,
}

fn none_of<T>(n: usize) -> Vec<Option<T>> {
    (0..n).map(|_| None).collect()
}

/// Adds the trait effects the `canon` and `reflect` bounds of `tparams`, an unreached item's,
/// name (`Unreached::traits`).
fn unreached_traits(tparams: &[TypeParam], traits: &mut std::collections::BTreeSet<String>) {
    for b in tparams.iter().map(|tp| &tp.bound) {
        traits.extend(b.canon.iter().map(|c| c.effect.clone()));
        traits.extend((b.reflect.iter().flat_map(|r| &r.traits)).map(|(n, _)| n.clone()));
    }
}

/// Reaches what the bodies lowered since `made` made beside their items: each closure
/// literal's struct, handler and `canon` declaration (surface.md §5), for each instance of
/// an effect-generic handler, what its glue will name (surface.md §3): the generic function,
/// `std::effect`'s `Op` and `Forward`; and each `const` a pattern names (§5 "Patterns").
fn scan_made(demand: &mut Demand<'_>, env: &mut Env, out: &Output, made: &mut (usize, usize)) {
    for c in env.uses.take_matched() {
        demand.reach(&c);
    }
    for g in &out.closures[made.0..] {
        demand.struct_decl(&g.strukt);
        demand.handler_decl(&g.handler);
        demand.canon_decl(&g.canon);
    }
    for inst in &out.instances[made.1..] {
        demand.reach(&inst.template.each);
        demand.reach(generic::OP);
        demand.reach(generic::FORWARD);
    }
    *made = (out.closures.len(), out.instances.len());
}

/// An item's capability parameters (its row's, then one per trait bound of its type parameters)
/// and type parameters, and each row atom's capability names.
struct ItemCaps {
    caps: Vec<CapParam>,
    tparams: Vec<TypeParam>,
    atom_to_caps: HashMap<String, Vec<String>>,
}

/// Lowers the handlers of each instance the bodies lowered so far installed (surface.md §3),
/// their spans anchored at the surface item holding the first `with` that installs it.
fn emit_instances(env: &mut Env, out: &mut Output, d: &Decls<'_>) {
    for inst in std::mem::take(&mut out.instances) {
        let at = inst.at;
        let anchor = d.holding(at).map(|(id, _)| id);
        for (name, h) in generic::glue(env, &inst) {
            let id = ItemId(out.prog.items.len() as u32);
            out.prog.items.push(Default::default());
            let decl = lower_handler_item(env, out, id, &name, &h, true);
            out.prog.handlers.push(match anchor {
                Some(a) => d.rebased(decl, a),
                None => decl,
            });
        }
    }
}

/// A function or inherent method to lower in pass 7.
struct FnTask<'a> {
    item: ItemId,
    file: FileId,
    name: &'a str,
    self_ty: Option<&'a Ty>,
    test: bool,
    ast: &'a ast::Fn,
    /// What `S-UnusedItem` calls it when it is private (a function written neither `pub` nor
    /// `#[test]`, not named `main`; an inherent method); `None` for what no root need reach.
    judged_as: Option<ItemKind>,
}

impl FnTask<'_> {
    fn lower(&self, env: &mut Env, out: &mut Output) -> FnDecl {
        env.rows.enter(self.name);
        let f = lower_fn_item(env, out, self);
        env.rows.leave();
        f
    }
}

fn lower_fn_item(env: &mut Env, out: &mut Output, t: &FnTask) -> FnDecl {
    let (item_id, core_name, self_ty, f, test) = (t.item, t.name, t.self_ty, t.ast, t.test);
    let fsig = FnSig::clone(env.decls.fn_sig(core_name).expect("declared"));
    let ret_ity = ITy::from_ty(&fsig.ret);
    let bound = (fsig.limit.as_ref()).map(|b| (b.to_string(), env.resolve_bound(b)));
    let root = test || fsig.export.is_some() || (core_name == "main" && self_ty.is_none());
    let exposure = match (fsig.public, root) {
        (true, _) => super::super::Exposure::Pub,
        (false, true) => super::super::Exposure::Main,
        (false, false) => super::super::Exposure::Private,
    };
    // A row goes after the result type, before `requires`, `ensures` and `where`; with none of
    // those and no result type, before the body.
    let clauses = !(f.requires.is_empty() && f.ensures.is_empty() && f.wheres.is_empty());
    let row = super::expr::FnRow {
        function: f.name.name.clone(),
        row: match (f.row.last(), &f.ret) {
            (Some(a), _) => Some(super::super::RowEnd::Atom(a.span)),
            (None, Some(ret)) if clauses => Some(super::super::RowEnd::Result(ret.span)),
            (None, None) if clauses => None,
            (None, _) => Some(super::super::RowEnd::Body(f.body.span)),
        },
        exposure,
        names: (f.row.iter())
            .map(|a| a.name.as_ref().unwrap_or(&a.atom.name).name.clone())
            .collect(),
        closes: f.evaluable == crate::syntax::Evaluable::Implied
            && fsig.ensures.is_empty()
            && bound.is_none(),
        bound,
    };
    let cx = BodyContext {
        item: item_id,
        tparams: &fsig.tparams,
        caps: &fsig.caps,
        self_ty: self_ty.cloned(),
        of: BodyOf::Fn(row),
    };
    let mut bl = BodyLowerer::open(env, cx);
    let receivers = fsig.params.len() - f.params.len();
    let binders = first_binders(&f.params);
    let spec = BodySpec {
        ret: &ret_ity,
        method: f.recv.is_some(),
        tail: true,
        scoped: false,
    };
    let twice = super::expr::listed_twice(f.params.iter().map(|p| p.name.name.as_str()));
    let bind = |bl: &mut BodyLowerer<'_>| {
        bl.report_shared_binders(&f.params, &f.body);
        for (i, p) in fsig.params.iter().enumerate() {
            let surface = (i.checked_sub(receivers)).map_or(&p.name, |i| &f.params[i].name.name);
            match twice.contains(&surface.as_str()) {
                true => bl.unjudged(|bl| bind_param(bl, &binders, surface, p)),
                false => bind_param(bl, &binders, surface, p),
            }
        }
        // A parameter the signature names (a fact, a borrow's origin) is part of its contract,
        // read or not.
        let mut roots = Vec::new();
        let facts = (fsig.requires.iter()).chain(fsig.ensures.iter().map(|e| &e.fact));
        let tys = (fsig.params.iter().map(|p| &p.ty)).chain([&fsig.ret]);
        super::unused::named_roots(tys, facts, &mut roots);
        for r in roots {
            bl.read_core(r);
        }
        // One written in a fact's constant part is S-Name's error, never also unused: alone
        // (`N - a`) or inside a lifted operand (`a * N`).
        let written = (f.requires.iter()).chain(f.ensures.iter().flat_map(|c| &c.facts));
        for t in written.flat_map(|x| [&x.lhs, &x.rhs]) {
            for (_, k) in &t.consts {
                if let ast::TermConst::Unreachable(id) = k {
                    bl.read_local(&id.name);
                }
            }
        }
        bl.read_spoken(Span {
            hi: f.body.span.lo,
            ..f.name.span
        });
    };
    let body = bl.lower_body(spec, bind, &f.body, |_, _| {});
    bl.close(out);

    FnDecl {
        public: fsig.public,
        evaluable: t.ast.evaluable,
        is_unsafe: t.ast.is_unsafe,
        export: fsig.export,
        test,
        inline: f.inline.map(|(h, _)| h),
        name: fsig.name,
        caps: fsig.caps,
        params: fsig.params,
        ret: fsig.ret,
        ret_span: fsig.ret_span,
        limit: fsig.limit,
        limit_span: fsig.limit_span,
        requires: fsig.requires,
        ensures: fsig.ensures,
        body,
        span: fsig.span,
        tparams: fsig.tparams,
    }
}

/// The private items of the judged files, each by its index in the reach and the warning it
/// is when no root reaches it, each a candidate of `demand` from here on; and whether the
/// judged files hold a root (a `pub` item, a test, a `main`, an `impl`).
fn judge_items(
    env: &Env,
    d: &Decls<'_>,
    tasks: &[FnTask<'_>],
    demand: &mut Demand<'_>,
) -> (Vec<(u32, Unused)>, bool) {
    let rooted = std::cell::Cell::new(d.impls.iter().any(|i| env.uses.judged(i.file)));
    let private = |file: FileId, public: bool| {
        let judged = env.uses.judged(file);
        rooted.set(rooted.get() || (judged && public));
        judged && !public
    };
    let mut found: Vec<(Item, ItemKind, Span)> = Vec::new();
    for (i, h) in d.handlers.iter().enumerate() {
        let foreign = (env.decls.handler(&h.cname)).is_some_and(|s| s.foreign.is_some());
        if private(h.file, h.public) && !foreign {
            found.push((
                Item::Body(Pass::Handler, i),
                ItemKind::Handler,
                h.ast.name.span,
            ));
        }
    }
    for (i, s) in d.structs.iter().enumerate() {
        if private(s.file, s.public) {
            found.push((
                Item::Body(Pass::Struct, i),
                ItemKind::Struct,
                s.ast.name.span,
            ));
        }
    }
    for (i, t) in tasks.iter().enumerate() {
        let public = env.decls.fn_sig(t.name).is_some_and(|s| s.public);
        match t.judged_as {
            Some(kind) if private(t.file, public) => {
                found.push((Item::Body(Pass::Fn, i), kind, t.ast.name.span));
            }
            Some(_) => {}
            None => rooted.set(rooted.get() || env.uses.judged(t.file)),
        }
    }
    // A `const` elaboration lifted out of a length or a fact term is no item the program wrote,
    // and a `const _` is a compile-time check, a root of the reach.
    for (i, c) in d.consts.iter().enumerate() {
        let written = (c.ast.lifted.as_ref()).is_none_or(|l| l.from == ast::LiftedFrom::Block);
        if private(c.file, c.public) && written {
            found.push((Item::Body(Pass::Const, i), ItemKind::Const, c.ast.name.span));
        }
    }
    let enums = d.enums.iter().map(|e| (e, ItemKind::Enum, e.ast.name.span));
    let effects = d.effects.iter().map(|e| {
        (
            e.cname.as_str(),
            e.file,
            e.public,
            ItemKind::Effect,
            e.ast.name.span,
        )
    });
    let traits = d.traits.iter().map(|t| {
        (
            t.cname.as_str(),
            t.file,
            t.public,
            ItemKind::Trait,
            t.ast.name.span,
        )
    });
    let early = (enums.map(|(e, k, at)| (e.cname.as_str(), e.file, e.public, k, at)))
        .chain(effects)
        .chain(traits);
    for (cname, file, public, kind, at) in early {
        if private(file, public)
            && let Some(item) = demand.item(cname)
        {
            found.push((item, kind, at));
        }
    }
    let found = (found.into_iter())
        .map(|(item, kind, at)| (demand.judge(item), Unused::Item { kind, at }))
        .collect();
    (found, rooted.get())
}

/// The items of `judged` no root reaches over what each item names (`named`).
fn unreached_items(named: Named, judged: Vec<(u32, Unused)>) -> Vec<Unused> {
    let n = named.len();
    let Named {
        mut candidates,
        mut edges,
        rooted,
        ..
    } = named;
    for (i, _) in &judged {
        if rooted.contains(*i) {
            candidates.remove(*i);
        }
    }
    let gone = super::unused::unreached(n, &mut edges, &candidates);
    (judged.into_iter())
        .filter(|(i, _)| gone.contains(*i))
        .map(|(_, u)| u)
        .collect()
}

/// Each field a judged handler declares `mut` that none of its clauses and no `finally`
/// writes or borrows `&mut`, as R-SharedState reads its writes (`check::plain_writes`): no
/// program it accepts needs the `mut`. A handler whose body failed to lower is not judged.
fn unwritten_mut_fields(
    env: &Env,
    d: &Decls<'_>,
    lowered: &[Option<HandlerDecl>],
    failed: &[ItemId],
) -> Vec<Unused> {
    let mut out = Vec::new();
    for (h, decl) in d.handlers.iter().zip(lowered) {
        let Some(decl) = decl else {
            continue;
        };
        if !env.uses.judged(h.file)
            || failed.contains(&h.id)
            || !h.ast.fields.iter().any(|p| p.mutable)
        {
            continue;
        }
        let written = crate::check::plain_writes(decl);
        for p in h.ast.fields.iter().filter(|p| p.mutable) {
            // A write of `self` whole writes every field.
            if (written.iter()).any(|(_, f)| f.as_ref().is_none_or(|f| *f == p.name.name)) {
                continue;
            }
            out.push(Unused::Mut {
                at: Span {
                    hi: p.span.lo + 3,
                    ..p.span
                },
                field: p.name.span,
                removal: Span {
                    hi: p.name.span.lo,
                    ..p.span
                },
            });
        }
    }
    out
}
