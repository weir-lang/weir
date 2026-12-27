//! Item environment and name resolution (surface.md §3, §11).

pub mod decls;
pub mod layered;
pub mod methods;
pub mod records;
mod register;
pub mod report;
pub mod rows;
pub mod scope;

use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

use super::super::nav::{Nav, Target};
use super::super::read::parse::{core_type_word, hidable_type};
use super::super::{
    EditFix, ItemPath, ItemPaths, Names, SRule, SurfaceError, UnsafeDenied, read::ast,
};
use super::ity::ITy;
use super::unused::ImportId;
use crate::prelude::{CT, HEAP};
use crate::syntax::{
    BoundDecl, CALLER, Destr, Dispatch, Ensure, FOREIGN_REGION, FileId, Foreign, HOME,
    HandlerAttrs, Kind, Param, Policy, Program, Recv, Require, Span, TYPE_KEYWORDS, Ty,
    TypeBoundDecl, TypeParam,
};

use records::Records;
pub(crate) use records::{RowUse, RowUseAtom, TraitMethod};
use report::Report;

/// The substitution instantiating `tparams`' type (not region) parameters with `args`.
pub fn subst_for<T: Clone>(tparams: &[TypeParam], args: &[T]) -> Vec<(String, T)> {
    TypeParam::types(tparams)
        .zip(args)
        .map(|(tp, a)| (tp.name.clone(), a.clone()))
        .collect()
}

/// The hidden type parameter a bound on `owner` adds for associated type `name`: no surface
/// identifier contains `__`, so it names nothing written.
pub fn hidden_name(owner: &str, name: &str) -> String {
    format!("{owner}__{name}")
}

/// How many of `tparams`' type parameters are hidden (`hidden_name`): they come last.
pub fn hidden_count(tparams: &[TypeParam]) -> usize {
    TypeParam::types(tparams)
        .filter(|tp| tp.name.contains("__"))
        .count()
}

/// The position of the first of `items` each name `name` gives: a lookup by name in one step
/// where `iter().position` would scan.
pub fn first_index<'a, T>(
    items: &'a [T],
    name: impl Fn(&'a T) -> &'a String,
) -> HashMap<&'a str, usize> {
    let mut out = HashMap::with_capacity(items.len());
    for (i, t) in items.iter().enumerate() {
        out.entry(name(t).as_str()).or_insert(i);
    }
    out
}

/// The surface's built-in type names: Core W's it writes too, and `Atomic` (`Atomic<T>`).
pub fn builtin_type(name: &str) -> bool {
    name == "Atomic" || TYPE_KEYWORDS.contains(&name) && !core_type_word(name)
}

/// `event` and `abort`: Core W expression forms the surface writes as calls, so no item or local
/// takes either name.
pub fn is_expr_form(name: &str) -> bool {
    matches!(name, "event" | "abort")
}

/// Whether `c` is a `const _` (`ast::LiftedFrom::Check`).
pub(super) fn is_check(c: &ast::Const) -> bool {
    matches!(&c.lifted, Some(l) if l.from == ast::LiftedFrom::Check)
}

/// `syntax::reserved_decl_name` over the surface's type names (`builtin_type`).
pub fn reserved_decl_name(name: &str, handler: bool) -> Option<&'static str> {
    match name {
        "Atomic" => Some("a built-in type name"),
        _ if is_expr_form(name) => Some("a built-in expression form"),
        _ if core_type_word(name) => None,
        _ => crate::syntax::reserved_decl_name(name, handler),
    }
}

#[derive(Clone, Debug)]
pub struct FnSig {
    pub public: bool,
    pub name: String,
    /// Its C symbol, of an `export "C" fn`.
    pub export: Option<String>,
    pub tparams: Vec<TypeParam>,
    pub caps: Vec<crate::syntax::CapParam>,
    pub params: Vec<Param>,
    pub ret: Ty,
    pub ret_span: Span,
    /// Its limit, written `within B` (`FnDecl::limit`), in Core W names.
    pub limit: Option<crate::syntax::BoundExpr>,
    /// That `B`'s span, else the sig's return or name (`FnDecl::limit_span`).
    pub limit_span: Span,
    pub requires: Vec<Require>,
    /// Its result facts (R-EnsureFact), as Core W names them.
    pub ensures: Vec<Ensure>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct HandlerSig {
    pub name: String,
    pub tparams: Vec<TypeParam>,
    pub caps: Vec<crate::syntax::CapParam>,
    pub fields: Vec<Param>,
    pub effect: String,
    pub effect_args: Vec<(Ty, Span)>,
    pub attrs: HandlerAttrs,
    /// `link` or `model`: a foreign effect's handler the root installs (W-Root clause 6).
    pub foreign: Option<Foreign>,
    pub finally_cap: Option<String>,
    pub span: Span,
    /// The kinds of the handler's clauses, those its `..c` stands for included (op_name -> kind).
    pub clause_kinds: HashMap<String, Kind>,
    /// What its `..c` forwards.
    pub forwarded: Forwarded,
    pub answer: HandlerAnswer,
}

/// The ops a handler's `..c` writes a clause for, in the effect's order, and the name its
/// clauses know `c` by (surface.md §3 "Forwarding"); none for a handler with no `..`.
#[derive(Clone, Debug, Default)]
pub struct Forwarded {
    pub cap: String,
    pub ops: Vec<String>,
}

/// A handler's answer type, the type of its `with`s.
#[derive(Clone, Debug)]
pub enum HandlerAnswer {
    /// No clause fixes it: each `with` takes its body's type.
    Open,
    /// Fixed by a non-tail clause or an `abort(v)`.
    Inferred(Ty),
    /// Written after the effect (`-> T`); clause answers and `with` bodies must have it.
    Declared(Ty),
}

impl HandlerSig {
    /// Whether it is an executor whose `with` answers `Unit`: its `Slots` table holds the
    /// continuation of its body, so its clauses answer before the body has a value.
    pub fn parks_its_body(&self) -> bool {
        matches!(self.answer, HandlerAnswer::Inferred(Ty::Unit))
            && self.fields.iter().any(|f| matches!(f.ty, Ty::Slots(..)))
    }
}

impl HandlerAnswer {
    pub fn ty(&self) -> Option<&Ty> {
        match self {
            HandlerAnswer::Open => None,
            HandlerAnswer::Inferred(t) | HandlerAnswer::Declared(t) => Some(t),
        }
    }
}

#[derive(Clone, Debug)]
pub struct TraitMethodSig {
    pub name: String,
    pub recv: Option<ast::RecvKind>,
    pub params: Vec<Param>,
    pub ret: Ty,
    /// An associated const `const N: T`: a receiver-less op read as `X::N`.
    pub konst: bool,
}

/// A required trait method with type parameters of its own (`fn from_iter<I: Iterator<Item =
/// T>>(iter: I) -> Self;`): no op, since Core W ops take no type parameters, but a function of
/// each implementing type, called on it (`Stack::from_iter(it)`); its shape is checked per impl.
#[derive(Clone, Debug)]
pub struct StaticMethodSig {
    pub name: String,
    pub tparams: usize,
    pub recv: Option<ast::RecvKind>,
    pub params: usize,
    /// The effects its row names itself, by Core W name: not the rows of its type parameters, nor
    /// what a named row stands for.
    pub row: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct TraitSig {
    pub surface_name: String,
    pub file: FileId,
    pub public: bool,
    pub tparams: Vec<TypeParam>,
    /// The associated types: the last `assoc.len()` of `tparams`, in declaration order.
    pub assoc: Vec<String>,
    pub methods: Vec<TraitMethodSig>,
    /// The methods with type parameters of their own, which are no ops.
    pub statics: Vec<StaticMethodSig>,
    /// The trait's row: one capability parameter per effect its methods' rows name, in
    /// first-written order (Core W's `Index::trait_row`); a canonical installation supplies each.
    pub row: Vec<crate::syntax::CapParam>,
    /// For a trait with an empty row, the clause row of its canonical capabilities (R-Canon
    /// clauses 6, 7): `diverge` unless every method is `terminates`; a trait bound's capability
    /// parameter declares it as its bound's `row`.
    pub clause_row: Option<Vec<String>>,
    /// `row E;`: the associated row's name, which each impl fixes (design decision 74).
    pub assoc_row: Option<String>,
}

impl TraitSig {
    /// Whether the trait has a row, written or associated: a bound on it is `canon`, each
    /// method call installing the impl with the row's capabilities (surface.md §10).
    pub fn rowful(&self) -> bool {
        !self.row.is_empty() || self.assoc_row.is_some()
    }
}

#[derive(Clone, Debug)]
pub struct InherentMethod {
    pub core_fn: String,
    pub recv: Option<ast::RecvKind>,
    pub type_tparams: usize,
    pub method_tparams: usize,
    pub file: FileId,
    pub public: bool,
}

/// `const N: T = e;` in an inherent `impl`: the Core W `const` `{head}__N` it is.
#[derive(Clone, Debug)]
pub struct InherentConst {
    pub core: String,
    pub file: FileId,
    pub public: bool,
}

#[derive(Clone, Debug)]
pub struct TraitImplInfo {
    pub handler_name: String,
    pub target_ty: Ty,
    pub tparams: Vec<TypeParam>,
    pub trait_args: Vec<Ty>,
    /// Where the `impl` is written, which a duplicate's S-Coherence notes; a closure's, the
    /// closure literal.
    pub span: Span,
    /// The `Clone` of a `copy` type that writes none (`copy_clones`): its method yields to any
    /// the program wrote.
    pub unwritten: bool,
}

/// The outermost constructor of a type, which two types unify only if they share (a struct's
/// or enum's name, a type parameter's name, else the kind of type): what `TraitImpls` indexes.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Head {
    Named(String),
    Param(String),
    Kind(std::mem::Discriminant<ITy>),
}

impl Head {
    /// `ty`'s head; `None` when it unifies with types of every head (an unsolved variable,
    /// `Error`, `!`).
    pub fn of(ty: &ITy) -> Option<Head> {
        match ty {
            ITy::Var(_) | ITy::Error | ITy::Never => None,
            ITy::Named(n, ..) => Some(Head::Named(n.clone())),
            ITy::Param(n) => Some(Head::Param(n.clone())),
            t => Some(Head::Kind(std::mem::discriminant(t))),
        }
    }

    /// The head of an impl's target, its type parameters `tparams` standing for any type.
    pub fn of_target(target: &Ty, tparams: &[TypeParam]) -> Option<Head> {
        match target {
            Ty::Param(p) if TypeParam::types(tparams).any(|tp| tp.name == *p) => None,
            t => Head::of(&ITy::from_ty(t)),
        }
    }
}

/// A trait's canonical impls in the order they were registered, indexed by the head of their
/// target, so a lookup unifies only the impls whose target can match (an impl `for T` over its
/// own parameter `T` can match any type).
#[derive(Clone, Debug, Default)]
pub struct TraitImpls {
    all: Vec<TraitImplInfo>,
    by_head: HashMap<Head, Vec<usize>>,
    /// The impls whose target has no head.
    open: Vec<usize>,
}

impl TraitImpls {
    pub fn push(&mut self, info: TraitImplInfo) {
        let i = self.all.len();
        match Head::of_target(&info.target_ty, &info.tparams) {
            Some(h) => self.by_head.entry(h).or_default().push(i),
            None => self.open.push(i),
        }
        self.all.push(info);
    }

    /// Keeps only the impls `keep` holds of.
    pub fn retain(&mut self, keep: impl FnMut(&TraitImplInfo) -> bool) {
        let mut all = std::mem::take(&mut self.all);
        all.retain(keep);
        *self = TraitImpls::default();
        for info in all {
            self.push(info);
        }
    }

    pub fn iter(&self) -> std::slice::Iter<'_, TraitImplInfo> {
        self.all.iter()
    }

    /// The impls whose target may unify with a type of head `head` (`None`: any), in
    /// registration order.
    pub fn candidates(&self, head: Option<&Head>) -> Vec<&TraitImplInfo> {
        let Some(h) = head else {
            return self.all.iter().collect();
        };
        let same = self.by_head.get(h).map_or(&[][..], Vec::as_slice);
        let mut out = Vec::with_capacity(same.len() + self.open.len());
        let (mut a, mut b) = (same.iter().peekable(), self.open.iter().peekable());
        loop {
            let next = match (a.peek(), b.peek()) {
                (Some(&&x), Some(&&y)) if x < y => a.next(),
                (Some(_), Some(_)) | (None, Some(_)) => b.next(),
                (Some(_), None) => a.next(),
                (None, None) => break,
            };
            out.push(&self.all[*next.expect("peeked")]);
        }
        out
    }
}

/// A provided trait method (surface.md §10): the generic function `Tr__m` it elaborates to,
/// over `Self_` and the trait's parameters (`trait_tparams` of them), then its own.
#[derive(Clone, Debug)]
pub struct ProvidedMethod {
    pub trait_: String,
    pub core_fn: String,
    pub recv: Option<ast::RecvKind>,
    pub trait_tparams: usize,
    pub method_tparams: usize,
}

#[derive(Clone, Debug)]
pub struct ItemEntry {
    pub core_name: String,
    pub public: bool,
    pub file: FileId,
    /// The import of a judged file that brings it in scope, if one does.
    pub via: Option<ImportId>,
}

/// A struct with a field not written `pub`: only its module names those fields, builds it with a
/// literal or matches it without `..` (surface.md §11).
#[derive(Clone, Debug)]
pub struct StructVis {
    /// The struct's name as declared.
    pub name: String,
    pub file: FileId,
    /// The fields not written `pub`, in declaration order.
    pub private: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub struct ModuleInfo {
    pub stem: String,
    /// The module path (`SourceFile::module`; `a::b` is `["a", "b"]`; empty for an entry outside
    /// every package). The entry's items are named from the root whatever its path.
    pub path: Vec<String>,
    /// Appended to the module's item names in Core W (empty for an entry outside every package).
    pub suffix: String,
    /// The module's own items but its variants, which live in their enums (`variants`).
    pub items: HashMap<String, ItemEntry>,
    pub imported_items: HashMap<String, ItemEntry>,
    /// The Core W names of the variants the module's enums declare, by surface name: several
    /// when enums share one (surface.md §11 "Variant names", step 4).
    pub variants: HashMap<String, Vec<String>>,
    /// The module's effects that declare each op, by the op's name, as messages name them.
    pub ops: HashMap<String, Vec<String>>,
    /// The Core W names of the variants of the enums a `use` imports by type name, by surface
    /// name (step 5), each with the enum's import.
    pub enum_variants: HashMap<String, Vec<(String, Option<ImportId>)>>,
    /// Each module a `use` binds, by the name it binds, with the import that does.
    pub imported_modules: HashMap<String, (FileId, Option<ImportId>)>,
    /// Each judged import with the module it imports from: what a full path through a module a
    /// `use` loads uses.
    pub import_targets: Vec<(FileId, ImportId)>,
    /// Where each name `imported_items` binds is written: the item's name in its `use`, or the
    /// alias after it.
    pub item_bound_at: HashMap<String, Span>,
    /// Where each name `imported_modules` binds is written, and whether it is an alias (`use
    /// std::buf as b;`): a module's last segment, or its alias.
    pub module_bound_at: HashMap<String, (Span, bool)>,
    /// Each item a `use` imports by an alias (`{Buf as B}`): the alias, and the item's own name
    /// in the `use`.
    pub item_aliases: Vec<(ast::Ident, ast::Ident)>,
    /// Each module a `use` line of the file loads, by its full path (`["std", "fs"]`), and each
    /// a path written from a root reaches (`SourceFile::rooted`): a path written with it in
    /// front of an item's name reaches that module.
    pub loaded: HashMap<Vec<String>, FileId>,
    /// Its package's dependencies' names, the roots a path may start at beside `std`.
    pub deps: Vec<String>,
    /// Whether it is in a package, whose name `path` then starts with.
    pub package: bool,
    /// `Some` when its package's manifest does not permit `unsafe` in it (S-Unsafe).
    pub unsafe_denied: Option<UnsafeDenied>,
}

/// The key of a type's inherent methods and trait-impl handler names: a built-in type's name or a
/// nominal type's Core W name.
pub fn ty_head(ty: &ITy) -> Option<&str> {
    Some(match ty {
        ITy::Unit => "Unit",
        ITy::Int => "Int",
        ITy::Bool => "Bool",
        ITy::Char => "char",
        ITy::Str => "Str",
        ITy::Fixed(it) => it.name(),
        ITy::Float(ft) => ft.name(),
        ITy::Waker => "Waker",
        ITy::Fd => "Fd",
        ITy::Boxed(..) => "Box",
        ITy::RRef(..) => "Ref",
        ITy::Gen(..) => "Gen",
        ITy::Rc(c, ..) => c.type_name(),
        ITy::Atomic(..) => "Atomic",
        ITy::Mutex(..) => "Mutex",
        ITy::Owner(cls, _) => match cls {
            crate::syntax::RegionClass::Arena => "Arena",
            crate::syntax::RegionClass::Tracked => "Tracked",
            crate::syntax::RegionClass::Pool => "Pool",
        },
        ITy::Named(n, _, _) => n,
        _ => return None,
    })
}

/// A type or region parameter binder and the item whose scope it covers.
#[derive(Clone)]
pub struct TParamBinder {
    pub scope: Span,
    pub name: String,
    pub at: Span,
}

/// Global item tables built from the prelude and surface files.
pub struct Env {
    /// The declarations by Core W name (`Decls`).
    pub decls: decls::Decls,
    /// The module scopes, the items' visibility and Core W names, the binders (`Scope`).
    pub scope: scope::Scope,
    /// The navigation index: each identifier resolved to an item, local, field, op or type
    /// parameter (surface/nav.rs).
    pub nav: Nav,
    /// What messages name the generated locals, capabilities and items by (`Records`).
    pub records: Records,
    /// What lowering reported, and what is recorded beside an error (`Report`).
    pub report: Report,
    /// Associated rows: the traits declaring one, the items generic in them (closure rows).
    pub rows: rows::Rows,
    /// What the judged files bind and what of it the program uses (`unused::Uses`).
    pub uses: super::unused::Uses,
}

/// The braces of a pattern a message shows, `parts` the patterns of the fields `names`: those
/// that say something, then `..` for the others.
pub fn fields_shown(names: &[String], parts: &[String]) -> String {
    let mut shown: Vec<String> = (names.iter().zip(parts))
        .filter(|(_, p)| *p != "_")
        .map(|(n, p)| format!("{n}: {p}"))
        .collect();
    if shown.len() < names.len() {
        shown.push("..".to_string());
    }
    format!("{{ {} }}", shown.join(", "))
}

/// A local or call lowering generated, with the spans of the construct it stands for, so a
/// message about it names that construct (surface.md §12; `surface::generated_names`).
#[derive(Clone, Debug)]
pub enum Made {
    /// The iterator of a pull `for` loop, local `name`: its iterator expression is at `iter`, and
    /// the loop's generated `next` call at `call`.
    ForIter {
        name: String,
        iter: Span,
        call: Span,
    },
    /// A temporary `name` holding the value of the expression at `of`.
    Temp { name: String, of: Span },
    /// The continuation `name` a clause without `cont` holds: the code that performed `op`.
    Caller { name: String, op: String },
    /// The `formatted` or `formatted_then` call of the hole at `hole` of the `f"…"` literal at
    /// `literal`: the hole is argument 1 and the text after it argument 2 when `first`, else the
    /// text before it argument 1 and the hole argument 2.
    Hole {
        hole: Span,
        literal: Span,
        first: bool,
    },
    /// The view call (`int_fmt`, `float_fmt`, `padded`, `debugged`) at `call`, the hole with its
    /// format specification, whose argument 1 is the value of the hole's expression at `hole`.
    View { call: Span, hole: Span },
    /// The `return` of the `?` at `at`, in a function returning `Result`, or `Option` (`none`).
    TryExit { at: Span, none: bool },
    /// The call of the method call `x.m(…)` at `call`, a user method's (inherent, a trait's
    /// or a provided one): its argument 1 is the receiver, written before the method's name.
    Method { call: Span },
    /// The call `f(a…)` at `call` of the value at `callee`, which elaborates to the method call
    /// `f.call(a…)` (surface.md §5): its argument 1 is the callee, its others the written ones.
    Callee { call: Span, callee: Span },
    /// The `wrapping { … }` block at `block`, inside which `+`, `-` and `*` are the wrapping
    /// operators: a message about an operand there does not offer the trapping form.
    Wrapping { block: Span },
    /// The counter `name` of the lockstep `for` at `at`: the index of the round.
    Index { name: String, at: Span },
    /// The reads of a later source of a lockstep `for`.
    Lockstep(Box<crate::syntax::Lockstep>),
}

/// An effect-generic handler `handler H<E: effect>` (surface.md §3): its clause `_` is the
/// generic function `each`, and an instance `H::<X>` is a handler of `X` whose row is `caps`
/// with a capability of `X` at index `at`, named `cap`, bounded by `E`'s atom's `bound`.
#[derive(Clone, Debug)]
pub struct Template {
    /// The handler's name as declared.
    pub surface: String,
    /// `false` when the declaration breaks a restriction (reported there): its `with`s lower
    /// no further, so they report nothing more.
    pub valid: bool,
    pub each: String,
    /// The handler's row capabilities but `E`'s, as any handler's row lowers.
    pub caps: Vec<crate::syntax::CapParam>,
    pub at: usize,
    pub cap: String,
    pub bound: BoundDecl,
    pub attrs: HandlerAttrs,
}

/// One `H::<X>` the program installs: its handler `name` of effect `effect`, and a forwarding
/// handler per op of `X` (`forwards`, in op order), lowered once, at the first `with` that
/// installs it (`at`, the written `H::<X>`).
#[derive(Clone, Debug)]
pub struct Instance {
    pub name: String,
    pub template: Arc<Template>,
    pub effect: String,
    /// `X`'s name as declared: `Op::effect` of each op.
    pub effect_name: String,
    pub forwards: Vec<String>,
    pub at: Span,
}

/// An item an effect-generic handler elaborated to: the generic clause `H::_` of `template`
/// (`of` is `None`), an instance `H::<X>` (`of`: `X` and its arguments), or the forwarding
/// handler of an instance's op (`of`'s last component).
#[derive(Clone, Debug)]
pub struct GeneratedItem {
    pub core: String,
    pub template: String,
    pub of: Option<(String, Vec<Ty>, Option<String>)>,
}

impl Env {
    /// The environment with every table frozen (`layered::Layered::freeze`), and its navigation
    /// index taken out, finished (the files' texts in `sources`): std's, which lowerings over it
    /// share (`lower::StdBase`).
    pub fn freeze(self, sources: &crate::syntax::SourceMap) -> (Env, Nav) {
        let Env {
            decls,
            scope,
            mut nav,
            records,
            report,
            rows,
            uses: _,
        } = self;
        // Its own aliases' uses retargeted, as `Lowering::finish` does a program's.
        for (_, m) in scope.modules() {
            for (alias, name) in &m.item_aliases {
                let spelled = |s| sources.slice(s) == Some(alias.name.as_str());
                nav.retarget(alias.span, name.span, spelled);
            }
        }
        nav.finish();
        let env = Env {
            decls: decls.freeze(),
            scope: scope.freeze(),
            nav: Nav::default(),
            records: records.freeze(),
            report,
            rows: rows.freeze(),
            uses: Default::default(),
        };
        (env, nav)
    }

    /// A lowering's environment over this frozen one (`freeze`), its navigation index over
    /// `nav`: every table shared, what it writes its own.
    pub fn over(&self, nav: std::sync::Arc<Nav>) -> Env {
        Env {
            decls: self.decls.clone(),
            scope: self.scope.clone(),
            nav: Nav::over(nav),
            records: self.records.clone(),
            report: self.report.clone(),
            rows: self.rows.clone(),
            // A base's uses are std's, never the program's: it judges none.
            uses: Default::default(),
        }
    }
}

impl Env {
    pub fn new(prelude: &Program) -> Self {
        let mut env = Env {
            decls: decls::Decls::default(),
            scope: scope::Scope::default(),
            nav: Nav::default(),
            records: Records::default(),
            report: Report::default(),
            rows: Default::default(),
            uses: Default::default(),
        };
        for e in &prelude.effects {
            (env.decls).declare_effect(e.name.clone(), Arc::new(e.clone()));
            env.scope.add_prelude(e.name.clone());
        }
        for a in &prelude.limits {
            env.decls.declare_bound(a.name.clone(), a.clone());
            env.scope.add_prelude(a.name.clone());
        }
        for s in &prelude.structs {
            env.decls
                .declare_struct(s.name.clone(), Arc::new(s.clone()));
            env.scope.add_prelude(s.name.clone());
        }
        for e in &prelude.enums {
            for (i, v) in e.variants.iter().enumerate() {
                (env.decls).declare_variant(v.name.clone(), (e.name.clone(), i));
                env.scope.add_prelude(v.name.clone());
            }
            let names = e.variants.iter().map(|v| v.name.clone()).collect();
            env.decls.set_variant_names(e.name.clone(), names);
            let cores = e.variants.iter().map(|v| v.name.clone()).collect();
            env.decls.set_variant_cores(e.name.clone(), cores);
            env.decls.declare_enum(e.clone());
            env.scope.add_prelude(e.name.clone());
        }
        for f in &prelude.fns {
            env.decls.declare_fn(
                f.name.clone(),
                Arc::new(FnSig {
                    public: f.public,
                    name: f.name.clone(),
                    export: None,
                    tparams: f.tparams.clone(),
                    caps: f.caps.clone(),
                    params: f.params.clone(),
                    ret: f.ret.clone(),
                    ret_span: f.ret_span,
                    limit: f.limit.clone(),
                    limit_span: f.limit_span,
                    requires: f.requires.clone(),
                    ensures: f.ensures.clone(),
                    span: f.span,
                }),
            );
            env.scope.add_prelude(f.name.clone());
        }
        for x in &prelude.externs {
            env.decls
                .declare_extern(x.name.clone(), Arc::new(x.clone()));
            env.scope.add_prelude(x.name.clone());
        }
        for h in &prelude.handlers {
            let mut clause_kinds = HashMap::new();
            for c in &h.clauses {
                clause_kinds.insert(c.op.clone(), c.kind);
            }
            env.decls.declare_handler(
                h.name.clone(),
                Arc::new(HandlerSig {
                    name: h.name.clone(),
                    tparams: h.tparams.clone(),
                    caps: h.caps.clone(),
                    fields: h.fields.clone(),
                    effect: h.effect.clone(),
                    effect_args: h.effect_args.clone(),
                    attrs: h.attrs.clone(),
                    foreign: h.foreign,
                    finally_cap: h.finally_cap.clone(),
                    span: h.span,
                    clause_kinds,
                    forwarded: Forwarded::default(),
                    answer: HandlerAnswer::Open,
                }),
            );
            env.scope.add_prelude(h.name.clone());
        }
        env
    }

    /// S-Unsafe (surface.md §11): `what`, an `unsafe` form at `span`, in a module its package's
    /// manifest does not permit `unsafe` in.
    pub fn gate_unsafe(&mut self, span: Span, what: &str) {
        let denied = self
            .scope
            .module(span.file)
            .and_then(|m| m.unsafe_denied.as_ref());
        if let Some(d) = denied {
            let msg = d.message(what);
            self.err(SRule::Unsafe, span, msg);
        }
    }

    /// Whether variant `core` has a Core W name of its enum's (`E__m__0V`): its module shares its
    /// name, so messages write it `E::V`.
    pub fn variant_is_shared(&self, core: &str) -> bool {
        let Some(file) = self.scope.home_file(core) else {
            return false;
        };
        (self.decls.variant_name(core)).is_some_and(|v| self.scope.shares_variant(file, v))
    }

    /// How a message writes variant `core`: `V`, or `E::V` when its module shares the name.
    pub fn variant_shown(&self, core: &str) -> String {
        let v = self.decls.variant_name(core).unwrap_or(core);
        match (self.variant_is_shared(core), self.decls.variant(core)) {
            (true, Some((en, _))) => format!("{}::{v}", self.scope.declared_name(en)),
            _ => v.to_string(),
        }
    }

    /// Variant `v` with `parts` its fields' patterns, as a message writes it: `V(0, _)`, or by
    /// the fields that say something, `V { w: 0, .. }`.
    pub fn variant_with(&self, v: &str, parts: &[String]) -> String {
        let name = self.variant_shown(v);
        if parts.is_empty() {
            return name;
        }
        let decl = self.decls.variant(v).and_then(|(en, i)| {
            let ed = self.decls.enum_decl(en)?;
            ed.variants.get(*i)
        });
        match decl {
            Some(d) if !d.names.is_empty() => format!("{name} {}", fields_shown(&d.names, parts)),
            _ => format!("{name}({})", parts.join(", ")),
        }
    }

    /// Every surface item and inherent method by its path from the root module, with the Core W
    /// name `mangle` and `{head}__{method}` gave it (surface.md §10–§11). Variants, which have
    /// no item path, and provided methods (`Tr__m`, shown `Tr::m`) are recorded for renaming
    /// only; trait impls not at all. Takes the declarations (`Decls::finish`) and the
    /// references, handler bodies and generated capability names lowering recorded.
    pub fn names(&mut self) -> Names {
        let mut paths = ItemPaths::default();
        let mut variants = BTreeMap::new();
        let mut path_of: HashMap<&str, ItemPath> = HashMap::new();
        for (file, m) in self.scope.modules() {
            let module = if file == FileId::ENTRY {
                Vec::new()
            } else {
                m.path.clone()
            };
            for (name, e) in &m.items {
                let mut p = module.clone();
                p.push(name.clone());
                path_of.insert(&e.core_name, ItemPath(p.clone()));
                paths.insert(ItemPath(p), e.core_name.clone());
            }
            // A variant is `m::V`, a shared one `m::E::V`, as messages print it.
            for (name, cores) in &m.variants {
                for core in cores {
                    let mut p = module.clone();
                    if self.variant_is_shared(core)
                        && let Some((en, _)) = self.decls.variant(core)
                    {
                        p.push(self.scope.declared_name(en).to_string());
                    }
                    p.push(name.clone());
                    variants.insert(core.clone(), ItemPath(p));
                }
            }
        }
        let (provided, effect_defaults) =
            std::mem::take(&mut self.decls).finish(&mut paths, &path_of);
        let records =
            std::mem::take(&mut self.records).finish(&paths, provided, &self.rows, effect_defaults);
        // What each file imports, by the imported item's or module's path (decision 2500).
        let mut imports = HashMap::new();
        for (file, m) in self.scope.modules() {
            let items = (m.imported_items.iter())
                .filter_map(|(bound, e)| Some((paths.path(&e.core_name)?.to_string(), bound)));
            let modules = (m.imported_modules.iter()).filter_map(|(bound, (target, _))| {
                let path = &self.scope.module(*target)?.path;
                (*target != FileId::ENTRY && !path.is_empty()).then(|| (path.join("::"), bound))
            });
            let bound: Vec<(String, String)> = (items.chain(modules))
                .filter(|(path, bound)| path != *bound)
                .map(|(path, bound)| (path, bound.clone()))
                .collect();
            if !bound.is_empty() {
                imports.insert(file, bound);
            }
        }
        Names::new(paths, variants, imports, records, self.scope.exposure())
    }

    /// The trait `tr` names in `file`, by Core W name, recording nothing.
    pub fn peek_trait(&self, file: FileId, tr: &ast::QualName) -> Option<String> {
        self.scope
            .peek_item(file, tr)
            .filter(|core| self.decls.is_trait(core))
    }

    /// The hidden type parameters the trait bounds of `tps` (scoped over `scope`) add: one per
    /// associated type a bound leaves open, each bound to `I::X` over `scope`. Repeated calls
    /// bind nothing new.
    pub fn register_bounds(&mut self, tps: &[ast::TParam], scope: Span) -> Vec<TypeParam> {
        let mut hidden: Vec<TypeParam> = Vec::new();
        for tp in tps {
            let ast::TParamKind::Type(bounds) = &tp.kind else {
                continue;
            };
            for b in bounds {
                let ast::TBound::Trait(tr, _, fixed) = b else {
                    continue;
                };
                let Some(core) = self.peek_trait(tr.name.span.file, tr) else {
                    continue;
                };
                for x in (self.decls.trait_sig(&core).expect("declared"))
                    .assoc
                    .clone()
                {
                    let name = hidden_name(&tp.name.name, &x);
                    if fixed.iter().any(|(n, _)| n.name == x)
                        || hidden.iter().any(|h| h.name == name)
                    {
                        continue;
                    }
                    self.scope
                        .bind_assoc(scope, &tp.name.name, &x, Ty::Param(name.clone()));
                    hidden.push(TypeParam {
                        name,
                        bound: TypeBoundDecl::default(),
                        default: None,
                        span: tp.name.span,
                    });
                }
            }
        }
        hidden
    }

    /// `owner::name` as a type (`I::X`, `Self::X`): what the innermost scope covering it binds;
    /// `S-Type` when none does.
    pub fn project(&mut self, owner: &ast::Ident, name: &ast::Ident) -> Ty {
        let at = owner.span;
        if owner.name != "Self"
            && let Some(binder) = self.scope.tparam_binder(&owner.name, at)
        {
            self.nav.record_use(at, Target::TypeParam(binder));
        }
        if let Some(ty) = self.scope.assoc(&owner.name, &name.name, at) {
            return ty.clone();
        }
        let msg = match owner.name.as_str() {
            "Self" => format!(
                "`Self::{}` names no associated type: only a trait declaring `type {0};` and its impls have one",
                name.name
            ),
            o => format!(
                "`{o}::{}` names no associated type: no trait bound of `{o}` declares `type {1};`",
                name.name, name.name
            ),
        };
        self.err(SRule::Type, name.span, msg);
        Ty::Error
    }

    pub fn err(&mut self, rule: SRule, span: Span, msg: impl Into<String>) {
        self.report.err(rule, span, msg);
    }

    /// Whether `unresolved` would name a `use` for `id`: std or a loaded module declares a `pub`
    /// item of its name.
    pub fn has_import(&self, id: &ast::Ident) -> bool {
        crate::stdlib::module_of(&id.name).is_some()
            || !self.scope.importable(id.span.file, &id.name).is_empty()
    }

    /// `S-Name` for `id`, a name its use cannot resolve, with `msg` the report, once per name and
    /// file. The one rule for the `use` hint at every use, a loaded module's item before std's:
    /// it is given only when nothing of that name is in the file's scope in any namespace
    /// (`Scope::binds_name`), since a name in scope that is another kind of item (an effect
    /// `Log`, an enum `Reverse` called as its variant) is not the item the `use` would bring in,
    /// and would collide with it.
    pub fn unresolved(&mut self, id: &ast::Ident, msg: String) {
        let file = id.span.file;
        // An item the file imports only by an alias (`{Buf as B}`): its own name is unbound.
        let alias = (self.scope.module(file))
            .and_then(|m| m.item_aliases.iter().find(|(_, name)| name.name == id.name))
            .map(|(alias, _)| alias.name.clone());
        match (alias, self.scope.binds_name(file, &id.name)) {
            (Some(alias), false) => {
                let msg = format!("{msg}; this file imports it as `{alias}`: write `{alias}`");
                self.report.wrong_kind(id, msg)
            }
            (_, true) => self.report.wrong_kind(id, msg),
            (None, false) => match self.import_hint(id) {
                None => self.report.unresolved(id, msg),
                Some(hint) => self.report.wrong_kind(id, format!("{msg}{hint}")),
            },
        }
    }

    /// The `use` of a loaded module's item named `id`, as the tail of a message.
    fn import_hint(&self, id: &ast::Ident) -> Option<String> {
        let name = &id.name;
        Some(match &self.scope.importable(id.span.file, name)[..] {
            [] => return None,
            [path] => {
                let module = path.rsplit_once("::").map_or("", |(m, _)| m);
                format!("; it is `{path}`: add `use {module}::{{{name}}};`")
            }
            paths => format!("; import the one meant of `{}`", paths.join("`, `")),
        })
    }

    pub fn check_vis(&mut self, from_file: FileId, entry: &ItemEntry, name: &str, span: Span) {
        if entry.file != from_file && !entry.public {
            self.err(SRule::Name, span, format!("`{name}` is private"));
        }
    }

    pub fn check_core_vis(
        &mut self,
        from_file: FileId,
        core_name: &str,
        surface_name: &str,
        span: Span,
    ) {
        if let Some((owner, public)) = self.scope.vis(core_name)
            && owner != from_file
            && !public
        {
            self.err(SRule::Name, span, format!("`{surface_name}` is private"));
        }
    }

    /// `S-Name` at `span` when `field` of struct `strukt` is private and `span` is outside its
    /// module; the message names the field, the struct, its module and the field's accessor, a
    /// `pub` inherent method of the field's name with a receiver, when there is one. Whether it
    /// was reported.
    pub fn check_field_vis(&mut self, strukt: &str, field: &str, span: Span) -> bool {
        let Some(vis) = self.scope.hidden_fields(strukt, span.file) else {
            return false;
        };
        if !vis.private.iter().any(|f| f == field) {
            return false;
        }
        let (name, module) = (vis.name.clone(), self.scope.module_display(vis.file));
        let accessor = (self.decls.inherent_methods(strukt))
            .and_then(|ms| ms.get(field))
            .is_some_and(|m| m.public && m.recv.is_some());
        // A tuple struct's field `_0` is written `0` (`v.0`).
        let shown = crate::surface::read::parse::tuple_field_index(field).unwrap_or(field);
        let mut msg = format!("field `{shown}` of `{name}` is private to module `{module}`");
        if accessor {
            msg.push_str(&format!("; its accessor is the method `{field}()`"));
        }
        self.err(SRule::Name, span, msg);
        true
    }

    /// `S-Name` at `span` for each type argument of `targs` (one per type parameter of
    /// `tparams`) that a `reflect`-bounded parameter takes at a struct with fields private from
    /// `span`'s module: reflection reads every field (surface.md §11).
    pub fn check_reflect_vis(&mut self, tparams: &[TypeParam], targs: &[Ty], span: Span) {
        for (tp, t) in TypeParam::types(tparams).zip(targs) {
            let Ty::Named(n, ..) = t else { continue };
            if tp.bound.reflect.is_none() {
                continue;
            }
            let Some(vis) = self.scope.hidden_fields(n, span.file) else {
                continue;
            };
            let list = (vis.private.iter())
                .map(|f| format!("`{f}`"))
                .collect::<Vec<_>>()
                .join(", ");
            let msg = format!(
                "`{}: reflect` reads every field of `{}`, and {list} {} private to module `{}`; \
                 reflection over it is written in that module (`impl Tr for {} = H;`)",
                tp.name,
                vis.name,
                if vis.private.len() == 1 { "is" } else { "are" },
                self.scope.module_display(vis.file),
                vis.name,
            );
            self.err(SRule::Name, span, msg);
        }
    }

    /// The Core W name of the item `id` names in `from_file`'s module, its own or an imported
    /// one (checking visibility), when `is` holds of it; recorded as a use.
    fn module_item(
        &mut self,
        from_file: FileId,
        id: &ast::Ident,
        is: impl Fn(&Self, &str) -> bool,
    ) -> Option<String> {
        let m = self.scope.module(from_file)?;
        let entry = [m.items.get(&id.name), m.imported_items.get(&id.name)]
            .into_iter()
            .flatten()
            .find(|e| is(self, &e.core_name))?
            .clone();
        self.check_vis(from_file, &entry, &id.name, id.span);
        if let Some(i) = entry.via {
            self.uses.use_import(i);
        }
        self.nav
            .record_use(id.span, Target::Item(entry.core_name.clone()));
        Some(entry.core_name)
    }

    /// The module `segs` names from `from_file` (`Scope::module_named`), recording the use of a
    /// module's alias (`b` in `b::f` after `use std::buf as b;`) and of the import binding its
    /// name; a `use` that only loads the module is used by what the path reaches in it
    /// (`unused` reads the crossing).
    fn module_at(&mut self, from_file: FileId, segs: &[ast::Ident]) -> Option<FileId> {
        let target = self.scope.module_named(from_file, segs)?;
        let m = self.scope.module(from_file)?;
        if let [one] = segs
            && let Some(&(_, Some(i))) = m.imported_modules.get(&one.name)
        {
            self.uses.use_import(i);
        }
        if let [one] = segs
            && let Some(&(at, true)) =
                (self.scope.module(from_file)).and_then(|m| m.module_bound_at.get(&one.name))
        {
            self.nav.record_use(one.span, Target::Alias(at));
        }
        Some(target)
    }

    /// The Core W name of the item `q` names from `from_file` when `is` holds of it, checking
    /// visibility and recording a use: a bare name among the file's own and imported items, a
    /// qualified one among the items of the module its segments name.
    fn qual_item(
        &mut self,
        from_file: FileId,
        q: &ast::QualName,
        is: impl Fn(&Self, &str) -> bool,
    ) -> Option<String> {
        if q.module.is_empty() {
            return self.module_item(from_file, &q.name, is);
        }
        let target = self.module_at(from_file, &q.module)?;
        let entry = (self.scope.module(target)?.items.get(&q.name.name))
            .filter(|e| is(self, &e.core_name))?
            .clone();
        self.check_vis(from_file, &entry, &q.name.name, q.name.span);
        self.resolved(&q.name, entry.core_name).map(|id| id.name)
    }

    /// An item the surface names `q` from `from_file`, of any kind: `lookup_in_file` for a bare
    /// name.
    pub fn lookup_qual(&mut self, from_file: FileId, q: &ast::QualName) -> Option<String> {
        match q.module.is_empty() {
            true => self.lookup_in_file(from_file, &q.name),
            false => self.qual_item(from_file, q, |_, _| true),
        }
    }

    /// `S-Name` at `q`: it names no `what`.
    pub fn unknown_qual(&mut self, from_file: FileId, q: &ast::QualName, what: &str, hint: &str) {
        if self.resolve_named_row_in(from_file, q).is_some() {
            let what = crate::syntax::articled(what);
            let msg = format!(
                "`{q}` is a named row, which only a `with` row may write, and here goes {what}"
            );
            return self.err(SRule::Name, q.span(), msg);
        }
        let why = self.qual_why(from_file, q);
        self.err(
            SRule::Name,
            q.span(),
            format!("unknown {what} `{q}`{hint}{why}"),
        );
    }

    /// Why a qualified `q` names nothing of the kind wanted, as the tail of a message: its
    /// module is out of scope, lacks the item, or holds an item of another kind. For a bare
    /// name, the import of the std trait of that name, loaded or not, else empty.
    pub fn qual_why(&self, from_file: FileId, q: &ast::QualName) -> String {
        if q.module.is_empty() {
            if !self.scope.binds_name(from_file, &q.name.name)
                && let Some(hint) = self.import_hint(&q.name)
            {
                return hint;
            }
            // From all of std, not the loaded modules: rule L leaves most programs without
            // `std::debug`, `std::string` and `std::codec`.
            return match crate::stdlib::trait_module_of(&q.name.name) {
                Some(m) => format!(
                    ": `std::{m}` declares it (`use std::{m}::{{{}}};`)",
                    q.name.name
                ),
                None => String::new(),
            };
        }
        match self.scope.module_named(from_file, &q.module) {
            None => format!(": {}", self.no_module(from_file, &q.module)),
            Some(target) => match self.scope.module(target) {
                Some(tm)
                    if !tm.items.contains_key(&q.name.name)
                        && !tm.variants.contains_key(&q.name.name) =>
                {
                    format!(
                        ": module `{}` has no item `{}`",
                        tm.path.join("::"),
                        q.name.name
                    )
                }
                _ => format!(": `{q}` is another kind of item"),
            },
        }
    }

    /// The `S-Name` message for a path whose leading segments name no module in scope: the
    /// leading lowercase segments, as module paths are written.
    fn module_out_of_scope(&self, from_file: FileId, path: &[ast::Ident]) -> String {
        let n = (path.iter().take(path.len() - 1))
            .take_while(|s| !s.name.starts_with(|c: char| c.is_ascii_uppercase()))
            .count()
            .max(1);
        self.no_module(from_file, &path[..n])
    }

    /// Why module path `m`, written in `from_file`, names no module (§11 "Rooted paths"): from
    /// a root, `std` or a dependency's name, it would reach one as written, so the root has
    /// none so named; any other path names the `use` that brings it in, std's module of that
    /// name where there is one.
    fn no_module(&self, from_file: FileId, m: &[ast::Ident]) -> String {
        let path = (m.iter().map(|s| s.name.as_str())).collect::<Vec<_>>();
        let path = path.join("::");
        let first = m[0].name.as_str();
        let deps = self
            .scope
            .module(from_file)
            .map_or(&[][..], |f| &f.deps[..]);
        let root = match first {
            crate::stdlib::NAME => Some("the standard library".to_string()),
            _ if deps.iter().any(|d| d == first) => Some(format!("dependency `{first}`")),
            _ => None,
        };
        match root {
            Some(root) if m.len() == 1 => format!(
                "`{first}` names {root}, whose items are each in one of its modules (`{first}::<module>::<item>`)"
            ),
            Some(root) => format!("{root} has no module `{path}`"),
            None => {
                // A module of std a `use` would import by its own name (`use std::fs;`).
                let file = std::path::Path::new(crate::stdlib::ROOT).join(first);
                match m.len() == 1 && crate::stdlib::file(&file.with_extension("weir")).is_some() {
                    true => format!(
                        "no module `{path}` is in scope here (`use std::{path};` brings it in, or write `std::{path}::…`)"
                    ),
                    false => {
                        format!("no module `{path}` is in scope here (`use {path};` brings it in)")
                    }
                }
            }
        }
    }

    /// `id` naming an item by its Core W name outside `from_file`'s module items, checking
    /// visibility and recording a use of a user item.
    fn global_item(&mut self, from_file: FileId, id: &ast::Ident) -> String {
        self.check_core_vis(from_file, &id.name, &id.name, id.span);
        if self.scope.is_user_item(&id.name) {
            self.nav.record_use(id.span, Target::Item(id.name.clone()));
        }
        id.name.clone()
    }

    /// Whether unqualified `id` names an item in `from_file` other than a variant: a module
    /// item, one imported by name, or a prelude item. A built-in type that reserves no name
    /// (`Group`, core.md R-Held clause 11) gives way to such an item in a type position.
    pub fn names_item(&mut self, from_file: FileId, id: &ast::Ident) -> bool {
        self.module_item(from_file, id, |e, c| !e.decls.is_variant(c))
            .is_some()
            || self.scope.is_prelude(&id.name)
    }

    /// Resolves an unqualified name in `from_file`, checking visibility (surface.md §11
    /// "Variant names"): an item of its module or imported by name that is not a variant, a
    /// prelude item, else the one variant so named of steps 4, then 5. Two or more variants of one
    /// step are `S-Name` at `id` (once per use) and resolve nothing.
    pub fn lookup_in_file(&mut self, from_file: FileId, id: &ast::Ident) -> Option<String> {
        self.module_item(from_file, id, |e, c| !e.decls.is_variant(c))
            .or_else(|| (self.scope.is_prelude(&id.name)).then(|| id.name.clone()))
            .or_else(|| self.scoped_variant(from_file, id))
    }

    /// The variants an unqualified `name` may name in `file`, of the first of steps 4 and 5 that
    /// has one (surface.md §11 "Variant names"), sorted; none for a prelude item's or a built-in
    /// type's name, which steps 2–3 take.
    pub fn variant_candidates(&self, file: FileId, name: &str) -> Vec<String> {
        let Some(m) = self.scope.module(file) else {
            return Vec::new();
        };
        if self.scope.is_prelude(name) || builtin_type(name) {
            return Vec::new();
        }
        let by_name = (m.imported_items.get(name))
            .filter(|e| self.decls.is_variant(&e.core_name))
            .map(|e| &e.core_name);
        let mut found: Vec<String> = (m.variants.get(name).into_iter().flatten())
            .chain(by_name)
            .cloned()
            .collect();
        if found.is_empty() {
            found = (m.enum_variants.get(name).into_iter().flatten())
                .map(|(core, _)| core.clone())
                .collect();
        }
        found.sort();
        found.dedup();
        found
    }

    /// Steps 4–5 for `id`: its one variant, checking visibility and recording the use, or
    /// `S-Name` naming each when several are in scope.
    fn scoped_variant(&mut self, from_file: FileId, id: &ast::Ident) -> Option<String> {
        let found = self.variant_candidates(from_file, &id.name);
        match found.as_slice() {
            [] => None,
            [core] => {
                let core = core.clone();
                self.check_core_vis(from_file, &core, &id.name, id.span);
                self.use_variant_import(from_file, &id.name, &core);
                self.nav.record_use(id.span, Target::Item(core.clone()));
                Some(core)
            }
            _ => {
                let shown: Vec<String> = (found.iter())
                    .filter_map(|c| self.decls.variant(c))
                    .map(|(en, _)| self.scope.declared_name(en).to_string())
                    .collect();
                self.report.ambiguous_variant(id, &shown);
                None
            }
        }
    }

    /// Records the use of the import that brings variant `core`, named `name`, in scope in
    /// `file`: the variant's own, else its enum's.
    fn use_variant_import(&mut self, file: FileId, name: &str, core: &str) {
        let Some(m) = self.scope.module(file) else {
            return;
        };
        let by_name = (m.imported_items.get(name)).filter(|e| e.core_name == core);
        let via = match by_name {
            Some(e) => e.via,
            None => (m.enum_variants.get(name).into_iter().flatten())
                .find(|(c, _)| c == core)
                .and_then(|&(_, via)| via),
        };
        if let Some(i) = via {
            self.uses.use_import(i);
        }
    }

    /// Resolves a path `segments` in the item namespace (types, traits, handlers, functions, variants).
    /// Returns `Some(Ident { name: core_name, span })`.
    pub fn resolve_item_path(&mut self, path: &[ast::Ident]) -> Option<ast::Ident> {
        let from_file = path.first()?.span.file;
        if let [one] = path {
            if let Some(core) = self.lookup_in_file(from_file, one) {
                return Some(ast::Ident {
                    name: core,
                    span: one.span,
                });
            }
            return Some(one.clone());
        }
        let n = path.len();
        // `m::item`, `a::b::item`: an item of a module the file `use`s.
        if let Some(target) = self.module_at(from_file, &path[..n - 1]) {
            let last = &path[n - 1];
            let entry =
                (self.scope.module(target)).and_then(|tm| tm.items.get(&last.name).cloned());
            let Some(entry) = entry else {
                let tm = self.scope.module(target).expect("a loaded module");
                if tm.variants.contains_key(&last.name) {
                    let core = self.module_variant(from_file, target, last)?;
                    return Some(ast::Ident {
                        name: core,
                        span: last.span,
                    });
                }
                let module = &self
                    .scope
                    .module(target)
                    .expect("a loaded module")
                    .path
                    .join("::");
                let msg = format!("module `{module}` has no item `{}`", last.name);
                self.err(SRule::Name, last.span, msg);
                return None;
            };
            self.check_vis(from_file, &entry, &last.name, last.span);
            return self.resolved(last, entry.core_name);
        }
        // `m::E::V`, `m::T::method`: a variant or method of a module's type.
        if n >= 3
            && let Some(target) = self.module_at(from_file, &path[..n - 2])
        {
            let (ty_id, last) = (&path[n - 2], &path[n - 1]);
            let ty_entry =
                (self.scope.module(target)).and_then(|tm| tm.items.get(&ty_id.name).cloned());
            let Some(ty_entry) = ty_entry else {
                let module = &self
                    .scope
                    .module(target)
                    .expect("a loaded module")
                    .path
                    .join("::");
                let msg = format!("module `{module}` has no item `{}`", ty_id.name);
                self.err(SRule::Name, ty_id.span, msg);
                return None;
            };
            self.check_vis(from_file, &ty_entry, &ty_id.name, ty_id.span);
            self.nav
                .record_use(ty_id.span, Target::Item(ty_entry.core_name.clone()));
            let ty_core = ty_entry.core_name;
            if self.decls.is_enum(&ty_core)
                && let Some(core) = self.decls.variant_core(&ty_core, &last.name)
            {
                let core = core.to_string();
                return self.resolved(last, core);
            }
            return self.resolve_method(from_file, &ty_core, &ty_id.name, last);
        }
        let [prefix, last] = path else {
            let msg = self.module_out_of_scope(from_file, path);
            self.err(SRule::Name, path[0].span, msg);
            return None;
        };
        // Built-in conversion, enum variant `E::V` or inherent method `T::m`?
        let ty_core = if builtin_type(&prefix.name) && !self.names_item(from_file, prefix) {
            prefix.name.clone()
        } else {
            match self.lookup_in_file(from_file, prefix) {
                Some(core) if self.decls.is_struct(&core) || self.decls.is_enum(&core) => core,
                _ => {
                    let msg = match prefix.name.starts_with(|c: char| c.is_ascii_lowercase()) {
                        true => self.module_out_of_scope(from_file, path),
                        false => format!("unknown enum, type, or module `{}`", prefix.name),
                    };
                    self.unresolved(prefix, msg);
                    return None;
                }
            }
        };
        self.type_member(from_file, &ty_core, &prefix.name, last)
    }

    /// `T::x` for the type `ty_core` (a Core W name) written `ty_name`: its variant `x` when it
    /// is an enum with no inherent item `x`, else its inherent method or const; `S-Name` when
    /// it has none. `Self::x` in an `impl` of the type resolves here too.
    pub fn type_member(
        &mut self,
        from_file: FileId,
        ty_core: &str,
        ty_name: &str,
        last: &ast::Ident,
    ) -> Option<ast::Ident> {
        if self.decls.is_enum(ty_core) && !self.has_inherent(ty_core, &last.name) {
            let Some(core) = self.decls.variant_core(ty_core, &last.name) else {
                let msg = format!("enum `{ty_name}` has no variant `{}`", last.name);
                self.err(SRule::Name, last.span, msg);
                return None;
            };
            let core = core.to_string();
            return self.resolved(last, core);
        }
        self.resolve_method(from_file, ty_core, ty_name, last)
    }

    /// `E::V` for the enum `en` (a Core W name) written out, `V` a variant of it, which comes
    /// before an inherent item of its name (decision 3879): `(en, V's Core W name)`, the use
    /// recorded; else `None`, reporting nothing. `Self::V` in an `impl` of `en` resolves here.
    pub fn type_variant(&mut self, en: &str, v: &ast::Ident) -> Option<(String, String)> {
        if !self.decls.is_enum(en) {
            return None;
        }
        let core = self.decls.variant_core(en, &v.name)?.to_string();
        self.nav.record_use(v.span, Target::Item(core.clone()));
        Some((en.to_string(), core))
    }

    /// `Some(at)` renamed to `core`, recorded as a reference to it.
    fn resolved(&mut self, at: &ast::Ident, core: String) -> Option<ast::Ident> {
        self.nav.record_use(at.span, Target::Item(core.clone()));
        Some(ast::Ident {
            name: core,
            span: at.span,
        })
    }

    /// The Core W name of the `const` that `path` (`N`, `m::N`) names, checking visibility; an
    /// `S-Name` when it names none (a byte length is a literal or a `const`).
    pub fn resolve_const(&mut self, path: &[ast::Ident]) -> Option<String> {
        let last = path.last()?;
        let core = self.resolve_item_path(path)?.name;
        if self.decls.has_const(&core) {
            return Some(core);
        }
        self.err(
            SRule::Name,
            last.span,
            format!("`{}` is not a `const`", last.name),
        );
        None
    }

    /// The Core W name of the `const` an unqualified `name` would name in `file`, if any.
    pub fn const_named(&self, file: FileId, name: &str) -> Option<&str> {
        let m = self.scope.module(file)?;
        let entry = m.items.get(name).or_else(|| m.imported_items.get(name))?;
        self.decls
            .has_const(&entry.core_name)
            .then_some(entry.core_name.as_str())
    }

    /// `T::m` or `T::N` for the type `ty_name` whose method and const tables are under `head`:
    /// the inherent method or associated const, checking visibility.
    pub fn resolve_method(
        &mut self,
        from_file: FileId,
        head: &str,
        ty_name: &str,
        last: &ast::Ident,
    ) -> Option<ast::Ident> {
        let im = (self.decls.inherent_methods(head)).and_then(|ms| ms.get(&last.name));
        let ic = (self.decls.inherent_consts(head)).and_then(|cs| cs.get(&last.name));
        let (core, file, public) = match (im, ic) {
            (Some(m), _) => (m.core_fn.clone(), m.file, m.public),
            (None, Some(c)) => (c.core.clone(), c.file, c.public),
            (None, None) => {
                // A tuple struct's value is its name called, as Rust's (decision 15586).
                let fix = match (self.decls.tuple_arity(head), last.name.as_str()) {
                    (Some(n), "new") => format!(
                        ": a tuple struct is built by calling its name, `{ty_name}({})`",
                        vec!["…"; n].join(", ")
                    ),
                    _ => String::new(),
                };
                self.err(
                    SRule::Name,
                    last.span,
                    format!(
                        "type `{ty_name}` has no method or const `{}`{fix}",
                        last.name
                    ),
                );
                return None;
            }
        };
        if file != from_file && !public {
            self.err(
                SRule::Name,
                last.span,
                format!("`{}` is private", last.name),
            );
        }
        self.resolved(last, core)
    }

    /// Whether type `head` (a Core W name) has an inherent method or const `name` and no variant
    /// of it: `E::m(…)` or `E::N` on an enum then names it.
    fn has_inherent(&self, head: &str, name: &str) -> bool {
        self.decls.variant_core(head, name).is_none()
            && ((self.decls.inherent_methods(head)).is_some_and(|ms| ms.contains_key(name))
                || (self.decls.inherent_consts(head)).is_some_and(|cs| cs.contains_key(name)))
    }

    /// Resolves `V`, `E::V`, `m::V` or `m::E::V` (`m` any module path the file reaches, as
    /// `module_named` finds it) to `(enum_core_name, variant_core_name)`.
    pub fn resolve_variant_path(&mut self, path: &[ast::Ident]) -> Option<(String, String)> {
        let from_file = path.first()?.span.file;
        if let [v] = path {
            // An item that is no variant (an import, surface.md §11 step 2) takes the name.
            if let Some(core) = self.lookup_in_file(from_file, v) {
                return (self.decls.variant(&core)).map(|(en, _)| (en.clone(), core));
            }
            if self.report.ambiguous_at(v.span) {
                return None;
            }
            return (self.decls.variant(&v.name)).map(|(en, _)| (en.clone(), v.name.clone()));
        }
        let n = path.len();
        let v = &path[n - 1];
        // `m::V`: a variant of an enum of module `m`.
        if let Some(target) = self.module_at(from_file, &path[..n - 1]) {
            let core = self.module_variant(from_file, target, v)?;
            let (enum_core, _) = self.decls.variant(&core).cloned()?;
            return Some((enum_core, core));
        }
        let en = &path[n - 2];
        let en_core = match n {
            2 => {
                let core = self.lookup_in_file(from_file, en);
                let core = core.unwrap_or_else(|| en.name.clone());
                // Not an enum, or an enum's method (`T::method` in a call path; the caller
                // tries `resolve_item_path`).
                if !self.decls.is_enum(&core) || self.has_inherent(&core, &v.name) {
                    return None;
                }
                core
            }
            _ => {
                let target = self.module_at(from_file, &path[..n - 2])?;
                let entry =
                    (self.scope.module(target)).and_then(|tm| tm.items.get(&en.name).cloned())?;
                if !self.decls.is_enum(&entry.core_name) {
                    return None;
                }
                self.check_vis(from_file, &entry, &en.name, en.span);
                self.nav
                    .record_use(en.span, Target::Item(entry.core_name.clone()));
                entry.core_name
            }
        };
        let Some(core) = self.decls.variant_core(&en_core, &v.name) else {
            self.err(
                SRule::Name,
                v.span,
                format!("enum `{}` has no variant `{}`", en.name, v.name),
            );
            return None;
        };
        let core = core.to_string();
        self.nav.record_use(v.span, Target::Item(core.clone()));
        Some((en_core, core))
    }

    /// The variant `m::V` names, `target` the module `m` (from `from_file`): the one its enums
    /// declare so named, checking visibility and recording the use; `S-Name` naming each when
    /// several do; `None` when none does.
    pub fn module_variant(
        &mut self,
        from_file: FileId,
        target: FileId,
        v: &ast::Ident,
    ) -> Option<String> {
        let found = (self.scope.module(target)?.variants.get(&v.name)).cloned()?;
        if let [core] = found.as_slice() {
            self.check_core_vis(from_file, core, &v.name, v.span);
            self.nav.record_use(v.span, Target::Item(core.clone()));
            return Some(core.clone());
        }
        let module = self
            .scope
            .module(target)
            .expect("a loaded module")
            .path
            .join("::");
        let shown: Vec<String> = (found.iter())
            .filter_map(|c| self.decls.variant(c))
            .map(|(en, _)| format!("{module}::{}", self.scope.declared_name(en)))
            .collect();
        self.report.ambiguous_variant(v, &shown);
        None
    }

    /// Whether `resolve_variant_path` may resolve `path`, judged without reporting: `V` an item
    /// in scope that is a variant, `E::V` with `E` a module or an item in scope. A path of
    /// three segments counts as resolving.
    pub fn peek_variant_path(&self, path: &[ast::Ident]) -> bool {
        let Some(first) = path.first() else {
            return true;
        };
        let m = self.scope.module(first.span.file);
        let item = |name: &str| {
            (m.and_then(|m| m.items.get(name).or_else(|| m.imported_items.get(name))))
                .map_or_else(|| name.to_string(), |e| e.core_name.clone())
        };
        match path {
            [v] => {
                let entry = m.and_then(|m| {
                    m.items
                        .get(&v.name)
                        .or_else(|| m.imported_items.get(&v.name))
                });
                match entry {
                    Some(e) => self.decls.is_variant(&e.core_name),
                    None => {
                        self.decls.is_variant(&v.name)
                            || !self.variant_candidates(first.span.file, &v.name).is_empty()
                    }
                }
            }
            [en, _] => {
                self.scope
                    .module_named(first.span.file, &path[..1])
                    .is_some()
                    || self.decls.is_enum(&item(&en.name))
            }
            _ => true,
        }
    }

    /// The variant `path` writes of the enum `ty` names (through borrows): `V`, or `E::V` with
    /// `E` the enum's declared name (decision 4295). Visibility is the variant's.
    pub fn variant_of_type(
        &mut self,
        path: &[ast::Ident],
        mut ty: &ITy,
    ) -> Option<(String, String)> {
        while let ITy::Borrow(_, inner, _) = ty {
            ty = inner;
        }
        let ITy::Named(en, ..) = ty else {
            return None;
        };
        let v = match path {
            [v] => v,
            [e, v] if e.name == self.scope.declared_name(en) => v,
            _ => return None,
        };
        let core = self.decls.variant_core(en, &v.name)?.to_string();
        self.check_core_vis(v.span.file, &core, &v.name, v.span);
        if path.len() == 1 {
            self.use_variant_import(v.span.file, &v.name, &core);
        }
        self.nav.record_use(v.span, Target::Item(core.clone()));
        Some((en.clone(), core))
    }

    /// When bare `id`, a prelude item's or a built-in type's name (surface.md §11 "Variant
    /// names", step 3), stands where `ty` is expected, an enum with its own variant of that name
    /// (through borrows): the `S-Type` saying so, with the fix writing that variant qualified.
    pub fn shadowed_variant(&self, id: &ast::Ident, mut ty: &ITy) -> Option<SurfaceError> {
        let name = &id.name;
        if !self.scope.is_prelude(name) && !builtin_type(name) {
            return None;
        }
        while let ITy::Borrow(_, inner, _) = ty {
            ty = inner;
        }
        let ITy::Named(en, ..) = ty else {
            return None;
        };
        let core = self.decls.variant_core(en, name)?;
        if core == name {
            return None;
        }
        let e = self.scope.declared_name(en);
        let what = match self.decls.variant(name.as_str()) {
            Some((pe, _)) => format!("the prelude's `{pe}::{name}`"),
            None if self.scope.is_prelude(name) => format!("the prelude's `{name}`"),
            None => format!("the built-in type `{name}`"),
        };
        let msg = format!(
            "`{name}` here is {what}, but a `{e}` is expected, whose own variant `{name}` is written `{e}::{name}`"
        );
        let mut err = SurfaceError::new(SRule::Type, id.span, msg);
        let fix = EditFix::one(
            format!("write `{e}::{name}`"),
            true,
            id.span,
            format!("{e}::{name}"),
        );
        err.fix = Some(Box::new(fix));
        Some(err)
    }

    /// `S-Name` `msg` at a call of bare `id` that resolved to struct `core`, when one enum the
    /// file names has a variant of that name, which the struct hides (`Var(1)` beside `struct
    /// Var` and `enum Expr { Var(Int) }`): naming both, with the fix writing the variant
    /// qualified by the enum's name in this file (an alias, `E::Var`). `None` otherwise.
    pub fn hidden_variant(&self, id: &ast::Ident, core: &str, msg: &str) -> Option<SurfaceError> {
        let hides = match (self.decls.is_struct(core), self.decls.is_effect(core)) {
            (true, _) => "struct",
            (_, true) => "effect",
            _ => return None,
        };
        let name = &id.name;
        let file = id.span.file;
        let mut enums = (self.decls.variant_names())
            .filter(|(_, vs)| vs.contains(name))
            .filter_map(|(en, _)| self.scope.name_in(file, en));
        let e = enums.next().filter(|_| enums.next().is_none())?;
        let msg =
            format!("{msg}: {hides} `{name}` hides the variant of `{e}` written `{e}::{name}`");
        let mut err = SurfaceError::new(SRule::Name, id.span, msg);
        let title = format!("write `{e}::{name}`");
        err.fix = Some(Box::new(EditFix::one(
            title,
            false,
            id.span,
            format!("{e}::{name}"),
        )));
        Some(err)
    }

    /// For an unknown variant `V` or `E::V`: how to write it when a loaded enum `E` has a
    /// variant `V` (`; it is a variant of std::cmp::Order: write `Order::Less` with `use
    /// std::cmp::{Order};``), else nothing.
    pub fn variant_hint(&self, path: &[ast::Ident]) -> String {
        let (en_written, v) = match path {
            [v] => (None, v),
            [e, v] => (Some(e.name.as_str()), v),
            _ => return String::new(),
        };
        let file = v.span.file;
        let mut found: Vec<(String, &str)> = (self.decls.variant_names())
            .filter(|(_, names)| names.contains(&v.name))
            .map(|(en, _)| (self.scope.path_from(file, en), self.scope.declared_name(en)))
            .filter(|(_, name)| en_written.is_none_or(|w| w == *name))
            .collect();
        found.sort();
        let Some((path, name)) = found.first() else {
            return String::new();
        };
        let v = &v.name;
        match path.rsplit_once("::") {
            Some((module, _)) => format!(
                "; it is a variant of `{path}`: write `{name}::{v}` with `use {module}::{{{name}}};`"
            ),
            None => format!("; it is a variant of `{path}`: write `{name}::{v}`"),
        }
    }

    pub fn is_region_effect(effect: &str) -> bool {
        crate::syntax::RootEffect::from_name(effect).is_some_and(|r| r.serves_region())
    }

    /// Whether `name` resolves to an effect in `from_file`, as `resolve_effect_atom_in` would,
    /// without reporting visibility.
    pub fn peek_effect_in(&self, from_file: FileId, name: &str) -> bool {
        let m = self.scope.module(from_file);
        match m.and_then(|m| m.items.get(name).or_else(|| m.imported_items.get(name))) {
            Some(entry) => self.decls.is_effect(&entry.core_name),
            None => self.decls.is_effect(name),
        }
    }

    /// Resolves an effect named in a row or a bound in `from_file`, checking module imports and
    /// visibility.
    pub fn resolve_effect_atom_in(
        &mut self,
        from_file: FileId,
        q: &ast::QualName,
    ) -> Option<String> {
        if let Some(core) = self.qual_item(from_file, q, |e, c| e.decls.is_effect(c)) {
            return Some(core);
        }
        let bare = q.module.is_empty() && self.decls.is_effect(&q.name.name);
        bare.then(|| self.global_item(from_file, &q.name))
    }

    /// The Core W name of the `row` item `q` names in `from_file`, if it names one.
    pub fn resolve_named_row_in(&mut self, from_file: FileId, q: &ast::QualName) -> Option<String> {
        if !self.decls.has_named_rows() {
            return None;
        }
        self.qual_item(from_file, q, |e, c| e.decls.named_row(c).is_some())
    }

    /// The Core W name of the `bound` item `q` names in `from_file`, if it names one.
    pub fn resolve_bound_in(&mut self, from_file: FileId, q: &ast::QualName) -> Option<String> {
        if let Some(core) = self.qual_item(from_file, q, |e, c| e.decls.has_bound(c)) {
            return Some(core);
        }
        if !q.module.is_empty() || !self.decls.has_bound(&q.name.name) {
            return None;
        }
        if self.scope.is_prelude(&q.name.name) {
            return Some(q.name.name.clone());
        }
        Some(self.global_item(from_file, &q.name))
    }

    /// An atom of an extern's row or a bound's `row {…}`: an effect, or a ground atom (`diverge`,
    /// `block`, …) written bare.
    pub fn resolve_row_atom_in(&mut self, from_file: FileId, q: &ast::QualName) -> Option<String> {
        match q.name.name.as_str() {
            n if q.module.is_empty() && crate::syntax::GroundAtom::from_name(n).is_some() => {
                Some(q.name.name.clone())
            }
            _ => self.resolve_effect_atom_in(from_file, q),
        }
    }

    /// Bound expression `e` resolved over the `bound` items lowered so far; a name defined
    /// through itself stands for the unbounded bound (Core W's W-Name reports the cycle).
    pub fn resolve_bound(&self, e: &crate::syntax::BoundExpr) -> crate::bound::Bound {
        fn go(env: &Env, e: &crate::syntax::BoundExpr, seen: &[&str]) -> crate::bound::Bound {
            let named = |n: &str| {
                let item = env.decls.bound(n).filter(|_| !seen.contains(&n))?;
                Some(go(env, &item.expr, &[seen, &[n]].concat()))
            };
            crate::bound::Bound::resolve(e, named, &env.decls)
        }
        go(self, e, &[])
    }

    /// The Core W name of a value local or parameter `name`, bound in `file` where a source
    /// binds it: a built-in's or prelude function's name takes `__` (which no surface identifier
    /// contains) so the local does not shadow the calls elaboration writes, and so does a
    /// reserved region's, which no Core W value is spelled (W-Name clause 6), and the name of a
    /// root `const` or variant `file` does not see (`hidden_root_value`); a region `owner` (or a
    /// borrow of one) keeps it, as its region is named after it.
    pub fn local_name(&self, name: &str, owner: bool, file: Option<FileId>) -> String {
        let reserved = crate::syntax::Builtin::from_name(name).is_some()
            || (self.scope.is_prelude(name) && self.decls.has_fn(name))
            || [HOME, HEAP, CALLER, CT, FOREIGN_REGION].contains(&name)
            || file.is_some_and(|f| self.hidden_root_value(name, f));
        if reserved && !owner {
            format!("{name}__")
        } else {
            name.to_string()
        }
    }

    /// Whether `name` is a `const`'s or a variant's of the root module, whose items keep their
    /// names in Core W, and names no such item in `file`: a Core W value spelled like either is
    /// W-Name, and a bare use of it would read the item (W-Name clauses 4 and 6).
    fn hidden_root_value(&self, name: &str, file: FileId) -> bool {
        self.scope.root_item_unseen(file, name)
            && (self.decls.has_const(name) || self.decls.is_variant(name))
            && (self.scope.item_named(file, name)).is_none_or(|e| e.core_name != name)
    }
}

/// The Core W name of a row's capability (surface.md §3): its written name, else its effect's,
/// with `_` appended while another binder of the item has it. Built-ins are lowercase, so an effect's
/// name never shadows one.
pub fn choose_cap_name(base: &str, taken: &mut HashSet<String>) -> String {
    let mut name = base.to_string();
    while taken.contains(&name) {
        name.push('_');
    }
    taken.insert(name.clone());
    name
}

/// A struct's or enum's attributes (surface.md §3); the parser admits each at most once and one
/// destruction kind.
pub struct TypeAttrs {
    pub destr: Destr,
    pub fix: bool,
    pub affine: bool,
    pub copy: bool,
}

impl TypeAttrs {
    /// Default `destruct`; `: copy` alone is `: forget copy`.
    pub fn of(attrs: &[(ast::Attr, Span)]) -> Self {
        let has = |a: ast::Attr| attrs.iter().any(|(b, _)| *b == a);
        let copy = has(ast::Attr::Copy);
        let written = attrs.iter().find_map(|(a, _)| match a {
            ast::Attr::Forget => Some(Destr::Forget),
            ast::Attr::Destruct => Some(Destr::Destruct),
            ast::Attr::Linear => Some(Destr::Linear),
            ast::Attr::Fix | ast::Attr::Affine | ast::Attr::Copy => None,
        });
        let dflt = if copy { Destr::Forget } else { Destr::Destruct };
        TypeAttrs {
            destr: written.unwrap_or(dflt),
            fix: has(ast::Attr::Fix),
            affine: has(ast::Attr::Affine),
            copy,
        }
    }
}

/// Converts handler attributes per surface.md §3, and `for E in c`; the parser admits each
/// attribute at most once. `link` and `model` are no `HandlerAttrs` but the handler's role
/// (`handler_foreign`).
pub fn handler_attrs(
    attrs: &[(ast::HandlerAttr, Span)],
    serves: Option<&ast::Ident>,
) -> HandlerAttrs {
    let mut out = HandlerAttrs {
        region_from: serves.map(|c| c.name.clone()),
        ..HandlerAttrs::default()
    };
    for (a, _) in attrs {
        match a {
            ast::HandlerAttr::Shared => out.recv = Recv::Shared,
            ast::HandlerAttr::Strict => out.policy = Policy::Strict,
            ast::HandlerAttr::Cross => out.dispatch = Dispatch::Cross,
            ast::HandlerAttr::Fix => out.fix = true,
            ast::HandlerAttr::Destruct => out.destr = Destr::Destruct,
            ast::HandlerAttr::Link | ast::HandlerAttr::Model => {}
        }
    }
    out
}

/// The foreign role `link` or `model` among `attrs` (the parser admits at most one).
pub fn handler_foreign(attrs: &[(ast::HandlerAttr, Span)]) -> Option<Foreign> {
    attrs.iter().find_map(|(a, _)| match a {
        ast::HandlerAttr::Link => Some(Foreign::Link),
        ast::HandlerAttr::Model => Some(Foreign::Model),
        _ => None,
    })
}
