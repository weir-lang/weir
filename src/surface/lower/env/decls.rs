//! The declarations (surface.md §3, §8, §10): every effect, trait, type, function, handler and
//! impl by Core W name, with the indices kept beside them (each op's effects, each enum's
//! variants, each method's traits). The item passes declare through `declare_*`; a body
//! declares late only what it generates (a closure literal's struct and impl, an effect-generic
//! handler's instance, a stand-in effect); everything else asks by name.

use std::collections::{BTreeMap, HashMap};
use std::sync::{Arc, OnceLock};

use super::layered::Layered;

use super::super::super::read::ast;
use super::super::super::{ItemPath, ItemPaths};
use super::super::ity::{ITy, fill_ity_defaults};
use super::super::pattern::constant::Value as Constant;
use super::{
    FnSig, HandlerSig, InherentConst, InherentMethod, ProvidedMethod, Template, TraitImplInfo,
    TraitImpls, TraitSig,
};
use crate::syntax::TpNames;
use crate::syntax::{
    AMBIENT, BoundDecl, CapParam, EffectDecl, EnumDecl, ExternDecl, HOME, Homes, LimitItem,
    Mutability, OpDecl, StructDecl, Ty, TypeParam, fill_type_defaults,
};

/// An `H::<X>` installed: its template, effect and the effect's arguments.
pub type InstanceKey = (String, String, Vec<Ty>);

/// A public inherent method with a receiver the declaration passes left out
/// (`Decls::left_out_public`): its name and how many arguments a call passes besides the
/// receiver.
#[derive(Clone, Debug)]
pub struct LeftOutMethod {
    pub name: String,
    pub args: usize,
}

/// A table by Core W name, over std's (`Layered`).
type Table<V> = Layered<String, V>;

/// A `const`'s initialiser as written, and the type whose `impl` it is in, which `Self` names.
#[derive(Debug)]
pub struct ConstInit {
    pub expr: ast::Expr,
    pub head: Option<String>,
    /// Its value as a pattern reads it, once one has (`pattern/constant.rs`).
    pub value: OnceLock<Option<Constant>>,
}

#[derive(Clone)]
pub struct Decls {
    /// Every effect and trait by Core W name; `declare_effect` adds one.
    effects: Table<Arc<EffectDecl>>,
    /// The effects of `effects` declaring each op name, with where the op first is in the
    /// effect's `EffectDecl::ops`.
    op_effects: Table<Vec<(String, usize)>>,
    /// Each user effect's `default` by Core W name: the policy attributes a bare capability atom
    /// of it takes in a function's or a callback's row (surface.md §3).
    effect_defaults: Table<BoundDecl>,
    /// Every `bound` item, by Core W name: the prelude's and those lowered so far.
    bounds: Table<LimitItem>,
    /// Every `row` item by Core W name, its atoms with those of the rows it names in place.
    named_rows: Table<Arc<[ast::RowAtom]>>,
    structs: Table<Arc<StructDecl>>,
    /// User structs' drop capability parameters (`struct_name` -> `caps`).
    drop_caps: Table<Vec<CapParam>>,
    enums: Table<Arc<EnumDecl>>,
    /// Enum core_name -> its variants' positions by core name (the first of a name): what
    /// `variant_index` reads; kept with `enums` by `declare_enum`.
    variant_ix: Table<HashMap<String, usize>>,
    /// Variant core_name -> (enum_core_name, variant_index).
    variants: Table<(String, usize)>,
    /// Enum core_name -> its variants' surface names, in declaration order.
    variant_names: Table<Vec<String>>,
    /// Variant surface name -> how many enums declare one so named.
    variant_enums: Table<u32>,
    /// Enum core_name -> its variants' Core W names, in declaration order: known from the item
    /// registration on, before `enums` is.
    variant_cores: Table<Vec<String>>,
    /// Enum core_name -> the indices of its well-formed conversion variants (`from V(X)`), which
    /// `?` wraps an `X` error by (surface.md §5).
    conversions: Table<Vec<usize>>,
    /// Struct core_name -> each defaulted field's name with its default's `const` (Core W
    /// name), in declaration order: what a literal not giving the field reads (surface.md §3).
    field_defaults: Table<Arc<[(String, String)]>>,
    fns: Table<Arc<FnSig>>,
    externs: Table<Arc<ExternDecl>>,
    /// Each `#[builtin] pub fn` by Core W name: the built-in a call resolving to it is
    /// (surface.md §3 "Built-in declarations").
    builtin_fns: Table<crate::syntax::Builtin>,
    /// Each `const` by Core W name, with its declared type (`Ty::Error` until pass 4 lowers it).
    consts: Table<Ty>,
    /// The initialiser of each `const` a pattern may name (`pattern/constant.rs`).
    const_inits: Table<Arc<ConstInit>>,
    handlers: Table<Arc<HandlerSig>>,
    /// Trait core_name -> TraitSig.
    traits: Table<Arc<TraitSig>>,
    /// Method surface name -> Vec<trait_core_name> for traits declaring that method.
    trait_methods: Table<Arc<Vec<String>>>,
    /// Method surface name -> the traits declaring it with type parameters (no op).
    trait_statics: Table<Arc<Vec<String>>>,
    /// Type head (core_name or built-in name) -> (method_surface_name -> InherentMethod).
    inherent_methods: Table<HashMap<String, InherentMethod>>,
    /// Type head -> (const surface name -> InherentConst).
    inherent_consts: Table<HashMap<String, InherentConst>>,
    /// Trait impls: trait_core_name -> its impls.
    trait_impls: Table<Arc<TraitImpls>>,
    /// Method surface name -> the provided methods of that name.
    provided: Table<Vec<ProvidedMethod>>,
    /// Named generic impls (`impl H<…> Tr for T`) by Core W name: their trait and target.
    named_impls: Table<(String, TraitImplInfo)>,
    /// Structs and enums whose fields or payloads mention `home` (transitively): none until
    /// `compute_homed` runs on the declarations.
    homed: Homes,
    /// Each effect-generic handler by Core W name (surface.md §3), what `with H::<X>` instantiates.
    templates: Table<Arc<Template>>,
    /// Each `H::<X>` the program installs: the Core W name of its generated handler.
    instance_names: Layered<InstanceKey, String>,
    /// The Core W names of the std items the declaration passes do not take (surface.md §11,
    /// `items::materialise`): a lookup that misses one is an internal error, never an unknown
    /// name.
    left_out: crate::fxhash::FxSet<String>,
    /// Per type head, the public inherent methods with a receiver left out.
    left_out_public: crate::fxhash::FxMap<String, Vec<LeftOutMethod>>,
    /// Per type head, its `pub` inherent methods taking `self` by value, in declaration
    /// order, whether the declaration passes took them or not: what R-Linear clause 3's
    /// message offers as consumers.
    consumers: Table<Vec<String>>,
}

impl Default for Decls {
    fn default() -> Self {
        Decls {
            effects: Layered::default(),
            op_effects: Layered::default(),
            effect_defaults: Layered::default(),
            bounds: Layered::default(),
            named_rows: Layered::default(),
            structs: Layered::default(),
            drop_caps: Layered::default(),
            enums: Layered::default(),
            variant_ix: Layered::default(),
            variants: Layered::default(),
            variant_names: Layered::default(),
            variant_enums: Layered::default(),
            variant_cores: Layered::default(),
            conversions: Layered::default(),
            field_defaults: Layered::default(),
            fns: Layered::default(),
            externs: Layered::default(),
            builtin_fns: Layered::default(),
            consts: Layered::default(),
            const_inits: Layered::default(),
            handlers: Layered::default(),
            traits: Layered::default(),
            trait_methods: Layered::default(),
            trait_statics: Layered::default(),
            inherent_methods: Layered::default(),
            inherent_consts: Layered::default(),
            trait_impls: Layered::default(),
            provided: Layered::default(),
            named_impls: Layered::default(),
            homed: Homes::new(std::iter::empty(), std::iter::empty(), std::iter::empty()),
            templates: Layered::default(),
            instance_names: Layered::default(),
            left_out: Default::default(),
            left_out_public: Default::default(),
            consumers: Layered::default(),
        }
    }
}

impl Decls {
    /// The declarations with every table frozen (`Layered::freeze`): what lowerings over std's
    /// share.
    pub fn freeze(self) -> Decls {
        Decls {
            effects: self.effects.freeze(),
            op_effects: self.op_effects.freeze(),
            effect_defaults: self.effect_defaults.freeze(),
            bounds: self.bounds.freeze(),
            named_rows: self.named_rows.freeze(),
            structs: self.structs.freeze(),
            drop_caps: self.drop_caps.freeze(),
            enums: self.enums.freeze(),
            variant_ix: self.variant_ix.freeze(),
            variants: self.variants.freeze(),
            variant_names: self.variant_names.freeze(),
            variant_enums: self.variant_enums.freeze(),
            variant_cores: self.variant_cores.freeze(),
            conversions: self.conversions.freeze(),
            field_defaults: self.field_defaults.freeze(),
            fns: self.fns.freeze(),
            externs: self.externs.freeze(),
            builtin_fns: self.builtin_fns.freeze(),
            consts: self.consts.freeze(),
            const_inits: self.const_inits.freeze(),
            handlers: self.handlers.freeze(),
            traits: self.traits.freeze(),
            trait_methods: self.trait_methods.freeze(),
            trait_statics: self.trait_statics.freeze(),
            inherent_methods: self.inherent_methods.freeze(),
            inherent_consts: self.inherent_consts.freeze(),
            trait_impls: self.trait_impls.freeze(),
            provided: self.provided.freeze(),
            named_impls: self.named_impls.freeze(),
            homed: self.homed,
            templates: self.templates.freeze(),
            instance_names: self.instance_names.freeze(),
            left_out: self.left_out,
            left_out_public: self.left_out_public,
            consumers: self.consumers.freeze(),
        }
    }
}

/// The builder: what the item passes declare.
impl Decls {
    /// Adds (or replaces) effect `name`, filing it under each op it declares.
    pub fn declare_effect(&mut self, name: String, decl: Arc<EffectDecl>) {
        if let Some(old) = self.effects.get(&name) {
            for o in &old.ops {
                if let Some(effects) = self.op_effects.get_mut(&o.name) {
                    effects.retain(|(n, _)| *n != name);
                }
            }
        }
        for (i, o) in decl.ops.iter().enumerate() {
            let effects = self.op_effects.or_default(o.name.clone());
            // An op named twice is filed at its first.
            if effects.last().is_none_or(|(n, _)| *n != name) {
                effects.push((name.clone(), i));
            }
        }
        self.effects.insert(name, decl);
    }

    /// Declares effect `name` without filing its ops: an effect's header while its ops are not
    /// lowered yet, or a stand-in effect, which no op names.
    pub fn declare_effect_unfiled(&mut self, name: String, decl: Arc<EffectDecl>) {
        self.effects.insert(name, decl);
    }

    pub fn set_effect_default(&mut self, effect: String, b: BoundDecl) {
        self.effect_defaults.insert(effect, b);
    }

    pub fn declare_bound(&mut self, name: String, b: LimitItem) {
        self.bounds.insert(name, b);
    }

    /// Declares bound `name` as `placeholder` unless it is declared.
    pub fn announce_bound(&mut self, name: String, placeholder: LimitItem) {
        self.bounds.or_insert(name, placeholder);
    }

    pub fn declare_named_row(&mut self, name: String, atoms: Arc<[ast::RowAtom]>) {
        self.named_rows.insert(name, atoms);
    }

    pub fn declare_struct(&mut self, name: String, decl: Arc<StructDecl>) {
        self.structs.insert(name, decl);
    }

    pub fn set_drop_caps(&mut self, strukt: String, caps: Vec<CapParam>) {
        self.drop_caps.insert(strukt, caps);
    }

    /// Declares enum `e` (`enum_decl`, `variant_index`).
    pub fn declare_enum(&mut self, e: EnumDecl) {
        let mut ix = HashMap::with_capacity(e.variants.len());
        for (i, v) in e.variants.iter().enumerate() {
            ix.entry(v.name.clone()).or_insert(i);
        }
        self.variant_ix.insert(e.name.clone(), ix);
        self.enums.insert(e.name.clone(), Arc::new(e));
    }

    /// Variant `core` is the `i`th of enum `en`.
    pub fn declare_variant(&mut self, core: String, en_i: (String, usize)) {
        self.variants.insert(core, en_i);
    }

    /// Enum `en`'s variants' surface names, in declaration order.
    pub fn set_variant_names(&mut self, en: String, names: Vec<String>) {
        for (i, n) in names.iter().enumerate() {
            if !names[..i].contains(n) {
                *self.variant_enums.or_default(n.clone()) += 1;
            }
        }
        self.variant_names.insert(en, names);
    }

    /// Records the Core W names of enum `en`'s variants, in declaration order.
    pub fn set_variant_cores(&mut self, en: String, cores: Vec<String>) {
        self.variant_cores.insert(en, cores);
    }

    pub fn set_conversions(&mut self, en: String, variants: Vec<usize>) {
        self.conversions.insert(en, variants);
    }

    pub fn set_field_defaults(&mut self, strukt: String, defaults: Vec<(String, String)>) {
        self.field_defaults.insert(strukt, defaults.into());
    }

    pub fn declare_fn(&mut self, name: String, sig: Arc<FnSig>) {
        self.fns.insert(name, sig);
    }

    pub fn declare_extern(&mut self, name: String, decl: Arc<ExternDecl>) {
        self.externs.insert(name, decl);
    }

    pub fn declare_builtin_fn(&mut self, name: String, b: crate::syntax::Builtin) {
        self.builtin_fns.insert(name, b);
    }

    pub fn declare_const(&mut self, name: String, ty: Ty) {
        self.consts.insert(name, ty);
    }

    /// Keeps `init`, the initialiser of declared `const` `name`, in an `impl` of `head`, where
    /// its type is one a pattern may compare.
    pub fn declare_const_init(&mut self, name: &str, init: &ast::Expr, head: Option<&str>) {
        let compared = |t: &Ty| {
            matches!(
                t,
                Ty::Int
                    | Ty::Fixed(_)
                    | Ty::Bool
                    | Ty::Char
                    | Ty::Str
                    | Ty::Named(..)
                    | Ty::Array(..)
            ) || t.is_byte_view(Mutability::Shared)
        };
        if self.consts.get(name).is_some_and(compared) {
            let init = ConstInit {
                expr: init.clone(),
                head: head.map(str::to_string),
                value: OnceLock::new(),
            };
            self.const_inits.insert(name.to_string(), Arc::new(init));
        }
    }

    /// The initialiser `declare_const_init` kept.
    pub fn const_init(&self, name: &str) -> Option<&Arc<ConstInit>> {
        self.const_inits.get(name)
    }

    pub fn declare_handler(&mut self, name: String, sig: Arc<HandlerSig>) {
        self.handlers.insert(name, sig);
    }

    pub fn handler_mut(&mut self, name: &str) -> Option<&mut Arc<HandlerSig>> {
        self.handlers.get_mut(name)
    }

    pub fn declare_trait(&mut self, name: String, sig: Arc<TraitSig>) {
        self.traits.insert(name, sig);
    }

    pub fn trait_mut(&mut self, name: &str) -> Option<&mut Arc<TraitSig>> {
        self.traits.get_mut(name)
    }

    /// Files trait `trait_` under method `method`.
    pub fn file_trait_method(&mut self, method: String, trait_: String) {
        Arc::make_mut(self.trait_methods.or_default(method)).push(trait_);
    }

    /// Files trait `trait_` under static method `method`.
    pub fn file_trait_static(&mut self, method: String, trait_: String) {
        Arc::make_mut(self.trait_statics.or_default(method)).push(trait_);
    }

    pub fn declare_inherent_method(&mut self, head: String, name: String, m: InherentMethod) {
        self.inherent_methods.or_default(head).insert(name, m);
    }

    /// Files inherent method `m` of type `head` as a consumer when it is `pub` and takes
    /// `self` by value; called for every method in declaration order, taken or left out.
    pub fn file_consumer(&mut self, head: &str, m: &ast::Fn, public: bool) {
        if public && m.recv.is_some_and(|r| r.kind == ast::RecvKind::Value) {
            (self.consumers.or_default(head.to_string())).push(m.name.name.clone());
        }
    }

    pub fn declare_inherent_const(&mut self, head: String, name: String, c: InherentConst) {
        self.inherent_consts.or_default(head).insert(name, c);
    }

    /// The impls of trait `trait_`, to declare one in.
    pub fn impls_mut(&mut self, trait_: String) -> &mut TraitImpls {
        Arc::make_mut(self.trait_impls.or_default(trait_))
    }

    pub fn declare_provided(&mut self, method: String, p: ProvidedMethod) {
        self.provided.or_default(method).push(p);
    }

    pub fn declare_named_impl(&mut self, name: String, trait_: String, imp: TraitImplInfo) {
        self.named_impls.insert(name, (trait_, imp));
    }

    /// Computes `homes`, then fills them in the fields and drop rows of structs `structs` and
    /// the payloads of enums `enums` (each lowered), their type parameters named by `names`.
    pub fn settle_homes<'n, N: TpNames>(
        &mut self,
        structs: impl IntoIterator<Item = &'n str>,
        enums: impl IntoIterator<Item = &'n str>,
        names: impl Fn(&[TypeParam]) -> N,
    ) {
        // As Core W's `fill_homes` computes them.
        self.homed = Homes::new(
            self.structs.values().map(|s| &**s),
            self.enums.values().map(|e| &**e),
            self.effects.values().map(|e| &**e),
        );
        for s in structs {
            let sd = Arc::make_mut(self.structs.get_mut(s).expect("lowered"));
            let tps = names(&sd.tparams);
            for f in &mut sd.fields {
                self.homed.fill(&mut f.ty, &tps, HOME);
            }
            for c in self.drop_caps.get_mut(s).into_iter().flatten() {
                for (t, _) in &mut c.effect_args {
                    self.homed.fill(t, &tps, AMBIENT);
                }
            }
        }
        for e in enums {
            let ed = Arc::make_mut(self.enums.get_mut(e).expect("lowered"));
            let tps = names(&ed.tparams);
            for (ft, _) in ed.variants.iter_mut().flat_map(|v| &mut v.fields) {
                self.homed.fill(ft, &tps, HOME);
            }
        }
    }

    pub fn declare_template(&mut self, name: String, t: Arc<Template>) {
        self.templates.insert(name, t);
    }
}

/// The late declarations: what a body declares as it is lowered.
impl Decls {
    /// Forgets the closure literals `closures` (each a struct name and its closure trait), a
    /// trial lowering's rollback: their structs and impls are undeclared, and the lowerer reuses
    /// their names.
    pub fn retract_closures(&mut self, closures: impl IntoIterator<Item = (String, String)>) {
        for (name, trait_core) in closures {
            self.structs.remove(&name);
            if let Some(impls) = self.trait_impls.get_mut(&trait_core) {
                let handler = format!("{trait_core}__{name}");
                Arc::make_mut(impls).retain(|i| i.handler_name != handler);
            }
        }
    }

    /// `H::<X>` installed as `name`.
    pub fn declare_instance_name(&mut self, key: InstanceKey, name: String) {
        self.instance_names.insert(key, name);
    }

    /// Std items the declaration passes do not take, by Core W name (`left_out`); a `const`'s
    /// placeholder that pass 1 declared goes with it.
    pub fn leave_out(&mut self, names: impl IntoIterator<Item = String>) {
        for n in names {
            self.consts.remove(&n);
            self.left_out.insert(n);
        }
    }

    /// An inherent method left out (`leave_out`), by its Core W name.
    pub fn leave_out_method(&mut self, core: String) {
        self.left_out.insert(core);
    }

    /// Inherent method `m` of type `head` left out (`leave_out_method`), `public` as its impl
    /// declares it.
    pub fn leave_out_member(&mut self, head: &str, m: &ast::Fn, public: bool) {
        let name = &m.name.name;
        self.leave_out_method(format!("{head}__{name}"));
        if public && m.recv.is_some() {
            let names = self.left_out_public.entry(head.to_string()).or_default();
            names.push(LeftOutMethod {
                name: name.clone(),
                args: m.params.len(),
            });
        }
    }

    /// The names `leave_out` was given, for `Program::unreached`.
    pub fn take_left_out(&mut self) -> crate::fxhash::FxSet<String> {
        std::mem::take(&mut self.left_out)
    }
}

/// The lookups, each the borrow the table holds.
impl Decls {
    /// `found`, the lookup of item `name`: a miss of one the declaration passes left out is an
    /// internal error, since the reach that left it out missed a name (`items::materialise`).
    #[inline]
    fn taken<T>(&self, name: &str, found: Option<T>) -> Option<T> {
        if found.is_none() && self.left_out.contains(name) {
            panic!(
                "internal error: `{name}` is needed but its declaration was not taken (std \
                 materialised on demand, surface.md §11)"
            );
        }
        found
    }

    /// The public inherent methods with a receiver of type `head` the declaration passes left
    /// out: what a diagnostic may name beside `inherent_methods`.
    pub fn left_out_public(&self, head: &str) -> &[LeftOutMethod] {
        self.left_out_public.get(head).map_or(&[], Vec::as_slice)
    }

    #[inline]
    pub fn effect(&self, name: &str) -> Option<&Arc<EffectDecl>> {
        self.taken(name, self.effects.get(name))
    }

    #[inline]
    pub fn is_effect(&self, name: &str) -> bool {
        self.taken(name, self.effects.get(name)).is_some()
    }

    pub fn effects(&self) -> impl Iterator<Item = &Arc<EffectDecl>> {
        self.effects.values()
    }

    /// The effects declaring op `op`, in no particular order.
    pub fn effects_declaring(&self, op: &str) -> impl Iterator<Item = &str> {
        (self.op_effects.get(op).into_iter().flatten()).map(|(n, _)| n.as_str())
    }

    /// The first op named `op` of effect `effect`.
    pub fn op_decl(&self, effect: &str, op: &str) -> Option<&OpDecl> {
        let effects = self.op_effects.get(op)?;
        let &(_, i) = effects.iter().find(|(n, _)| n == effect)?;
        self.effects.get(effect)?.ops.get(i)
    }

    pub fn effect_args(&self, effect: &str, mut args: Vec<Ty>) -> Vec<Ty> {
        if let Some(e) = self.effects.get(effect) {
            fill_type_defaults(&e.tparams, &mut args);
        }
        args
    }

    pub fn effect_iargs(&self, effect: &str, mut args: Vec<ITy>) -> Vec<ITy> {
        if let Some(e) = self.effects.get(effect) {
            fill_ity_defaults(&e.tparams, &mut args);
        }
        args
    }

    /// Whether a capability of `sub` provides `sup`: `sub` is `sup` or includes it through its
    /// parents, transitively (`effect Alloc : Free`, a user `effect Tasks : Clock`; design
    /// decision 52).
    pub fn includes(&self, sub: &str, sup: &str) -> bool {
        crate::bound::Effects::includes(self, sub, sup)
    }

    #[inline]
    pub fn effect_default(&self, effect: &str) -> Option<&BoundDecl> {
        self.effect_defaults.get(effect)
    }

    #[inline]
    pub fn bound(&self, name: &str) -> Option<&LimitItem> {
        self.taken(name, self.bounds.get(name))
    }

    /// The atoms `row` item `name` stands for.
    #[inline]
    pub fn named_row(&self, name: &str) -> Option<&Arc<[ast::RowAtom]>> {
        self.named_rows.get(name)
    }

    /// Whether any `row` item is declared.
    #[inline]
    pub fn has_named_rows(&self) -> bool {
        !self.named_rows.is_empty()
    }

    #[inline]
    pub fn has_bound(&self, name: &str) -> bool {
        self.taken(name, self.bounds.get(name)).is_some()
    }

    #[inline]
    pub fn struct_decl(&self, name: &str) -> Option<&Arc<StructDecl>> {
        self.taken(name, self.structs.get(name))
    }

    /// The number of fields of struct `name` when it is a tuple struct, `struct N(A, B);`: its
    /// fields are `_0` … `_{n-1}` in order, n ≥ 1, names no other source can write
    /// (`parse::tuple_field_index`).
    pub fn tuple_arity(&self, name: &str) -> Option<usize> {
        let fields = &self.struct_decl(name)?.fields;
        let positional = (fields.iter().enumerate())
            .all(|(i, f)| f.name.strip_prefix('_').is_some_and(|n| n.parse() == Ok(i)));
        (!fields.is_empty() && positional).then_some(fields.len())
    }

    #[inline]
    pub fn is_struct(&self, name: &str) -> bool {
        self.taken(name, self.structs.get(name)).is_some()
    }

    #[inline]
    pub fn drop_caps(&self, strukt: &str) -> Option<&Vec<CapParam>> {
        self.drop_caps.get(strukt)
    }

    #[inline]
    pub fn has_drop_caps(&self, strukt: &str) -> bool {
        self.drop_caps.contains_key(strukt)
    }

    #[inline]
    pub fn enum_decl(&self, name: &str) -> Option<&Arc<EnumDecl>> {
        self.taken(name, self.enums.get(name))
    }

    #[inline]
    pub fn is_enum(&self, name: &str) -> bool {
        self.taken(name, self.enums.get(name)).is_some()
    }

    /// The position in enum `en` of its first variant named `variant`.
    pub fn variant_index(&self, en: &str, variant: &str) -> Option<usize> {
        self.variant_ix.get(en)?.get(variant).copied()
    }

    /// Variant `core`'s enum and position.
    #[inline]
    pub fn variant(&self, core: &str) -> Option<&(String, usize)> {
        self.variants.get(core)
    }

    #[inline]
    pub fn is_variant(&self, core: &str) -> bool {
        self.variants.contains_key(core)
    }

    /// Enum `en`'s variants' surface names, in declaration order.
    #[inline]
    pub fn variant_names_of(&self, en: &str) -> Option<&Vec<String>> {
        self.variant_names.get(en)
    }

    /// Whether some enum declares a variant named `name`.
    pub fn names_variant(&self, name: &str) -> bool {
        self.variant_enums.get(name).is_some_and(|n| *n > 0)
    }

    /// Whether several enums declare a variant named `name`, so which one a bare `name` is may
    /// depend on the type of its position.
    pub fn several_variants(&self, name: &str) -> bool {
        self.variant_enums.get(name).is_some_and(|n| *n > 1)
    }

    /// Every enum with its variants' surface names.
    pub fn variant_names(&self) -> impl Iterator<Item = (&String, &Vec<String>)> {
        self.variant_names.iter()
    }

    /// The Core W name of variant `name` of enum `enum_core`.
    pub fn variant_core(&self, enum_core: &str, name: &str) -> Option<&str> {
        let i = (self.variant_names.get(enum_core)?.iter()).position(|v| v == name)?;
        Some(&self.variant_cores.get(enum_core)?[i])
    }

    /// How the surface writes variant `core`.
    pub fn variant_name(&self, core: &str) -> Option<&str> {
        let (en, i) = self.variants.get(core)?;
        self.variant_names.get(en)?.get(*i).map(String::as_str)
    }

    /// Struct `strukt`'s defaulted fields, each with its default's `const`.
    pub fn field_defaults(&self, strukt: &str) -> Option<Arc<[(String, String)]>> {
        self.field_defaults.get(strukt).cloned()
    }

    #[inline]
    pub fn conversions(&self, en: &str) -> Option<&Vec<usize>> {
        self.conversions.get(en)
    }

    #[inline]
    pub fn fn_sig(&self, name: &str) -> Option<&Arc<FnSig>> {
        self.taken(name, self.fns.get(name))
    }

    #[inline]
    pub fn has_fn(&self, name: &str) -> bool {
        self.taken(name, self.fns.get(name)).is_some()
    }

    /// Whether `name` is a `static`'s, which is no function.
    pub fn is_static(&self, name: &str) -> bool {
        (self.extern_decl(name)).is_some_and(|x| x.as_static().is_some())
    }

    #[inline]
    pub fn extern_decl(&self, name: &str) -> Option<&Arc<ExternDecl>> {
        self.taken(name, self.externs.get(name))
    }

    #[inline]
    pub fn has_extern(&self, name: &str) -> bool {
        self.taken(name, self.externs.get(name)).is_some()
    }

    /// The built-in `#[builtin] pub fn` `name` (a Core W name) declares.
    #[inline]
    pub fn builtin_fn(&self, name: &str) -> Option<crate::syntax::Builtin> {
        self.builtin_fns.get(name).copied()
    }

    #[inline]
    pub fn const_ty(&self, name: &str) -> Option<&Ty> {
        self.taken(name, self.consts.get(name))
    }

    #[inline]
    pub fn has_const(&self, name: &str) -> bool {
        self.taken(name, self.consts.get(name)).is_some()
    }

    #[inline]
    pub fn handler(&self, name: &str) -> Option<&Arc<HandlerSig>> {
        self.taken(name, self.handlers.get(name))
    }

    #[inline]
    pub fn has_handler(&self, name: &str) -> bool {
        self.taken(name, self.handlers.get(name)).is_some()
    }

    pub fn handlers(&self) -> impl Iterator<Item = &Arc<HandlerSig>> {
        self.handlers.values()
    }

    #[inline]
    pub fn trait_sig(&self, name: &str) -> Option<&Arc<TraitSig>> {
        self.taken(name, self.traits.get(name))
    }

    #[inline]
    pub fn is_trait(&self, name: &str) -> bool {
        self.taken(name, self.traits.get(name)).is_some()
    }

    /// The traits declaring method `method`.
    #[inline]
    pub fn traits_declaring(&self, method: &str) -> Option<&Arc<Vec<String>>> {
        self.trait_methods.get(method)
    }

    /// The traits declaring static method `method`.
    #[inline]
    pub fn traits_declaring_static(&self, method: &str) -> Option<&Arc<Vec<String>>> {
        self.trait_statics.get(method)
    }

    /// Type `head`'s inherent methods, by name.
    #[inline]
    pub fn inherent_methods(&self, head: &str) -> Option<&HashMap<String, InherentMethod>> {
        self.inherent_methods.get(head)
    }

    /// Type `head`'s declared consumers (`file_consumer`), in declaration order.
    pub fn consumers(&self, head: &str) -> &[String] {
        self.consumers.get(head).map_or(&[], Vec::as_slice)
    }

    /// Type `head`'s inherent consts, by name.
    #[inline]
    pub fn inherent_consts(&self, head: &str) -> Option<&HashMap<String, InherentConst>> {
        self.inherent_consts.get(head)
    }

    /// Every type head with its inherent consts.
    pub fn all_inherent_consts(
        &self,
    ) -> impl Iterator<Item = (&String, &HashMap<String, InherentConst>)> {
        self.inherent_consts.iter()
    }

    /// The `pub` constructors of struct `strukt`: its inherent methods without a receiver that
    /// return it, `new` first.
    pub fn constructors(&self, strukt: &str) -> Vec<String> {
        let Some(ms) = self.inherent_methods.get(strukt) else {
            return Vec::new();
        };
        let mut out: Vec<String> = (ms.iter())
            .filter(|(_, m)| m.public && m.recv.is_none())
            .filter(|(_, m)| {
                (self.fns.get(&m.core_fn))
                    .is_some_and(|f| matches!(&f.ret, Ty::Named(n, ..) if n == strukt))
            })
            .map(|(n, _)| n.clone())
            .collect();
        out.sort_by_key(|n| (n != "new", n.clone()));
        out
    }

    /// The impls of trait `trait_`.
    #[inline]
    pub fn impls_of(&self, trait_: &str) -> Option<&Arc<TraitImpls>> {
        self.trait_impls.get(trait_)
    }

    /// The provided methods named `method`.
    #[inline]
    pub fn provided(&self, method: &str) -> Option<&Vec<ProvidedMethod>> {
        self.provided.get(method)
    }

    #[inline]
    pub fn has_provided(&self, method: &str) -> bool {
        self.provided.contains_key(method)
    }

    #[inline]
    pub fn named_impl(&self, name: &str) -> Option<&(String, TraitImplInfo)> {
        self.named_impls.get(name)
    }

    /// Whether struct or enum `name`'s fields or payloads mention `home`.
    #[inline]
    pub fn is_homed(&self, name: &str) -> bool {
        self.homed.contains(name)
    }

    /// Whether struct `name` owns its home: a field holds its home's owner (R-Home clause 15).
    #[inline]
    pub fn owns_home(&self, name: &str) -> bool {
        self.homed.owned(name)
    }

    /// Fills the homes of `t` as `settle_homes` filled the declared types', its type parameters
    /// named by `tps`, a region left unwritten being `dflt`.
    #[inline]
    pub fn fill_homes(&self, t: &mut Ty, tps: &(impl TpNames + ?Sized), dflt: &str) {
        self.homed.fill(t, tps, dflt);
    }

    #[inline]
    pub fn template(&self, name: &str) -> Option<&Arc<Template>> {
        self.taken(name, self.templates.get(name))
    }

    #[inline]
    pub fn has_template(&self, name: &str) -> bool {
        self.taken(name, self.templates.get(name)).is_some()
    }

    /// What `H::<X>` was installed as, when it was.
    #[inline]
    pub fn instance(&self, key: &InstanceKey) -> Option<&str> {
        self.instance_names.get(key).map(String::as_str)
    }
}

impl Decls {
    /// Ends the declarations with what `surface::Names` keeps of them: each inherent method's
    /// and const's path, under its type's path in `path_of` (else its head), into `paths`;
    /// returns each provided method's Core W name shown `Tr::m` (`Tr` by its path), and each
    /// effect's `default`.
    pub fn finish(
        self,
        paths: &mut ItemPaths,
        path_of: &HashMap<&str, ItemPath>,
    ) -> (Vec<(String, String)>, BTreeMap<String, BoundDecl>) {
        let inherent = (self.inherent_methods.iter())
            .flat_map(|(h, ms)| ms.iter().map(move |(n, m)| (h, n, &m.core_fn)));
        let consts = (self.inherent_consts.iter())
            .flat_map(|(h, cs)| cs.iter().map(move |(n, c)| (h, n, &c.core)));
        for (head, name, core) in inherent.chain(consts) {
            let ty = (path_of.get(head.as_str()).cloned())
                .unwrap_or_else(|| ItemPath(vec![head.clone()]));
            let mut p = ty.0;
            p.push(name.clone());
            paths.insert(ItemPath(p), core.clone());
        }
        // A provided method `Tr__m` is no item of its own: messages name it `Tr::m`.
        let mut provided = Vec::new();
        for (name, ps) in self.provided.iter() {
            for p in ps {
                let tr = (path_of.get(p.trait_.as_str()))
                    .map_or_else(|| p.trait_.clone(), ItemPath::to_string);
                provided.push((p.core_fn.clone(), format!("{tr}::{name}")));
            }
        }
        let defaults = self.effect_defaults.iter();
        (
            provided,
            defaults.map(|(e, b)| (e.clone(), b.clone())).collect(),
        )
    }
}

/// The admission predicate reads the effects lowered so far (`crate::bound`).
impl crate::bound::Effects for Decls {
    fn effect(&self, name: &str) -> Option<&EffectDecl> {
        self.effects.get(name).map(|d| &**d)
    }
    fn effect_count(&self) -> usize {
        self.effects.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The late declarations: an instance's name is what was declared for it, and a static
    /// method names the traits filed under it.
    #[test]
    fn late_declarations_read_back() {
        let mut decls = Decls::default();
        let key: InstanceKey = ("H".into(), "E".into(), Vec::new());
        assert_eq!(decls.instance(&key), None);
        decls.declare_instance_name(key.clone(), "H__E".into());
        assert_eq!(decls.instance(&key), Some("H__E"));
        assert!(decls.traits_declaring_static("m").is_none());
        decls.file_trait_static("m".into(), "Tr".into());
        assert_eq!(
            **decls.traits_declaring_static("m").unwrap(),
            ["Tr".to_string()]
        );
    }

    /// A left-out std item's lookup is an internal error naming it, never a miss.
    #[test]
    fn a_left_out_item_is_loud() {
        let mut decls = Decls::default();
        decls.declare_const("N".into(), Ty::Int);
        decls.leave_out(["S".to_string(), "N".to_string()]);
        decls.leave_out_method("S__m".into());
        assert!(!decls.is_struct("T"));
        for name in ["S", "N", "S__m"] {
            let found = std::panic::catch_unwind(|| {
                (
                    decls.struct_decl(name).is_some(),
                    decls.has_const(name),
                    decls.has_fn(name),
                )
            });
            let msg = found.expect_err("a left-out lookup panics");
            let msg = msg.downcast_ref::<String>().expect("a formatted message");
            assert!(msg.contains(&format!("`{name}`")), "{msg}");
        }
        assert_eq!(decls.take_left_out().len(), 3);
    }

    /// Retracting a closure literal undeclares its own impl of its closure trait and keeps the
    /// trait's other impls.
    #[test]
    fn retracting_a_closure_keeps_its_traits_other_impls() {
        let mut decls = Decls::default();
        let info = |h: &str| TraitImplInfo {
            handler_name: h.into(),
            target_ty: Ty::Int,
            tparams: Vec::new(),
            trait_args: Vec::new(),
            span: crate::syntax::Span::default(),
            unwritten: false,
        };
        decls.impls_mut("Fn1".into()).push(info("Fn1__Clo__3_1"));
        decls.impls_mut("Fn1".into()).push(info("Fn1__Other"));
        decls.retract_closures([("Clo__3_1".to_string(), "Fn1".to_string())]);
        let left: Vec<&str> = (decls.impls_of("Fn1").unwrap().iter())
            .map(|i| i.handler_name.as_str())
            .collect();
        assert_eq!(left, ["Fn1__Other"]);
    }
}
