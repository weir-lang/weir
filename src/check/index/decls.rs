//! The program's declarations by name (`Decls`): the tables every layer of the checker looks
//! items up in, built once from the program and complete when built, below the facts the index
//! derives from them (`Index`).

use super::*;

/// A code unit the checker instantiates: memoised per capability signatures, and the nodes of
/// the divergence call graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(in crate::check) enum Unit<'p> {
    Fn(&'p str),
    Extern(&'p str),
    Handler(&'p str),
    Drop(&'p str),
    /// A `const`'s initialiser, checked under the compile-time root (R-Comptime clause 1).
    Const(&'p str),
}

/// A code unit called by name: a function, or an extern, which is a function with no type or
/// capability parameters whose body is simulated foreign code. Both have one body instance and
/// one summary, and a call of either is checked by one rule (R-Call, decision 311).
#[derive(Clone, Copy)]
pub(in crate::check) struct Callee<'p> {
    pub(in crate::check) unit: Unit<'p>,
    pub(in crate::check) name: &'p str,
    pub(in crate::check) public: bool,
    /// `main` or a `#[test]`: checked under the root's signatures (W-Root).
    pub(in crate::check) root: bool,
    pub(in crate::check) tparams: &'p [TypeParam],
    pub(in crate::check) caps: &'p [CapParam],
    pub(in crate::check) params: &'p [Param],
    pub(in crate::check) ret: &'p Ty,
    pub(in crate::check) ret_span: Span,
    /// `with B`: the function's bound as written (R-Residual); `Index::fn_bound` resolves it.
    pub(in crate::check) bound: Option<&'p BoundExpr>,
    pub(in crate::check) bound_span: Span,
    pub(in crate::check) body: &'p Block,
    pub(in crate::check) span: Span,
    /// Declared entry facts (R-EntryFact).
    pub(in crate::check) requires: &'p [Require],
    /// Declared result facts (R-EnsureFact).
    pub(in crate::check) ensures: &'p [Ensure],
    /// An extern's declaration: its ABI and row (R-NoAmbient, R-FFI-Unwind).
    pub(in crate::check) foreign: Option<&'p ExternDecl>,
    /// `unsafe fn` (R-UnsafeScope clause 12).
    pub(in crate::check) is_unsafe: bool,
}

/// What a linked extern with authority stands in for a body it has none of (W-Link clause 2):
/// its unit runs nothing Weir sees, its row being its declaration's (`check_fn_unit`).
static NO_BODY: std::sync::LazyLock<Block> = std::sync::LazyLock::new(|| Block {
    stmts: Vec::new(),
    tail: None,
    span: Span::default(),
    end: Span::default(),
    id: BlockId::default(),
});

impl<'p> Callee<'p> {
    pub(in crate::check) fn of_fn(f: &'p FnDecl) -> Self {
        Callee {
            unit: Unit::Fn(&f.name),
            name: &f.name,
            public: f.public,
            root: f.is_root(),
            tparams: &f.tparams,
            caps: &f.caps,
            params: &f.params,
            ret: &f.ret,
            ret_span: f.ret_span,
            bound: f.limit.as_ref(),
            bound_span: f.limit_span,
            body: &f.body,
            span: f.span,
            requires: &f.requires,
            ensures: &f.ensures,
            foreign: None,
            is_unsafe: f.is_unsafe,
        }
    }

    pub(super) fn of_extern(x: &'p ExternDecl) -> Self {
        Callee {
            unit: Unit::Extern(&x.name),
            name: &x.name,
            public: false,
            root: false,
            tparams: &[],
            caps: &[],
            params: &x.params,
            ret: &x.ret,
            ret_span: x.ret_span,
            bound: None,
            bound_span: x.span,
            body: x.body.as_ref().unwrap_or(&NO_BODY),
            span: x.span,
            requires: &[],
            ensures: &[],
            foreign: Some(x),
            is_unsafe: false,
        }
    }

    /// A `const`'s initialiser, as the body of a function of no parameters returning its type,
    /// whose capability parameters the compile-time root supplies.
    pub(in crate::check) fn of_const(c: &'p ConstDecl) -> Self {
        Callee {
            unit: Unit::Const(&c.name),
            name: &c.name,
            public: false,
            root: false,
            tparams: &[],
            caps: &c.caps,
            params: &[],
            ret: &c.ty,
            ret_span: c.ty_span,
            bound: None,
            bound_span: c.span,
            body: &c.body,
            span: c.span,
            requires: &[],
            ensures: &[],
            foreign: None,
            is_unsafe: false,
        }
    }
}

/// What the checker knows an effect to be beyond its declared op kinds. Prelude effects get
/// their role from `Index`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Role {
    #[default]
    Plain,
    /// Allocation in a region: its clauses may not suspend (R-AllocNoSuspend).
    Alloc,
    /// Storage reclaim in a region (R-DropRow).
    Free,
    /// Mutual-exclusion lock policy (`Lock.with_lock`; R-LockEnvelope).
    Lock,
}

impl Role {
    /// The effect name, which is also its row atom.
    pub fn effect(self) -> &'static str {
        match self {
            Role::Plain => "",
            Role::Alloc => "Alloc",
            Role::Free => "Free",
            Role::Lock => "Lock",
        }
    }
    /// An allocator role: `Alloc` or `Free`.
    pub fn allocator(self) -> bool {
        matches!(self, Role::Alloc | Role::Free)
    }
    /// It reclaims storage: `Free`, or `Alloc`, which includes it (design decision 52).
    pub fn frees(self) -> bool {
        matches!(self, Role::Alloc | Role::Free)
    }
}

/// The program and its declarations by name, with the `canon` tables: a function of the
/// program alone, complete when built (`Decls::new`), below everything derived from it
/// (`Index`). Where a name is declared twice, a lookup finds the one the table kept as it was
/// built (the first of an effect's ops and of the `canon` bounds; the last otherwise).
pub struct Decls<'p> {
    /// The program the tables are of: what back ends that run or lower it read whole.
    prog: &'p Program,
    effects: NameMap<'p, &'p EffectDecl>,
    /// Each effect's ops by (effect, op) name, the first declared of a name.
    ops: FxMap<(&'p str, &'p str), &'p OpDecl>,
    /// The (effect, op) names of the ops each effect declares itself (`EffectDecl::own_ops`).
    own_ops: FxSet<(&'p str, &'p str)>,
    structs: NameMap<'p, &'p StructDecl>,
    enums: NameMap<'p, &'p EnumDecl>,
    variants: NameMap<'p, (&'p EnumDecl, &'p VariantDecl)>,
    fns: NameMap<'p, &'p FnDecl>,
    externs: NameMap<'p, &'p ExternDecl>,
    handlers: NameMap<'p, &'p HandlerDecl>,
    /// Per closure struct (`CLOSURE_STRUCT`), the handler whose clause is its body.
    closures: NameMap<'p, &'p HandlerDecl>,
    consts: NameMap<'p, &'p ConstDecl>,
    /// Per trait effect, its `canon` declarations, shared with `ConstGraph`.
    canons: CanonTable<'p>,
    /// Per trait effect, its `canon` declarations by the head of their `Self` pattern
    /// (`Decls::canons_by_self`).
    canon_heads: NameMap<'p, CanonHeads<'p>>,
    /// Per trait effect, its bound handler (`Program::canon_bounds`).
    canon_bounds: NameMap<'p, &'p HandlerDecl>,
    /// The `canon` declarations naming each handler, in program order.
    canon_handlers: NameMap<'p, Vec<&'p CanonDecl>>,
    /// The `canon` declarations whose braces name each function (R-Override).
    overridden: NameMap<'p, Vec<&'p CanonDecl>>,
    /// Where such braces name each function to run for another.
    overriding: NameMap<'p, Vec<(&'p CanonDecl, &'p Override)>>,
    /// Roles of the declared effects that have one.
    roles: NameMap<'p, Role>,
    /// Effects whose op signatures name the ambient region `_`: their capabilities carry the
    /// region the instance fixed it to (R-Home).
    ambient_ops: NameSet<'p>,
}

/// The admission predicate reads the program's effects (`crate::bound`).
impl crate::bound::Effects for Decls<'_> {
    fn effect(&self, name: &str) -> Option<&EffectDecl> {
        self.reached(name, self.effects.get(name).copied())
    }
    fn effect_count(&self) -> usize {
        self.effects.len()
    }
    fn declares_own(&self, e: &EffectDecl, op: &str) -> bool {
        self.own_ops.contains(&(e.name.as_str(), op))
    }
}

impl<'p> Decls<'p> {
    /// The tables of `prog`.
    pub(super) fn new(prog: &'p Program) -> Self {
        let canons = canon_table(prog);
        Decls {
            prog,
            effects: prog.effects.iter().map(|e| (e.name.as_str(), e)).collect(),
            ops: {
                let mut m = FxMap::default();
                for e in &prog.effects {
                    for o in &e.ops {
                        m.entry((e.name.as_str(), o.name.as_str())).or_insert(o);
                    }
                }
                m
            },
            own_ops: (prog.effects.iter())
                .flat_map(|e| {
                    e.own_ops()
                        .iter()
                        .map(|o| (e.name.as_str(), o.name.as_str()))
                })
                .collect(),
            structs: prog.structs.iter().map(|s| (s.name.as_str(), s)).collect(),
            enums: prog.enums.iter().map(|e| (e.name.as_str(), e)).collect(),
            variants: prog
                .enums
                .iter()
                .flat_map(|e| e.variants.iter().map(move |v| (v.name.as_str(), (e, v))))
                .collect(),
            fns: prog.fns.iter().map(|f| (f.name.as_str(), f)).collect(),
            externs: prog.externs.iter().map(|x| (x.name.as_str(), x)).collect(),
            handlers: (prog.handlers.iter().chain(&prog.canon_bounds))
                .map(|h| (h.name.as_str(), h))
                .collect(),
            closures: (prog.handlers.iter())
                .filter_map(|h| match h.effect_args.first() {
                    Some((Ty::Named(n, ..), _)) if n.starts_with(CLOSURE_STRUCT) => {
                        Some((n.as_str(), h))
                    }
                    _ => None,
                })
                .collect(),
            consts: prog.consts.iter().map(|c| (c.name.as_str(), c)).collect(),
            canon_heads: canon_heads(&canons),
            canons,
            // The first of a twice-declared effect's, as a lookup by name finds.
            canon_bounds: (prog.canon_bounds.iter().rev())
                .map(|h| (h.effect.as_str(), h))
                .collect(),
            canon_handlers: (prog.canons.iter()).fold(NameMap::default(), |mut m, c| {
                m.entry(c.handler.as_str()).or_insert_with(Vec::new).push(c);
                m
            }),
            overridden: (prog.canons.iter()).fold(NameMap::default(), |mut m, c| {
                for o in &c.overrides {
                    let of = m.entry(o.provided.as_str()).or_insert_with(Vec::new);
                    of.push(c);
                }
                m
            }),
            overriding: (prog.canons.iter()).fold(NameMap::default(), |mut m, c| {
                for o in &c.overrides {
                    let by = m.entry(o.by.as_str()).or_insert_with(Vec::new);
                    by.push((c, o));
                }
                m
            }),
            roles: [Role::Alloc, Role::Free, Role::Lock]
                .into_iter()
                .filter_map(|r| {
                    let e = prog.effects.iter().find(|e| e.name == r.effect())?;
                    Some((e.name.as_str(), r))
                })
                .collect(),
            ambient_ops: (prog.effects.iter())
                .filter(|e| {
                    let mut rs = Vec::new();
                    for op in &e.ops {
                        op.params.iter().for_each(|p| p.ty.regions(&mut rs));
                        op.ret.regions(&mut rs);
                    }
                    rs.iter().any(|r| r == AMBIENT)
                })
                .map(|e| e.name.as_str())
                .collect(),
        }
    }
    /// Every struct, by name, in table order.
    pub(super) fn structs(&self) -> impl Iterator<Item = (&'p str, &'p StructDecl)> + '_ {
        self.structs.iter().map(|(&n, &s)| (n, s))
    }
    /// Every enum, by name, in table order.
    pub(super) fn enums(&self) -> impl Iterator<Item = (&'p str, &'p EnumDecl)> + '_ {
        self.enums.iter().map(|(&n, &e)| (n, e))
    }

    /// The program these are the declarations of: the tables' input, which a back end running
    /// or lowering it reads whole.
    pub fn program(&self) -> &'p Program {
        self.prog
    }
    /// The field types of struct `n`, or the payload types of enum `n`, at type arguments
    /// `args` (`Instance::field`); `None` when `n` declares neither.
    pub(crate) fn fields_at(&self, n: &str, args: &[Ty]) -> Option<Vec<Ty>> {
        fn at<'t>(tps: &[TypeParam], args: &[Ty], fs: impl Iterator<Item = &'t Ty>) -> Vec<Ty> {
            let inst = Instance::new(tps, args);
            fs.map(|t| inst.field(t).into_owned()).collect()
        }
        if let Some(s) = self.struct_decl(n) {
            return Some(at(&s.tparams, args, s.fields.iter().map(|f| &f.ty)));
        }
        let e = self.enum_decl(n)?;
        let payloads = e.variants.iter().flat_map(|v| &v.fields).map(|(t, _)| t);
        Some(at(&e.tparams, args, payloads))
    }
    /// Why all-zero bytes are no value of `t` that says "nothing yet" (W-Static clause 1);
    /// `None` where they are. `seen` holds the structs being read.
    pub(in crate::check) fn no_zeros(&self, t: &Ty, seen: &mut Vec<String>) -> Option<String> {
        match t {
            Ty::Unit | Ty::Int | Ty::Fixed(_) | Ty::Float(_) | Ty::Bool | Ty::Char => None,
            Ty::Ptr(..) => None,
            Ty::Atomic(t) | Ty::Array(_, t) => self.no_zeros(t, seen),
            Ty::Named(n, _, args) => {
                if let Some(e) = self.enum_decl(n) {
                    let first = e.variants.first()?;
                    return (!first.fields.is_empty()).then(|| {
                        format!(
                            "zeros are the first variant of an enum, for `{t}` a `{}` of zeros: declare an enum whose first variant is empty",
                            first.name
                        )
                    });
                }
                let s = self.struct_decl(n);
                if let Some(r) = s.and_then(|s| s.invariant.iter().find(|r| !r.holds_of_zeros())) {
                    let r = crate::print::require_text(r);
                    return Some(format!("zeros break the `invariant {r}` of `{t}`"));
                }
                // One holding itself by value is W-Type's.
                if seen.iter().any(|s| **s == **n) {
                    return None;
                }
                seen.push(n.to_string());
                let why = (self.fields_at(n, args)?.iter()).find_map(|f| self.no_zeros(f, seen));
                seen.pop();
                why
            }
            Ty::Error => None,
            _ => Some(format!("`{t}` has no value of zeros")),
        }
    }
    /// The `canon` declarations whose handler is `h`, in program order.
    pub(in crate::check) fn canons_naming(&self, h: &str) -> &[&'p CanonDecl] {
        self.canon_handlers.get(h).map_or(&[], Vec::as_slice)
    }
    /// Whether handler `h` is canonical (a `canon` declaration names it), so installed only by
    /// `canon` resolution (R-Canon clause 10).
    pub fn is_canonical(&self, h: &str) -> bool {
        self.canon_handlers.contains_key(h)
    }
    /// The role of effect `effect`.
    pub fn role(&self, effect: &str) -> Role {
        self.roles.get(effect).copied().unwrap_or_default()
    }
    /// Whether a capability of effect `sub` is one of effect `sup`: the same effect, or one that
    /// includes it through its parents, transitively (`effect Alloc : Free`, design decision 52).
    pub fn includes(&self, sub: &str, sup: &str) -> bool {
        crate::bound::Effects::includes(self, sub, sup)
    }
    /// Whether capabilities of effects `a` and `b` may serve the same parameter: both include
    /// some one effect (`Free`, for an `Alloc` and a `Free`).
    pub(in crate::check) fn shares_effect(&self, a: &str, b: &str) -> bool {
        effect_reaches(&self.effect_of(), self.effects.len(), a, &mut |e| {
            self.includes(b, e)
        })
    }
    /// The declaration of an effect by name, for the inclusion walks.
    fn effect_of(&self) -> impl Fn(&str) -> Option<&'p EffectDecl> + '_ {
        |n| self.effects.get(n).copied()
    }
    /// Whether a capability of `effect` carries a region: the one an `Alloc`/`Free` serves, or
    /// the one its instance fixed the `_` of its op signatures to.
    pub(crate) fn carries_region(&self, effect: &str) -> bool {
        self.role(effect).allocator() || self.ambient_ops.contains(effect)
    }
    /// The item declaring code unit `u` (a struct declares its drop glue).
    pub(in crate::check) fn unit_item(&self, u: Unit<'_>) -> Option<ItemId> {
        match u {
            Unit::Fn(n) => self.fns.get(n).map(|f| f.span.item),
            Unit::Extern(n) => self.externs.get(n).map(|x| x.span.item),
            Unit::Handler(n) => self.handlers.get(n).map(|h| h.span.item),
            Unit::Drop(n) => self.structs.get(n).map(|s| s.span.item),
            Unit::Const(n) => self.consts.get(n).map(|c| c.span.item),
        }
    }
    /// Whether function `f` has no body to check: a header's (surface.md §11), declared by its
    /// committed entry with no body loaded, or one a rejected surface program's elaboration left
    /// absent (`Absent::fns`).
    pub(in crate::check) fn opaque(&self, f: &str) -> bool {
        self.prog.absent.fns.contains(f) || self.prog.interfaces.bodiless(f)
    }
    /// `found`, the lookup of item `n`; one of an item elaboration left out as unreached is an
    /// internal error (`Unreached::assert_reached`), never an unknown name.
    fn reached<T>(&self, n: &str, found: Option<T>) -> Option<T> {
        if found.is_none() {
            self.prog.unreached.assert_reached(n);
        }
        found
    }
    /// The `const` named `n`.
    pub(in crate::check) fn const_decl(&self, n: &str) -> Option<&'p ConstDecl> {
        self.reached(n, self.consts.get(n).copied())
    }
    /// Whether the program declares a `bound` named `n`, resolved or not (one defined
    /// through itself is declared and never resolved).
    pub(in crate::check) fn declares_bound(&self, n: &str) -> bool {
        self.prog.limits.iter().any(|d| d.name == n)
    }
    /// Every struct name, then every enum name no struct also takes: the order
    /// `fields_at` resolves a name by.
    pub(in crate::check) fn type_names(&self) -> impl Iterator<Item = &'p str> + '_ {
        let structs = self.structs.keys().copied();
        structs.chain(
            self.enums
                .keys()
                .copied()
                .filter(|n| !self.structs.contains_key(n)),
        )
    }
    /// The functions a call of function `f` may run instead of its body (R-Override).
    pub(in crate::check) fn overrides_of(&self, f: &str) -> impl Iterator<Item = &'p str> {
        (self.overridden.get(f).into_iter().flatten())
            .flat_map(|c| &c.overrides)
            .filter(move |o| o.provided == f)
            .map(|o| o.by.as_str())
    }
    /// Where function `g` runs for another (R-Override).
    pub(in crate::check) fn runs_for(&self, g: &str) -> &[(&'p CanonDecl, &'p Override)] {
        self.overriding.get(g).map_or(&[], Vec::as_slice)
    }
    /// A declaration whose braces name function `f`, if any does (R-Override).
    pub(in crate::check) fn overriding(&self, f: &str) -> Option<&'p CanonDecl> {
        self.overridden.get(f)?.first().copied()
    }
    /// The `canon` declarations of trait effect `effect`.
    pub(in crate::check) fn canons_of(&self, effect: &str) -> &[&'p CanonDecl] {
        (self.reached(effect, self.canons.get(effect))).map_or(&[], Vec::as_slice)
    }
    /// Each trait effect's `canon` declarations.
    pub(in crate::check) fn canon_lists(&self) -> impl Iterator<Item = &[&'p CanonDecl]> {
        self.canons.values().map(Vec::as_slice)
    }
    /// The canon table, for `ConstGraph::sharing`.
    pub(in crate::check) fn canon_table(&self) -> CanonTable<'p> {
        self.canons.clone()
    }
    /// The code units to check, kind by kind (functions, externs, handlers, drop glue,
    /// consts), each kind in table order: every function with a body but `main` and the
    /// tests unless in `roots`, every extern, handler and const, and each struct's glue.
    pub(in crate::check) fn units(&self, roots: &BTreeSet<&str>) -> [Vec<(Span, Unit<'p>)>; 5] {
        let fns = (self.fns.values().copied())
            .filter(|f| roots.contains(f.name.as_str()) || (f.name != "main" && !f.test))
            .filter(|f| !self.opaque(&f.name));
        let glue = (self.structs.values().copied()).filter(|s| s.drop.is_some());
        [
            fns.map(|f| (f.span, Unit::Fn(&f.name))).collect(),
            (self.externs.values())
                .map(|x| (x.span, Unit::Extern(&x.name)))
                .collect(),
            (self.handlers.values())
                .map(|h| (h.span, Unit::Handler(&h.name)))
                .collect(),
            glue.map(|s| (s.span, Unit::Drop(&s.name))).collect(),
            (self.consts.values())
                .map(|c| (c.span, Unit::Const(&c.name)))
                .collect(),
        ]
    }
    /// The drop glue unit of struct `n`, a name `glue_of` gives.
    pub(in crate::check) fn drop_unit(&self, n: &str) -> Unit<'p> {
        let (k, _) = self.structs.get_key_value(n).expect("a declared struct");
        Unit::Drop(k)
    }
    pub fn op(&self, effect: &str, op: &str) -> Option<&'p OpDecl> {
        self.reached(effect, self.ops.get(&(effect, op)).copied())
    }
    pub fn effect_decl(&self, n: &str) -> Option<&'p EffectDecl> {
        self.reached(n, self.effects.get(n).copied())
    }
    pub fn struct_decl(&self, n: &str) -> Option<&'p StructDecl> {
        self.reached(n, self.structs.get(n).copied())
    }
    pub fn enum_decl(&self, n: &str) -> Option<&'p EnumDecl> {
        self.reached(n, self.enums.get(n).copied())
    }
    pub fn variant(&self, n: &str) -> Option<(&'p EnumDecl, &'p VariantDecl)> {
        self.reached(n, self.variants.get(n).copied())
    }
    pub fn fn_decl(&self, n: &str) -> Option<&'p FnDecl> {
        self.reached(n, self.fns.get(n).copied())
    }
    pub fn extern_decl(&self, n: &str) -> Option<&'p ExternDecl> {
        self.reached(n, self.externs.get(n).copied())
    }
    /// The function or extern named `n`.
    pub(in crate::check) fn callee(&self, n: &str) -> Option<Callee<'p>> {
        (self.fn_decl(n).map(Callee::of_fn)).or_else(|| self.extern_decl(n).map(Callee::of_extern))
    }
    pub fn handler(&self, n: &str) -> Option<&'p HandlerDecl> {
        self.reached(n, self.handlers.get(n).copied())
    }
    /// The handler whose clause is the body of closure struct `n`.
    pub fn closure_handler(&self, n: &str) -> Option<&'p HandlerDecl> {
        self.handler(&self.closures.get(n)?.name)
    }
    /// Effect `effect`'s `link` or `model` handler (W-Root clause 7), the first declared by
    /// source position, never by item order: a second one is the one W-Root blames.
    pub fn foreign_handler(&self, effect: &str, role: Foreign) -> Option<&'p HandlerDecl> {
        (self.prog.handlers.iter())
            .filter(|h| h.effect == effect && h.foreign == Some(role))
            .min_by_key(|h| h.span)
    }
    /// The `canon` declarations of `effect` whose `Self` pattern may match `this`, in program
    /// order: those of `this`'s name if it is a named type, and those of no named head.
    pub(super) fn canons_by_self(
        &self,
        effect: &str,
        this: &Ty,
    ) -> impl Iterator<Item = &'p CanonDecl> {
        let all = self.canons_of(effect);
        let heads = self.canon_heads.get(effect);
        let named = match (heads, this) {
            (Some(h), Ty::Named(n, ..)) => h.named.get(n.as_str()).map_or(&[][..], Vec::as_slice),
            _ => &[],
        };
        let other = heads.map_or(&[][..], |h| h.other.as_slice());
        merged(named, other).map(move |i| all[i])
    }

    /// Whether `effect` is a trait effect: one a `canon` declaration, or a `canon` or `reflect`
    /// bound, names, or one with an op declaring a `row` (it has a trait bound,
    /// `Program::canon_bounds`).
    pub fn is_trait_effect(&self, effect: &str) -> bool {
        self.canon_bounds.contains_key(effect)
    }

    /// Trait effect `effect`'s bound handler (`Program::canon_bounds`), if it is one.
    pub(in crate::check) fn canon_bound(&self, effect: &str) -> Option<&'p HandlerDecl> {
        self.canon_bounds.get(effect).copied()
    }
    /// Whether `name` is a trait bound's handler (`syntax::derive_canon_bounds`).
    pub(in crate::check) fn is_canon_bound(&self, name: &str) -> bool {
        (self.handler(name))
            .is_some_and(|h| self.canon_bound(&h.effect).is_some_and(|b| b.name == name))
    }
}

/// Per trait effect, its `canon` declarations in program order (`Decls::canons_of`).
pub(in crate::check) type CanonTable<'p> = std::sync::Arc<NameMap<'p, Vec<&'p CanonDecl>>>;

pub(in crate::check) fn canon_table(prog: &Program) -> CanonTable<'_> {
    let mut t: NameMap<Vec<&CanonDecl>> = NameMap::default();
    for c in &prog.canons {
        t.entry(c.effect.as_str()).or_default().push(c);
    }
    std::sync::Arc::new(t)
}

/// One trait's `canon` declarations by the head of their `Self` pattern, as positions in its
/// `Decls::canons_of` list: a named type's under its name, the others' (a type parameter, a
/// built-in type) in `other`. A named head matches only a type of that name.
#[derive(Default)]
struct CanonHeads<'p> {
    named: NameMap<'p, Vec<usize>>,
    other: Vec<usize>,
}

/// The named head of `c`'s `Self` pattern, if it has one.
pub(in crate::check) fn self_head(c: &CanonDecl) -> Option<&str> {
    match c.effect_args.first() {
        Some((Ty::Named(n, ..), _)) => Some(n),
        _ => None,
    }
}

fn canon_heads<'p>(t: &NameMap<'p, Vec<&'p CanonDecl>>) -> NameMap<'p, CanonHeads<'p>> {
    let heads = |list: &[&'p CanonDecl]| {
        let mut h = CanonHeads::default();
        for (i, &c) in list.iter().enumerate() {
            match self_head(c) {
                Some(n) => h.named.entry(n).or_default().push(i),
                None => h.other.push(i),
            }
        }
        h
    };
    t.iter().map(|(&e, list)| (e, heads(list))).collect()
}

/// The ascending union of two ascending lists of positions.
pub(in crate::check) fn merged<'a>(
    a: &'a [usize],
    b: &'a [usize],
) -> impl Iterator<Item = usize> + 'a {
    let (mut a, mut b) = (a.iter().copied().peekable(), b.iter().copied().peekable());
    std::iter::from_fn(move || match (a.peek(), b.peek()) {
        (Some(x), Some(y)) if x < y => a.next(),
        (Some(_), None) => a.next(),
        _ => b.next(),
    })
}
