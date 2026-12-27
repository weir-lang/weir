//! What of a package runs for its depender (R-Ceiling clause 2): the items its `pub` ones let
//! code outside it run, whether or not it names them. A value that a `pub` declaration's types
//! reach runs its `drop` glue, its abort consumer, the impls at its type and the boxed closures
//! it holds; a `pub` handler runs where it is installed. Read off declarations alone, never
//! bodies.

use std::collections::{HashMap, HashSet};

use crate::check::InterfaceItem;
use crate::surface::Names;
use crate::syntax::{
    CapParam, EffectDecl, EnumDecl, ExternDecl, FnDecl, Foreign, HandlerDecl, Program, SELF_PARAM,
    Span, StructDecl, Ty, TypeParam,
};

/// The type parameter of a trait's effect that is the type implementing it, its first.
const SELF_TYPE: &str = "Self_";

/// What the clause of an effect-generic handler reaches the next handler out through.
const FORWARD: &str = "Forward__std__effect";

/// The effect-generic handler whose one clause function `f` is (surface.md §3): `H__m` of
/// `H__each__m`.
fn template(f: &str) -> Option<String> {
    let (h, rest) = f.split_once("__each")?;
    Some(format!("{h}{rest}"))
}

/// The trait effect `e` is, where an impl's row gave it one of its own, `Tr__row_…` (surface.md
/// §10).
fn trait_of(e: &str) -> &str {
    e.split_once("__row_").map_or(e, |(tr, _)| tr)
}

/// Whose a declaration is, as the reach from one package reads it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Whose {
    /// The package's, whose `pub` items start the reach.
    Own,
    /// Another's that it depends on, through any number of `dep` lines: reached where a type of it
    /// is, or an impl of it at a type no package keeps.
    Beneath,
    /// Std's, the prelude's or an unrelated package's: no code of the package's choosing.
    Other,
    /// A copy elaboration made for one use, that use's alone: `reached` finds these itself.
    Copy,
}

impl Whose {
    /// Whether the reach may enter it.
    fn entered(self) -> bool {
        matches!(self, Whose::Own | Whose::Beneath)
    }
}

/// An item that may run for a depender.
#[derive(Clone, Copy, Debug)]
pub enum Reached<'p> {
    Fn(&'p FnDecl),
    Struct(&'p StructDecl),
    Enum(&'p EnumDecl),
    Effect(&'p EffectDecl),
    Handler(&'p HandlerDecl),
    Extern(&'p ExternDecl),
}

impl<'p> Reached<'p> {
    pub fn name(self) -> &'p str {
        match self {
            Reached::Fn(f) => &f.name,
            Reached::Struct(s) => &s.name,
            Reached::Enum(e) => &e.name,
            Reached::Effect(e) => &e.name,
            Reached::Handler(h) => &h.name,
            Reached::Extern(x) => &x.name,
        }
    }

    pub fn span(self) -> Span {
        match self {
            Reached::Fn(f) => f.span,
            Reached::Struct(s) => s.span,
            Reached::Enum(e) => e.span,
            Reached::Effect(e) => e.span,
            Reached::Handler(h) => h.span,
            Reached::Extern(x) => x.span,
        }
    }

    /// The code of it that runs under a declared row, as its interface names it, with the row's
    /// capabilities: a function, a struct's drop glue, a handler, the clause of an
    /// effect-generic one, whose effect of its installer's choosing it only forwards to. A
    /// foreign effect's own handler is none, since the root installs it wherever that effect is
    /// admitted (W-Root clause 6).
    pub fn code(self) -> Option<(InterfaceItem, Vec<&'p CapParam>)> {
        let (item, caps) = match self {
            Reached::Fn(f) => (InterfaceItem::Fn(f.name.clone()), &f.caps),
            Reached::Struct(s) => {
                let d = s.drop.as_ref()?;
                (InterfaceItem::Drop(s.name.clone()), &d.caps)
            }
            Reached::Handler(h) if h.foreign.is_none() => {
                (InterfaceItem::Handler(h.name.clone()), &h.caps)
            }
            Reached::Handler(_) | Reached::Enum(_) | Reached::Effect(_) | Reached::Extern(_) => {
                return None;
            }
        };
        let each = matches!(self, Reached::Fn(f) if template(&f.name).is_some());
        let caps = caps.iter().filter(|c| !each || c.effect != FORWARD);
        Some((item, caps.collect()))
    }

    /// The types it is declared with: a signature's, a struct's fields', an enum's payloads', an
    /// effect's operations', a handler's state's.
    pub fn types(self) -> Vec<&'p Ty> {
        fn caps(cs: &[CapParam]) -> impl Iterator<Item = &Ty> {
            cs.iter().flat_map(|c| c.effect_args.iter().map(|(t, _)| t))
        }
        match self {
            Reached::Fn(f) => (f.params.iter().map(|p| &p.ty))
                .chain([&f.ret])
                .chain(caps(&f.caps))
                .collect(),
            Reached::Struct(s) => (s.fields.iter().map(|p| &p.ty))
                .chain(s.drop.iter().flat_map(|d| caps(&d.caps)))
                .collect(),
            Reached::Enum(e) => (e.variants.iter())
                .flat_map(|v| v.fields.iter().map(|(t, _)| t))
                .collect(),
            Reached::Effect(e) => (e.ops.iter())
                .flat_map(|o| o.params.iter().map(|p| &p.ty).chain([&o.ret]))
                .collect(),
            Reached::Handler(h) => (h.fields.iter().map(|p| &p.ty))
                .chain(h.effect_args.iter().map(|(t, _)| t))
                .chain(caps(&h.caps))
                .collect(),
            Reached::Extern(x) => x.params.iter().map(|p| &p.ty).chain([&x.ret]).collect(),
        }
    }

    /// The effects of the boxed closures its types name, each once: code it may have written,
    /// run with what its caller supplies at the call.
    pub fn closures(self) -> Vec<&'p str> {
        fn walk<'p>(t: &'p Ty, out: &mut Vec<&'p str>) {
            if let Ty::Dyn(_, _, _, f) = t {
                for c in &f.caps {
                    if !out.contains(&c.effect.as_str()) {
                        out.push(&c.effect);
                    }
                }
            }
            t.children().for_each(|c| walk(c, out));
        }
        let mut out = Vec::new();
        self.types().into_iter().for_each(|t| walk(t, &mut out));
        out
    }
}

struct Reach<'p, 'a> {
    whose: &'a dyn Fn(Span) -> Whose,
    fns: HashMap<&'p str, &'p FnDecl>,
    structs: HashMap<&'p str, &'p StructDecl>,
    enums: HashMap<&'p str, &'p EnumDecl>,
    effects: HashMap<&'p str, &'p EffectDecl>,
    /// The names of what is reached; a struct or enum, an effect, a function and a handler never
    /// share one (W-Name).
    met: HashSet<&'p str>,
    /// Those whose declarations are not read yet.
    left: Vec<Reached<'p>>,
}

impl<'p> Reach<'p, '_> {
    fn meet(&mut self, i: Reached<'p>) {
        if (self.whose)(i.span()).entered() && self.met.insert(i.name()) {
            self.left.push(i);
        }
    }

    fn effect(&mut self, name: &str) {
        for n in [name, trait_of(name)] {
            if let Some(&e) = self.effects.get(n) {
                self.meet(Reached::Effect(e));
            }
        }
    }

    /// Each struct and enum `t` names, and each effect of a closure's row.
    fn ty(&mut self, t: &'p Ty) {
        match t {
            Ty::Named(n, ..) => {
                if let Some(&s) = self.structs.get(&**n) {
                    self.meet(Reached::Struct(s));
                } else if let Some(&e) = self.enums.get(&**n) {
                    self.meet(Reached::Enum(e));
                }
            }
            Ty::Fn(f) | Ty::Dyn(_, _, _, f) => f.caps.iter().for_each(|c| self.effect(&c.effect)),
            _ => {}
        }
        t.children().for_each(|c| self.ty(c));
    }

    fn bounds(&mut self, tps: &'p [TypeParam]) {
        for tp in tps {
            for (e, _) in tp.bound.reflect.iter().flat_map(|r| &r.traits) {
                self.effect(e);
            }
            for c in &tp.bound.canon {
                self.effect(&c.effect);
            }
        }
    }

    /// Reads the declarations left, and those they reach.
    fn read(&mut self) {
        while let Some(i) = self.left.pop() {
            i.types().into_iter().for_each(|t| self.ty(t));
            match i {
                Reached::Fn(f) => {
                    self.bounds(&f.tparams);
                    f.caps.iter().for_each(|c| self.effect(&c.effect));
                }
                Reached::Struct(s) => {
                    self.bounds(&s.tparams);
                    // Its canonical abort consumer runs wherever an abort crosses a value of it.
                    if let Some(&f) = s.on_abort.as_deref().and_then(|n| self.fns.get(n)) {
                        self.meet(Reached::Fn(f));
                    }
                }
                Reached::Enum(e) => self.bounds(&e.tparams),
                Reached::Effect(e) => e.parents.iter().for_each(|p| self.effect(&p.name)),
                Reached::Handler(h) => {
                    self.bounds(&h.tparams);
                    self.effect(&h.effect);
                }
                Reached::Extern(_) => {}
            }
        }
    }

    /// Whether a depender may hold a value of `t`: each struct and enum it names that a package
    /// declares is reached.
    fn holds(&self, t: &Ty) -> bool {
        let own = match t {
            Ty::Named(n, ..) => {
                let at = (self.structs.get(&**n).map(|s| s.span))
                    .or_else(|| self.enums.get(&**n).map(|e| e.span));
                self.met.contains(&**n) || at.is_none_or(|at| (self.whose)(at) == Whose::Other)
            }
            _ => true,
        };
        own && t.children().all(|c| self.holds(c))
    }
}

/// The items of `prog` that the packages `whose` says are `Own` let code outside them run, in
/// the program's order: what they declare `pub` (`names`; Core W marks functions alone), what
/// its types reach, the impls at the types so reached, and of the packages beneath, the methods
/// of those. A copy made for a use (`Names::relocated`) is that use's.
pub fn reached<'p>(
    prog: &'p Program,
    names: Option<&Names>,
    whose: &dyn Fn(Span) -> Whose,
) -> Vec<Reached<'p>> {
    let shown = |n: &str| names.is_some_and(|x| x.exposure().items.contains(n));
    let whose = |s: Span| match names.is_some_and(|x| x.relocated(s.item)) {
        true => Whose::Copy,
        false => whose(s),
    };
    let own = |s: Span| whose(s) == Whose::Own;
    let mut r = Reach {
        whose: &whose,
        fns: prog.fns.iter().map(|f| (&*f.name, f)).collect(),
        structs: prog.structs.iter().map(|s| (&*s.name, s)).collect(),
        enums: prog.enums.iter().map(|e| (&*e.name, e)).collect(),
        effects: prog.effects.iter().map(|e| (&*e.name, e)).collect(),
        met: HashSet::new(),
        left: Vec::new(),
    };
    // Whether code outside the module may perform on effect `e`, or call it as a trait's.
    let seen = |r: &Reach, e: &str| {
        let e = trait_of(e);
        shown(e)
            || r.met.contains(e)
            || (r.effects.get(e)).is_none_or(|d| whose(d.span) == Whose::Other)
    };
    let implements = |r: &Reach, h: &HandlerDecl| {
        (r.effects.get(&*h.effect))
            .and_then(|e| e.tparams.first())
            .is_some_and(|tp| tp.name == SELF_TYPE)
    };
    let items = || {
        (prog.fns.iter().filter(|f| f.public).map(Reached::Fn))
            .chain(prog.structs.iter().map(Reached::Struct))
            .chain(prog.enums.iter().map(Reached::Enum))
            .chain(prog.effects.iter().map(Reached::Effect))
            .chain(prog.handlers.iter().map(Reached::Handler))
            .chain(prog.externs.iter().map(Reached::Extern))
    };
    for i in items().filter(|i| own(i.span())) {
        let public = match i {
            Reached::Fn(_) => true,
            Reached::Handler(h) => shown(&h.name) && !implements(&r, h),
            _ => shown(i.name()),
        };
        if public {
            r.meet(i);
        }
    }
    // The clause of a `pub` effect-generic handler, which has no handler until it is installed.
    for f in prog.fns.iter().filter(|f| own(f.span)) {
        if template(&f.name).is_some_and(|h| shown(&h)) {
            r.meet(Reached::Fn(f));
        }
    }
    // Each impl's trait, the types it is at, `Self` first, and its handler: a `canon` may name
    // another's, and one with a row of its own has none in the program.
    let mut impls: Vec<(&str, _, Option<&HandlerDecl>)> = (prog.handlers.iter())
        .filter(|h| implements(&r, h) && whose(h.span).entered())
        .map(|h| (&*h.effect, &h.effect_args, Some(h)))
        .chain(
            (prog.canons.iter().filter(|c| whose(c.span).entered()))
                .map(|c| (&*c.effect, &c.effect_args, None)),
        )
        .collect();
    let mut methods: Vec<&FnDecl> = (prog.fns.iter())
        .filter(|f| f.public && whose(f.span) == Whose::Beneath)
        .filter(|f| f.params.first().is_some_and(|p| p.name == SELF_PARAM))
        .collect();
    loop {
        r.read();
        impls.retain(|&(effect, args, handler)| {
            if !seen(&r, effect) || !args.first().is_none_or(|(t, _)| r.holds(t)) {
                return true;
            }
            if let Some(h) = handler {
                r.meet(Reached::Handler(h));
            }
            r.effect(effect);
            args.iter().for_each(|(t, _)| r.ty(t));
            false
        });
        methods.retain(|f| {
            let mut at = &f.params[0].ty;
            while let Ty::Borrow(_, t, _) | Ty::Boxed(_, t) = at {
                at = t;
            }
            let called = match at {
                Ty::Named(n, ..) => r.met.contains(&**n),
                // A trait's provided method.
                Ty::Param(_) => f.caps.iter().any(|c| r.met.contains(&*c.effect)),
                _ => false,
            };
            if called {
                r.meet(Reached::Fn(f));
            }
            !called
        });
        if r.left.is_empty() {
            break;
        }
    }
    // Functions first, each kind in the program's order: a consumer that is not `pub` among them.
    (prog.fns.iter().filter(|f| !f.public).map(Reached::Fn))
        .chain(items())
        .filter(|i| r.met.contains(i.name()) && whose(i.span()).entered())
        .collect()
}

/// Whether effect `e` is a foreign one, whose handler the root alone installs (W-Root clause 6).
pub fn foreign(prog: &Program, e: &str) -> bool {
    (prog.handlers.iter()).any(|h| h.effect == e && h.foreign == Some(Foreign::Link))
}
