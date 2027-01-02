//! What of a package runs for its depender (R-Ceiling clause 2): the items its `pub` ones let
//! code outside it run, whether or not it names them. A value a depender may hold runs its `drop`
//! glue, its abort consumer, the impls at its type and the boxed closures in it, and one it only
//! destroys, as a private field's, its glue; a `pub` handler runs where it is installed. Read off
//! declarations and what interfaces state of them, never bodies.

use std::collections::HashMap;

use crate::check::{InterfaceItem, fixed_answer};
use crate::surface::{Names, TraitMethod};
use crate::syntax::{
    CanonBound, CanonDecl, CapParam, ConstDecl, DropDecl, EffectDecl, EffectParent, EnumDecl,
    ExternDecl, FnDecl, Foreign, HandlerDecl, ItemRef, LimitItem, OpDecl, Param, Program,
    ReflectBound, SELF_PARAM, Span, StructDecl, Ty, TypeBoundDecl, TypeParam, VariantDecl,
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

/// What a depender may do with a value of a type, from least to most.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Mark {
    /// End it: its glue runs, and what its fields own ends with it.
    Destroyed,
    /// Hold it: name it, be handed it or call through a bound at it, so its methods and impls run
    /// too, and the closures in it.
    Held,
}

/// One thing a declaration states that a depender may come to by it.
enum Says<'a> {
    Ty(&'a Ty, Mark),
    Effect(&'a str),
    /// The canonical abort consumer of a struct, which runs wherever an abort crosses a value.
    Consumer(&'a str),
}

/// Tells `to` all that the declaration `i`, met by `mark`, states; `hidden` are the fields of it
/// that its module keeps to itself. Each declaration is taken apart whole, so a new kind of item
/// or a new part of one does not compile until it says what it leads to.
fn says<'a>(i: ItemRef<'a>, mark: Mark, hidden: &[String], to: &mut dyn FnMut(Says<'a>)) {
    use Mark::Held;
    match i {
        ItemRef::Effect(EffectDecl {
            name: _,
            parents,
            ops,
            span: _,
            tparams,
        }) => {
            for EffectParent {
                name,
                span: _,
                ops: _,
            } in parents
            {
                to(Says::Effect(name));
            }
            for OpDecl {
                kind: _,
                name: _,
                params,
                ret,
                ret_span: _,
                row,
                terminates: _,
                ensures: _,
                span: _,
            } in ops
            {
                say_params(params, to);
                to(Says::Ty(ret, Held));
                for (e, _) in row.iter().flatten() {
                    to(Says::Effect(e));
                }
            }
            say_tparams(tparams, to);
        }
        // It bounds code, and names no more than that code may do.
        ItemRef::Limit(LimitItem {
            name: _,
            expr: _,
            span: _,
        }) => {}
        ItemRef::Struct(StructDecl {
            exported: _,
            name: _,
            shown: _,
            destr: _,
            fix: _,
            affine: _,
            copy: _,
            align: _,
            unsafe_portable: _,
            invariant: _,
            fields,
            on_abort,
            drop,
            span: _,
            tparams,
        }) => {
            for f in fields {
                let own = if hidden.contains(&f.name) {
                    Mark::Destroyed
                } else {
                    mark
                };
                to(Says::Ty(&f.ty, own));
            }
            if let Some(DropDecl { caps, body: _ }) = drop {
                say_caps(caps, to);
            }
            if let Some(f) = on_abort {
                to(Says::Consumer(f));
            }
            if mark == Held {
                say_tparams(tparams, to);
            }
        }
        ItemRef::Enum(EnumDecl {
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
        }) => {
            for VariantDecl {
                name: _,
                shown: _,
                fields,
                names: _,
                span: _,
            } in variants
            {
                for (t, _) in fields {
                    to(Says::Ty(t, mark));
                }
            }
            if mark == Held {
                say_tparams(tparams, to);
            }
        }
        ItemRef::Fn(FnDecl {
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
            limit: _,
            limit_span: _,
            requires: _,
            ensures: _,
            body: _,
            span: _,
            tparams,
        }) => {
            say_caps(caps, to);
            say_params(params, to);
            to(Says::Ty(ret, Held));
            say_tparams(tparams, to);
        }
        // Its row names atoms, which `extern_row` reads.
        ItemRef::Extern(ExternDecl {
            abi: _,
            name: _,
            params,
            ret,
            ret_span: _,
            row: _,
            link: _,
            body: _,
            span: _,
        }) => {
            say_params(params, to);
            to(Says::Ty(ret, Held));
        }
        // Its clauses' signatures are its effect's; its answer is no part of it, and its committed
        // entry states it.
        ItemRef::Handler(HandlerDecl {
            name: _,
            effect,
            caps,
            fields,
            attrs: _,
            foreign: _,
            clauses: _,
            finally: _,
            finally_cap: _,
            span: _,
            open: _,
            tparams,
            effect_args,
        }) => {
            to(Says::Effect(effect));
            say_types(effect_args, to);
            say_caps(caps, to);
            say_params(fields, to);
            say_tparams(tparams, to);
        }
        // Its initialiser ran before the program, under no capability of a depender's.
        ItemRef::Const(ConstDecl {
            public: _,
            name: _,
            ty,
            ty_span: _,
            caps: _,
            body: _,
            span: _,
            eval: _,
        }) => to(Says::Ty(ty, Held)),
        // Its handler is one of the impls, where it is a package's.
        ItemRef::Canon(CanonDecl {
            tparams,
            effect,
            effect_span: _,
            effect_args,
            handler: _,
            handler_span: _,
            targs,
            // Held to the interface of what it runs for (R-Override).
            overrides: _,
            span: _,
        }) => {
            to(Says::Effect(effect));
            say_types(effect_args, to);
            say_types(targs, to);
            say_tparams(tparams, to);
        }
    }
}

fn say_types<'a>(ts: &'a [(Ty, Span)], to: &mut dyn FnMut(Says<'a>)) {
    ts.iter().for_each(|(t, _)| to(Says::Ty(t, Mark::Held)));
}

fn say_params<'a>(ps: &'a [Param], to: &mut dyn FnMut(Says<'a>)) {
    for Param {
        name: _,
        ty,
        held: _,
        group: _,
        keep: _,
        mutable: _,
        out: _,
        span: _,
        ty_span: _,
    } in ps
    {
        to(Says::Ty(ty, Mark::Held));
    }
}

fn say_caps<'a>(cs: &'a [CapParam], to: &mut dyn FnMut(Says<'a>)) {
    for CapParam {
        name: _,
        effect,
        region: _,
        // It narrows what may be supplied.
        bound: _,
        span: _,
        binder: _,
        effect_args,
        reserve: _,
    } in cs
    {
        to(Says::Effect(effect));
        say_types(effect_args, to);
    }
}

fn say_tparams<'a>(tps: &'a [TypeParam], to: &mut dyn FnMut(Says<'a>)) {
    for TypeParam {
        name: _,
        bound,
        default,
        span: _,
    } in tps
    {
        let TypeBoundDecl {
            sort: _,
            destr: _,
            copy: _,
            portable: _,
            fix: _,
            owned: _,
            // The effects the glue of a depender's own type may take.
            drops: _,
            reflect,
            canon,
            span: _,
            kept: _,
        } = bound;
        if let Some(ReflectBound {
            structs_only: _,
            traits,
        }) = reflect
        {
            traits.iter().for_each(|(e, _)| to(Says::Effect(e)));
        }
        for CanonBound {
            effect,
            args,
            span: _,
        } in canon
        {
            to(Says::Effect(effect));
            say_types(args, to);
        }
        if let Some((t, _)) = default {
            to(Says::Ty(t, Mark::Held));
        }
    }
}

/// An item that may run for a depender.
#[derive(Clone, Debug)]
pub struct Reached<'p> {
    pub item: ItemRef<'p>,
    /// The code of it that runs under a declared row, as its interface names it: a function, a
    /// struct's drop glue, a handler, the clause of an effect-generic one. A foreign effect's own
    /// handler is none, since the root installs it wherever that effect is admitted (W-Root
    /// clause 6).
    pub code: Option<InterfaceItem>,
    /// The effects of that row which a ceiling bounds: not the effect of its installer's choosing
    /// that an effect-generic clause only forwards to, nor those that a trait of no package here
    /// says its own methods take, which whoever calls the trait gives them.
    pub takes: Vec<&'p str>,
    /// The effects of the boxed closures a depender may hold by it, each once: code it may have
    /// written, run with what its caller supplies at the call.
    pub closures: Vec<String>,
    /// Whether the answer a handler's interface fixes leads to anything: it names a type that a
    /// package here declares, or a boxed closure with a row.
    pub answers: bool,
}

impl<'p> Reached<'p> {
    pub fn name(&self) -> &'p str {
        self.item.name().expect("a `canon` is never reached itself")
    }

    pub fn span(&self) -> Span {
        self.item.span()
    }
}

/// The type a handler's interface lines say its `with` answers, where that is fixed.
pub fn answer<'l>(lines: impl IntoIterator<Item = &'l str>) -> Option<Ty> {
    // A committed line may say anything: one that is no type differs from the checker's, which
    // R-Interface reports.
    crate::syntax::parse_ty_text(lines.into_iter().find_map(fixed_answer)?)
}

struct Reach<'p, 'a> {
    whose: &'a dyn Fn(Span) -> Whose,
    names: Option<&'a Names>,
    answers: &'a dyn Fn(&str) -> Option<Ty>,
    /// The named items, which no two share a name of (W-Name).
    items: HashMap<&'p str, ItemRef<'p>>,
    met: HashMap<&'p str, Mark>,
    /// Those whose declarations are not read yet, by the mark each was met by.
    left: Vec<(ItemRef<'p>, Mark)>,
}

impl<'p> Reach<'p, '_> {
    fn meet(&mut self, i: ItemRef<'p>, mark: Mark) {
        let Some(n) = i.name().filter(|_| (self.whose)(i.span()).entered()) else {
            return;
        };
        if self.met.get(n).is_none_or(|m| *m < mark) {
            self.met.insert(n, mark);
            self.left.push((i, mark));
        }
    }

    fn name(&mut self, n: &str, mark: Mark) {
        if let Some(&i) = self.items.get(n) {
            self.meet(i, mark);
        }
    }

    fn effect(&mut self, n: &str) {
        self.name(n, Mark::Held);
        self.name(self.trait_of(n), Mark::Held);
    }

    /// The trait effect `e` is, where an impl's row gave it one of its own, `Tr__row_…`
    /// (surface.md §10), and `e` itself elsewhere: a module may be called `row_…` too, so what
    /// comes before is a trait only where the program has it.
    fn trait_of<'e>(&self, e: &'e str) -> &'e str {
        (e.rmatch_indices("__row_").map(|(at, _)| &e[..at]))
            .find(|tr| matches!(self.items.get(tr), Some(ItemRef::Effect(_))))
            .unwrap_or(e)
    }

    fn held(&self, n: &str) -> bool {
        self.met.get(n) == Some(&Mark::Held)
    }

    fn said(&mut self, s: Says<'p>) {
        match s {
            Says::Ty(t, mark) => self.ty(t, mark),
            Says::Effect(e) => self.effect(e),
            Says::Consumer(f) => self.name(f, Mark::Held),
        }
    }

    /// Each struct and enum `t` names, and each effect of a closure's row. A value that is only
    /// destroyed ends neither what it borrows nor what a function in it is over.
    fn ty(&mut self, t: &Ty, mark: Mark) {
        match t {
            Ty::Borrow(..) | Ty::Slice(_) | Ty::Fn(_) | Ty::Dyn(..) if mark == Mark::Destroyed => {
                return;
            }
            Ty::Named(n, ..) => self.name(n, mark),
            Ty::Fn(f) | Ty::Dyn(_, _, _, f) => f.caps.iter().for_each(|c| self.effect(&c.effect)),
            _ => {}
        }
        t.children().for_each(|c| self.ty(c, mark));
    }

    /// Hands `to` what the declaration of `i` says, and `answer` what a handler answers.
    fn each(
        &self,
        i: ItemRef<'p>,
        mark: Mark,
        to: &mut dyn FnMut(Says<'p>),
        answer: &mut dyn FnMut(&Ty),
    ) {
        let kept = (self.names.zip(i.name()))
            .and_then(|(x, n)| x.exposure().private_fields.get(n))
            .map_or(&[][..], Vec::as_slice);
        says(i, mark, kept, to);
        if let ItemRef::Handler(h) = i
            && let Some(t) = (self.answers)(&h.name)
        {
            answer(&t);
        }
    }

    /// Reads the declarations left, and those they reach.
    fn read(&mut self) {
        while let Some((i, mark)) = self.left.pop() {
            let (mut said, mut answered) = (Vec::new(), None);
            self.each(i, mark, &mut |s| said.push(s), &mut |t| {
                answered = Some(t.clone());
            });
            said.into_iter().for_each(|s| self.said(s));
            if let Some(t) = answered {
                self.ty(&t, Mark::Held);
            }
        }
    }

    /// The effects of the boxed closures that `i` lets a depender hold.
    fn closures(&self, i: ItemRef<'p>, mark: Mark) -> Vec<String> {
        fn walk(t: &Ty, out: &mut Vec<String>) {
            if let Ty::Dyn(_, _, _, f) = t {
                for c in &f.caps {
                    if !out.contains(&c.effect) {
                        out.push(c.effect.clone());
                    }
                }
            }
            t.children().for_each(|c| walk(c, out));
        }
        let (mut out, mut answered) = (Vec::new(), Vec::new());
        self.each(
            i,
            mark,
            &mut |s| {
                if let Says::Ty(t, Mark::Held) = s {
                    walk(t, &mut out);
                }
            },
            &mut |t| walk(t, &mut answered),
        );
        answered.retain(|e| !out.contains(e));
        out.extend(answered);
        out
    }

    /// Whether a depender may hold a value of `t`: it may each struct and enum it names that a
    /// package declares.
    fn holds(&self, t: &Ty) -> bool {
        let own = match t {
            Ty::Named(n, ..) => self.held(n) || self.other(n),
            _ => true,
        };
        own && t.children().all(|c| self.holds(c))
    }

    /// Whether item `n` is none of a package's here, or not one the program has.
    fn other(&self, n: &str) -> bool {
        (self.items.get(n)).is_none_or(|i| (self.whose)(i.span()) == Whose::Other)
    }

    fn trait_method(&self, f: &FnDecl) -> Option<&TraitMethod> {
        self.names.and_then(|x| x.trait_method(&f.name))
    }

    /// Whether a depender may call `f`, a `pub` function of a package beneath, with no name of that
    /// package: a method, on what it holds, or by a type it can name (`Int::make()`).
    fn called(&self, f: &FnDecl) -> bool {
        // One a trait provides, once an impl of the trait is reached: the trait is among its
        // capabilities, or, where it declares a row, a bound of its `Self`.
        if let Some(tp) = f.tparams.iter().find(|tp| tp.name == SELF_TYPE) {
            let bounds = tp.bound.canon.iter().map(|c| &c.effect);
            return (f.caps.iter().map(|c| &c.effect).chain(bounds))
                .any(|e| self.held(self.trait_of(e)));
        }
        let of = self.trait_method(f);
        if of.is_some_and(|m| !self.seen(&m.of)) {
            return false;
        }
        match f.params.first().filter(|p| p.name == SELF_PARAM) {
            Some(p) => self.holds(&p.ty),
            // A trait's, a function of the type before its last name; an inherent one's type is the
            // package's own, which a depender cannot name.
            None => {
                of.is_some() && (f.name.rsplit_once("__")).is_some_and(|(head, _)| self.other(head))
            }
        }
    }

    /// Whether an answer of type `t` leads to anything (`Reached::answers`).
    fn leads(&self, t: &Ty) -> bool {
        let itself = match t {
            Ty::Named(n, ..) => {
                (self.items.get(&**n)).is_some_and(|i| (self.whose)(i.span()).entered())
            }
            Ty::Dyn(_, _, _, f) => !f.caps.is_empty(),
            _ => false,
        };
        itself || t.children().any(|c| self.leads(c))
    }

    /// The trait that `h` implements, if it is an impl's.
    fn implemented(&self, h: &HandlerDecl) -> Option<&'p EffectDecl> {
        let Some(&ItemRef::Effect(e)) = self.items.get(&*h.effect) else {
            return None;
        };
        (e.tparams.first().is_some_and(|tp| tp.name == SELF_TYPE)).then_some(e)
    }

    /// Whether code outside its module may perform on effect `e`, or call it as a trait's.
    fn seen(&self, e: &str) -> bool {
        let e = self.trait_of(e);
        (self.names.is_some_and(|x| x.exposure().items.contains(e)))
            || self.held(e)
            || self.other(e)
    }

    /// The code of `i` that runs under a declared row, and what of that row a ceiling bounds
    /// (`Reached::takes`).
    fn code(&self, i: ItemRef<'p>) -> (Option<InterfaceItem>, Vec<&'p str>) {
        let names = |cs: &'p [CapParam]| cs.iter().map(|c| c.effect.as_str());
        match i {
            ItemRef::Fn(f) => {
                let each = template(&f.name).is_some();
                let given = (self.trait_method(f)).filter(|m| self.other(&m.of));
                let takes = names(&f.caps)
                    .filter(|e| !each || *e != FORWARD)
                    .filter(|e| given.is_none_or(|m| !m.row.iter().any(|r| r == e)));
                (Some(InterfaceItem::Fn(f.name.clone())), takes.collect())
            }
            ItemRef::Struct(s) => match &s.drop {
                Some(d) => (
                    Some(InterfaceItem::Drop(s.name.clone())),
                    names(&d.caps).collect(),
                ),
                None => (None, Vec::new()),
            },
            ItemRef::Handler(h) if h.foreign.is_none() => {
                // A copy of the trait for one row declares that row: the trait itself is asked.
                let of =
                    (self.implemented(h)).and_then(|_| self.items.get(self.trait_of(&h.effect)));
                let given: Vec<&str> = match of {
                    Some(&ItemRef::Effect(e)) if (self.whose)(e.span) == Whose::Other => (e.ops)
                        .iter()
                        .flat_map(|o| o.row.iter().flatten())
                        .map(|(n, _)| n.as_str())
                        .collect(),
                    _ => Vec::new(),
                };
                let takes = names(&h.caps).filter(|e| !given.contains(e));
                (
                    Some(InterfaceItem::Handler(h.name.clone())),
                    takes.collect(),
                )
            }
            ItemRef::Handler(_)
            | ItemRef::Effect(_)
            | ItemRef::Limit(_)
            | ItemRef::Enum(_)
            | ItemRef::Extern(_)
            | ItemRef::Const(_)
            | ItemRef::Canon(_) => (None, Vec::new()),
        }
    }
}

/// The items of `prog` that the packages `whose` says are `Own` let code outside them run: what
/// they declare `pub` (`names`; Core W marks functions and `const`s alone), what those state, the
/// impls at the types a depender may so hold, and of the packages beneath, the methods of those. A
/// copy made for a use (`Names::relocated`) is that use's. `answers`: the type each handler's
/// interface fixes its answer to (`answer`). Functions that are not `pub` are first, then each kind
/// in the program's order.
pub fn reached<'p>(
    prog: &'p Program,
    names: Option<&Names>,
    whose: &dyn Fn(Span) -> Whose,
    answers: &dyn Fn(&str) -> Option<Ty>,
) -> Vec<Reached<'p>> {
    let shown = |n: &str| names.is_some_and(|x| x.exposure().items.contains(n));
    let whose = |s: Span| match names.is_some_and(|x| x.relocated(s.item)) {
        true => Whose::Copy,
        false => whose(s),
    };
    let mut r = Reach {
        whose: &whose,
        names,
        answers,
        items: (prog.items())
            .filter_map(|i| Some((i.name()?, i)))
            .collect(),
        met: HashMap::new(),
        left: Vec::new(),
    };
    // Those of each impl that nothing met reaches yet: a `canon` may name a handler of another's,
    // and one with a row of its own has none in the program.
    let mut impls: Vec<ItemRef> = Vec::new();
    let mut methods: Vec<&FnDecl> = Vec::new();
    for i in prog.items().filter(|i| whose(i.span()).entered()) {
        let public = match i {
            // The clause of a `pub` effect-generic handler, which has no handler until it is
            // installed.
            ItemRef::Fn(f) => f.public || template(&f.name).is_some_and(|h| shown(&h)),
            ItemRef::Const(c) => c.public,
            ItemRef::Handler(h) if r.implemented(h).is_some() => {
                impls.push(i);
                false
            }
            ItemRef::Canon(_) => {
                impls.push(i);
                false
            }
            ItemRef::Effect(EffectDecl { name, .. })
            | ItemRef::Limit(LimitItem { name, .. })
            | ItemRef::Struct(StructDecl { name, .. })
            | ItemRef::Enum(EnumDecl { name, .. })
            | ItemRef::Extern(ExternDecl { name, .. })
            | ItemRef::Handler(HandlerDecl { name, .. }) => shown(name),
        };
        if whose(i.span()) == Whose::Own {
            if public {
                r.meet(i, Mark::Held);
            }
        } else if let ItemRef::Fn(f) = i
            && f.public
        {
            methods.push(f);
        }
    }
    loop {
        r.read();
        impls.retain(|&i| {
            let (effect, args) = match i {
                ItemRef::Handler(h) => (&h.effect, &h.effect_args),
                ItemRef::Canon(c) => (&c.effect, &c.effect_args),
                _ => unreachable!("an impl is a handler or a `canon`"),
            };
            if !r.seen(effect) || !args.first().is_none_or(|(t, _)| r.holds(t)) {
                return true;
            }
            match i {
                // It has no name to meet it by.
                ItemRef::Canon(_) => r.left.push((i, Mark::Held)),
                _ => r.meet(i, Mark::Held),
            }
            false
        });
        methods.retain(|&f| {
            let called = r.called(f);
            if called {
                r.meet(ItemRef::Fn(f), Mark::Held);
            }
            !called
        });
        if r.left.is_empty() {
            break;
        }
    }
    let rank = |i: &ItemRef| match i {
        ItemRef::Fn(f) => u8::from(f.public),
        ItemRef::Struct(_) => 2,
        ItemRef::Enum(_) => 3,
        ItemRef::Effect(_) => 4,
        ItemRef::Handler(_) => 5,
        ItemRef::Extern(_) => 6,
        ItemRef::Const(_) | ItemRef::Limit(_) | ItemRef::Canon(_) => 7,
    };
    let mut out: Vec<(ItemRef, Mark)> = (prog.items())
        .filter(|i| whose(i.span()).entered())
        .filter_map(|i| Some((i, *r.met.get(i.name()?)?)))
        .collect();
    out.sort_by_key(|(i, _)| rank(i));
    (out.into_iter())
        .map(|(item, mark)| {
            let (code, takes) = r.code(item);
            let closures = r.closures(item, mark);
            let answer = match item {
                ItemRef::Handler(h) => answers(&h.name),
                _ => None,
            };
            Reached {
                item,
                code,
                takes,
                closures,
                answers: answer.is_some_and(|t| r.leads(&t)),
            }
        })
        .collect()
}

/// Whether effect `e` is a foreign one, whose handler the root alone installs (W-Root clause 6).
pub fn foreign(prog: &Program, e: &str) -> bool {
    (prog.handlers.iter()).any(|h| h.effect == e && h.foreign == Some(Foreign::Link))
}
