//! Export of a Kernel W program (the fragment of Core W in `model/KW/Syntax.lean`) as the JSON
//! that Lean's derived `FromJson` for `KW.Program` reads.
//!
//! The translation is syntactic: names are written as the user wrote them, every expression
//! carries the line of its first token (0 in the prelude), and a block becomes a `let_`/`seq`
//! chain ending in its tail. Every item of the user's files is written, and of std's modules only
//! those the user's items reach (`cut_to_reach`). The first construct outside the fragment ends
//! the export.
//!
//! `coverage` runs the same writer as a census: every construct outside the fragment is noted
//! against the item it is written in and the writer goes on, so each function's report is what
//! its own declaration and every item it names, transitively, hold (`weir kernel --coverage`).
//!
//! The writer `W` is written in layers, each an `impl W` of its own: the declarations
//! (`decls`) over the expressions (`expr`) over the types (`ty`), all over the JSON primitives
//! (`print`); this file holds its state, the lookups and refusals every layer makes, and the
//! entry points. The census and its report are `census`.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use crate::check::Literals;
use crate::syntax::RootEffect;
use crate::syntax::{
    CapParam, Child, EffectDecl, EnumDecl, Expr, FileId, FnDecl, HandlerDecl, Kind, Program,
    RegionClass, Render, SourceMap, Span, StructDecl, Ty, TypeParam,
};

mod census;
mod decls;
mod expr;
mod print;
mod ty;

use census::Tally;
pub use census::{Coverage, coverage};

/// Whether the effect named `name` is a prelude effect in the fragment; the others (`Io`,
/// `Spawn`, …) are not exported. `Alloc` and `Free` are in it as capabilities, and, in a program
/// with a user handler of one (S6 R7), with their ops performed and handled (`allocator`).
fn kernel_effect(name: &str) -> bool {
    use RootEffect::*;
    matches!(
        RootEffect::from_name(name),
        Some(Panic | Fatal | Process | Throw | Signal | Stderr | Stdout | Alloc | Free)
    )
}

/// Whether the effect named `name` is the prelude's `Alloc` or `Free`.
fn allocator(name: &str) -> bool {
    RootEffect::from_name(name).is_some_and(RootEffect::serves_region)
}

/// Whether the `i`th of `caps` is a `Free` parameter.
fn free_at(caps: &[CapParam], i: usize) -> bool {
    caps.get(i).is_some_and(|c| c.effect == "Free")
}

/// Whether `t` names a storage block `Mem` or the prelude's `Layout` (S6 R7), through the borrows,
/// continuations and queues the fragment has: the fragment keeps both to parameters, results and
/// locals (W-Type clause 16 rejects a `Layout` field, which the model does not transcribe).
fn names_storage(t: &Ty) -> bool {
    match t {
        Ty::Mem(_) => true,
        Ty::Named(n, None, args) => n == "Layout" && args.is_empty(),
        Ty::Borrow(_, t, _) | Ty::Cont(t, _) | Ty::Queue(t, _) => names_storage(t),
        _ => false,
    }
}

/// Whether `t` names the `home` region (R-Home): a struct with such a field is homed.
fn names_home(t: &Ty) -> bool {
    let mut rs = Vec::new();
    t.regions(&mut rs);
    rs.iter().any(|r| r == "home")
}

/// Whether `span` is in the user's program rather than the prelude.
fn user(span: Span) -> bool {
    span.file != FileId::Prelude
}

/// A user effect, or a prelude effect in the fragment.
fn kept_effect(e: &EffectDecl) -> bool {
    user(e.span) || kernel_effect(&e.name)
}

/// A user handler, or a prelude handler of an effect in the fragment (not executors, nurseries
/// or allocators such as `FixedBuffer`).
fn kept_handler(h: &HandlerDecl) -> bool {
    user(h.span) || (kernel_effect(&h.effect) && !allocator(&h.effect))
}

/// The capability parameters of the user's functions, handlers and drop glue.
fn user_cap_params(prog: &Program) -> impl Iterator<Item = &CapParam> {
    let fns = (prog.fns.iter())
        .filter(|f| user(f.span))
        .flat_map(|f| &f.caps);
    let handlers = (prog.handlers.iter())
        .filter(|h| user(h.span))
        .flat_map(|h| &h.caps);
    let drops = (prog.structs.iter())
        .filter(|s| user(s.span))
        .flat_map(|s| &s.drop);
    fns.chain(handlers).chain(drops.flat_map(|d| &d.caps))
}

/// Whether `c`'s bound gives its `alloc` a kind other than `tail`.
fn bound_refuses(c: &CapParam) -> bool {
    (c.bound.kinds.iter()).any(|(o, k)| o == "alloc" && *k != Kind::Tail)
}

/// Whether `h` is an `Alloc` handler whose `alloc` clause is not `tail`.
fn refusing_handler(h: &HandlerDecl) -> bool {
    h.effect == "Alloc" && (h.clauses.iter()).any(|c| c.op == "alloc" && c.kind != Kind::Tail)
}

/// Where the program declares a capability whose `alloc` may not be `tail`: a user `Alloc`
/// handler whose `alloc` clause is not, or a capability parameter bounded to such an `alloc`.
/// The root's and an owner's `alloc` are `tail`, so in the fragment these are the only ones
/// (R-FrameAlloc clause 13).
fn refusing_alloc(prog: &Program) -> Option<Span> {
    let mut handlers = (prog.handlers.iter()).filter(|h| user(h.span));
    (handlers.find(|h| refusing_handler(h)).map(|h| h.span)).or_else(|| {
        user_cap_params(prog)
            .find(|c| bound_refuses(c))
            .map(|c| c.span)
    })
}

/// A construct outside the fragment, and where it is: the first, which ends the export, or one
/// a census notes.
#[derive(Debug)]
pub struct Outside {
    pub what: String,
    pub span: Span,
}

/// `what at file:line`, or `what in the prelude`, the place as `--coverage` writes it.
impl Render for Outside {
    fn render(&self, sm: &SourceMap, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.span.file {
            FileId::Prelude => write!(f, "{} in the prelude", self.what),
            FileId::User(_) => write!(f, "{} at {}", self.what, place_of(sm, self.span)),
        }
    }
}

type Res = Result<(), Outside>;

/// The JSON of `prog` as a `KW.Program`, or the first construct outside the fragment. `sm`
/// gives each construct's line. `unused` are the capability parameters R-UnusedCap reports in
/// `prog`'s check: the model does not state the rule, so a program it rejects is outside.
/// `literals` are what that check recorded, whatever its verdict: of them, the calls taking
/// their callee's frame from an `Alloc` they supply (R-FrameAlloc clause 5, `Literals::frames`).
pub fn export(
    prog: &Program,
    sm: &SourceMap,
    unused: &[Span],
    literals: Option<&Literals>,
) -> Result<String, Outside> {
    if let Some(&at) = unused.first() {
        return Err(outside("unused capability parameter (R-UnusedCap)", at));
    }
    let cut = cut_to_reach(prog, sm, unused, literals);
    let mut w = W::new(cut.as_ref().unwrap_or(prog), prog, sm, literals, None);
    w.program()?;
    Ok(w.out)
}

/// `prog` cut to what weir checks of it, if that is less: every item of the user's files, and of
/// the std modules it loads (`Program::std_files`) only those the user's items name, directly or
/// through others (the census's closure, `Coverage::reach`). Weir checks a std module's units
/// only where a check reaches them (decision 2440), and a std item names only std's and the
/// prelude's, so an item the user's never reach is in no unit weir checks for this program.
fn cut_to_reach(
    prog: &Program,
    sm: &SourceMap,
    unused: &[Span],
    literals: Option<&Literals>,
) -> Option<Program> {
    if prog.std_files.is_empty() {
        return None;
    }
    let keep = coverage(prog, sm, unused, literals).std_reached();
    let kept = |s: Span| !prog.std_files.contains(&s.file) || keep.contains(&s);
    let mut cut = prog.clone();
    cut.effects.retain(|d| kept(d.span));
    cut.limits.retain(|d| kept(d.span));
    cut.structs.retain(|d| kept(d.span));
    cut.enums.retain(|d| kept(d.span));
    cut.fns.retain(|d| kept(d.span));
    cut.externs.retain(|d| kept(d.span));
    cut.handlers.retain(|d| kept(d.span));
    cut.consts.retain(|d| kept(d.span));
    cut.canons.retain(|d| kept(d.span));
    Some(cut)
}

/// `file:line`, or `prelude`.
fn place_of(sm: &SourceMap, span: Span) -> String {
    match span.file {
        FileId::Prelude => "prelude".to_string(),
        FileId::User(_) => format!("{}:{}", sm.name(span.file), sm.loc(span).line),
    }
}

struct W<'p> {
    out: String,
    /// What is written: the program, cut to what weir checks of it (`cut_to_reach`).
    prog: &'p Program,
    /// The program uncut, whose names weir resolves (`program`'s repeated-name gate).
    whole: &'p Program,
    sm: &'p SourceMap,
    /// The capability parameters of the `fn` being written, how many times its body names one
    /// (capability arguments, perform targets, places, consumed names), and whether it installs
    /// a handler: what `fn_decl` needs to decide whether a `pub` function's R-Bound stays inside
    /// the fragment.
    caps: &'p [CapParam],
    /// The type parameters of the `fn` being written: the `Ty::Param`s its types may name.
    tparams: &'p [TypeParam],
    cap_uses: usize,
    installs: bool,
    /// The capabilities in scope, innermost last, with their effects: fn, handler and glue
    /// capability parameters, `finally`'s capability and `with` binders.
    /// Each with whether its `alloc` may not be `tail` (`refuses`).
    cap_scope: Vec<(String, String, bool)>,
    /// Whether `main` is being written, where `_` is the heap: `Box[heap]` there is a `Box[_]`
    /// (`KW.Ty.box`); anywhere else it names the heap, a region other than the code unit's
    /// ambient one (R-Home), written `Ty.rbox "heap"`.
    in_main: bool,
    /// Where the type being written is (S6 R5): owners are written only in a `let` annotation,
    /// where `KW.check` resolves their regions.
    ty_at: TyAt,
    /// The parameters of the `fn` being written that borrow an unbranded tracked or pool owner
    /// (S6 R6a): weir names that owner's region by the parameter (R-Home's owner operands),
    /// which `KW.check` does not brand, so a type naming it or an owner operand through it
    /// stays outside until R6b's region parameters.
    owner_params: Vec<String>,
    /// The regions the types written in the current `fn` name (`fn_decl`'s region parameters).
    regions_written: Vec<String>,
    /// Whether the program has a user `Alloc` or `Free` handler (S6 R7): then the prelude's
    /// allocator ops are written with their signatures, `Mem` and `Layout` are types of the
    /// fragment, and allocator ops may be performed.
    allocators: bool,
    /// Whether `resize`'s parameters are being written, the one place `&mut Mem[_]` is admitted.
    resize_param: bool,
    ix: Index<'p>,
    /// What the program's check recorded (`export`).
    literals: Option<&'p Literals>,
    /// Where a capability with a non-`tail` `alloc` is declared, if anywhere (`refusing_alloc`).
    refusing_alloc: Option<Span>,
    /// Whether a user capability parameter's bound writes a `row`.
    row_bound: bool,
    /// The calls and `with`s W-Type clause 13 refuses for growing their capability's instances
    /// (`check::growing_supplies`), over the program weir checks.
    growing: Vec<Span>,
    /// A census's (`coverage`): then a construct outside the fragment is noted and the writing
    /// goes on, its JSON never read.
    tally: Option<RefCell<Tally<'p>>>,
}

impl<'p> W<'p> {
    fn new(
        prog: &'p Program,
        whole: &'p Program,
        sm: &'p SourceMap,
        literals: Option<&'p Literals>,
        tally: Option<RefCell<Tally<'p>>>,
    ) -> W<'p> {
        W {
            out: String::new(),
            prog,
            whole,
            sm,
            caps: &[],
            tparams: &[],
            cap_uses: 0,
            installs: false,
            cap_scope: Vec::new(),
            in_main: false,
            ty_at: TyAt::Other,
            owner_params: Vec::new(),
            regions_written: Vec::new(),
            allocators: (prog.handlers.iter()).any(|h| user(h.span) && allocator(&h.effect)),
            resize_param: false,
            ix: Index::new(prog),
            literals,
            refusing_alloc: refusing_alloc(prog),
            row_bound: user_cap_params(prog).any(|c| c.bound.row.is_some()),
            growing: crate::check::growing_supplies(whole),
            tally,
        }
    }

    /// Notes `o` in the census, against the item being written.
    fn note(&self, o: Outside) {
        if let Some(t) = &self.tally {
            t.borrow_mut().note(o);
        }
    }

    /// `what` at `span` is outside the fragment: the export ends there; a census notes it and
    /// goes on.
    fn reject(&self, what: impl std::fmt::Display, span: Span) -> Res {
        let o = outside(what, span);
        match self.tally {
            None => Err(o),
            Some(_) => {
                self.note(o);
                Ok(())
            }
        }
    }

    /// `reject`, then the census goes on into the types written inside `ty`.
    fn reject_ty(&mut self, what: impl std::fmt::Display, ty: &Ty, span: Span) -> Res {
        self.reject(what, span)?;
        for t in ty.children() {
            self.ty(t, span)?;
        }
        Ok(())
    }

    /// `reject`, then the census goes on into `e`'s operands and blocks.
    fn reject_expr(&mut self, what: impl std::fmt::Display, span: Span, e: &Expr) -> Res {
        self.reject(what, span)?;
        let mut kids = Vec::new();
        Child::Expr(e).children(|c| kids.push(c));
        for c in kids {
            match c {
                Child::Expr(e) => self.expr(e)?,
                Child::Block(b) => self.block(b)?,
            }
        }
        Ok(())
    }

    /// `reject` of type arguments, then the census goes on into them.
    fn reject_targs(&mut self, what: &str, targs: &[(Ty, Span)], span: Span) -> Res {
        self.reject(what, span)?;
        for (t, s) in targs {
            self.ty(t, *s)?;
        }
        Ok(())
    }

    /// The census's item becomes the one declared at `at` (none: the program's). Its text, which
    /// nothing reads, starts anew, so that one too long (`MAX_TEXT`) puts itself alone outside.
    fn enter(&mut self, at: Option<Span>) {
        if let Some(t) = &self.tally {
            t.borrow_mut().enter(at);
            self.out.clear();
        }
    }

    /// The census notes that the item being written names `n`.
    fn note_name(&self, n: &str) {
        if let Some(t) = &self.tally {
            t.borrow_mut().name(n);
        }
    }
}

/// The program's declarations by name, built once: each lookup the writer makes per expression
/// or type is a hash probe, never a scan of the program. Each name maps to its declarations in
/// program order, so the first is what a scan's `find` returns.
struct Index<'p> {
    structs: HashMap<&'p str, Vec<&'p StructDecl>>,
    enums: HashMap<&'p str, &'p EnumDecl>,
    /// The first enum declaring each variant.
    variants: HashMap<&'p str, &'p EnumDecl>,
    effects: HashMap<&'p str, Vec<&'p EffectDecl>>,
    fns: HashMap<&'p str, &'p FnDecl>,
    handlers: HashMap<&'p str, Vec<&'p HandlerDecl>>,
    consts: HashSet<&'p str>,
    /// Whether some struct has a field whose type names `home`.
    home_field: bool,
    /// Per capability position, whether some user struct's drop glue takes a `Free` there.
    glue_free: Vec<bool>,
}

impl<'p> Index<'p> {
    fn new(prog: &'p Program) -> Index<'p> {
        let mut ix = Index {
            structs: HashMap::new(),
            enums: HashMap::new(),
            variants: HashMap::new(),
            effects: HashMap::new(),
            fns: HashMap::new(),
            handlers: HashMap::new(),
            consts: prog.consts.iter().map(|c| c.name.as_str()).collect(),
            home_field: (prog.structs.iter()).any(|s| s.fields.iter().any(|f| names_home(&f.ty))),
            glue_free: Vec::new(),
        };
        for s in &prog.structs {
            ix.structs.entry(&s.name).or_default().push(s);
            if let Some(d) = s.drop.as_ref().filter(|_| user(s.span)) {
                ix.glue_free
                    .resize(ix.glue_free.len().max(d.caps.len()), false);
                for i in (0..d.caps.len()).filter(|&i| free_at(&d.caps, i)) {
                    ix.glue_free[i] = true;
                }
            }
        }
        for e in &prog.enums {
            ix.enums.entry(&e.name).or_insert(e);
            for v in &e.variants {
                ix.variants.entry(&v.name).or_insert(e);
            }
        }
        for e in &prog.effects {
            ix.effects.entry(&e.name).or_default().push(e);
        }
        for f in &prog.fns {
            ix.fns.entry(&f.name).or_insert(f);
        }
        for h in &prog.handlers {
            ix.handlers.entry(&h.name).or_default().push(h);
        }
        ix
    }
    fn structs(&self, n: &str) -> &[&'p StructDecl] {
        self.structs.get(n).map_or(&[], Vec::as_slice)
    }
    fn handlers(&self, n: &str) -> &[&'p HandlerDecl] {
        self.handlers.get(n).map_or(&[], Vec::as_slice)
    }

    /// The struct named `n`.
    fn struct_named(&self, n: &str) -> Option<&'p StructDecl> {
        self.structs(n).first().copied()
    }

    /// The enum named `n`.
    fn enum_named(&self, n: &str) -> Option<&'p EnumDecl> {
        self.enums.get(n).copied()
    }

    /// The enum declaring variant `v`.
    fn variant_of(&self, v: &str) -> Option<&'p EnumDecl> {
        self.variants.get(v).copied()
    }

    /// The function named `n`.
    fn fn_named(&self, n: &str) -> Option<&'p FnDecl> {
        self.fns.get(n).copied()
    }

    /// Whether `n` names a `const`.
    fn is_const(&self, n: &str) -> bool {
        self.consts.contains(n)
    }

    /// Whether a declaration of effect `n` is a prelude effect left out of the fragment.
    fn effect_left_out(&self, n: &str) -> bool {
        (self.effects.get(n).into_iter().flatten()).any(|e| !kept_effect(e))
    }
}

/// Where a type is written: a `let` annotation, or anywhere else.
#[derive(Clone, Copy, PartialEq, Eq)]
enum TyAt {
    Let,
    Other,
}

fn outside(what: impl std::fmt::Display, span: Span) -> Outside {
    Outside {
        what: what.to_string(),
        span,
    }
}

/// A tracked or pool owner type whose brand is a hole (S6 R6a): behind a parameter's or a type
/// argument's borrow weir fills it (R-Home's owner operands, W-Type clause 17), `KW.check` not.
fn unbranded_released(t: &Ty) -> bool {
    matches!(
        t,
        Ty::Owner(RegionClass::Tracked | RegionClass::Pool, None, _)
    )
}

impl<'p> W<'p> {
    /// A binder spelled like a variant or a `const` is W-Name (decision 271, W-Name clauses 4 and
    /// 6), which the model does not transcribe (it sees a `const` only as its literal); such
    /// programs stay outside.
    fn binder(&self, name: &str, span: Span) -> Res {
        if self.ix.variant_of(name).is_some() {
            self.reject(format_args!("binder `{name}` spelled like a variant"), span)?;
        }
        if self.ix.is_const(name) {
            self.reject(format_args!("binder `{name}` spelled like a `const`"), span)?;
        }
        Ok(())
    }
}
