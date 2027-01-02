//! Metamorphic properties of the checker over the corpus: program transforms the design says
//! cannot matter must leave the verdict and the reported (rule, line) set unchanged. Most
//! transforms work on the parsed AST in memory, so diagnostics keep their original spans; the
//! position properties edit the text and compare two analyses. One case per worker (`harness =
//! false` over `common::run_cases`): a property of one program, named `<property>::<program>`
//! (a corpus case, a file from the root, `generated/<seed>` or `family/<name>`); a property's
//! count of programs it transformed is judged once every case of it ran.
//!
//! Env: `WEIR_MONO_DIR=<dir>` runs the tool `hand_instantiate_files` instead of the cases.

mod common;
#[allow(dead_code)] // generate.rs lints the generator
mod generator;

use common::user;
use common::walk;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

use weir::Analysis;
use weir::check::{Diag, InterfaceItem, Report, Rule, TParams, report};
use weir::syntax::{
    Block, BlockId, Builtin, CapArg, CapArgKind, CapParam, Child, ChildMut, Clause, ConvertOp,
    DropDecl, EffectDecl, EnumDecl, Expr, ExprId, ExprKind, ExternLink, FieldInit, FileId, FnDecl,
    FnTy, Guard, HandlerDecl, Inside, ItemId, ItemNodes, LoopDomain, MatchArm, Moved, Mutability,
    NewInit, OpDecl, Param, ParamSort, Program, RawOp, ReflectQuery, SourceMap, Span, Stmt,
    StructDecl, Ty, TypeParam, VariantDecl, VariantPat, fill_type_defaults, subst_for,
};

/// Item permutations tried per case.
const PERMUTATIONS: u64 = 4;
/// Item permutations tried per surface program or std module, each elaborated with std.
const SURFACE_PERMUTATIONS: u64 = 1;
/// Times each case is checked for the determinism property.
const REPEATS: usize = 3;

/// A corpus case, analysed on its first property's use and kept for the others.
struct Case {
    name: String,
    src: String,
    an: OnceLock<Analysis>,
}

impl Case {
    fn an(&self) -> &Analysis {
        (self.an).get_or_init(|| Analysis::new(&self.name, &self.src))
    }

    fn sm(&self) -> &SourceMap {
        self.an().sources()
    }

    fn prog(&self) -> &Program {
        (self.an().program()).unwrap_or_else(|e| panic!("{}: {}", self.name, self.sm().show(e)))
    }

    /// The untransformed program's check, cached by the analysis.
    fn report(&self) -> &Report {
        self.an().report().expect("corpus case parses")
    }
}

/// A generated program (`generator::generate`), analysed on its first property's use and kept
/// for the others.
struct Generated {
    src: String,
    an: Analysis,
}

impl Generated {
    fn of(seed: u64) -> Generated {
        let src = generator::generate(generator::SplitMix::new(seed));
        let an = Analysis::new("generated.w", &src);
        Generated { src, an }
    }

    /// The program, when the checker accepts it.
    fn accepted(&self) -> Option<&Program> {
        let ok = self.an.report().is_ok_and(|r| r.diags.is_empty());
        ok.then(|| self.an.program().expect("checked"))
    }
}

/// Generated programs the generator properties run over (seeds `0..GENERATED`).
const GENERATED: u64 = 350;

/// A copy of the case's program, to transform.
fn load(c: &Case) -> Program {
    c.prog().clone()
}

/// The check of a program transformed in memory.
fn check(prog: &Program) -> Report {
    report(prog, None, None).expect("uncancelled")
}

/// The (rule, line) set the corpus annotates; empty exactly when the program is accepted.
fn rule_lines(sm: &SourceMap, ds: &[Diag]) -> BTreeSet<(Rule, u32)> {
    ds.iter().map(|d| (d.rule, sm.loc(d.span).line)).collect()
}

/// Ok when `got` reports the same (rule, line) set as `want`.
fn same_pairs(sm: &SourceMap, what: &str, want: &[Diag], got: &[Diag]) -> Result<(), String> {
    let (w, g) = (rule_lines(sm, want), rule_lines(sm, got));
    if w == g {
        return Ok(());
    }
    Err(format!(
        "{what}: missing {:?}, unexpected {:?}",
        w.difference(&g).collect::<BTreeSet<_>>(),
        g.difference(&w).collect::<BTreeSet<_>>()
    ))
}

/// Every identifier-shaped word of `src`: fresh names avoid them all.
fn words(src: &str) -> HashSet<String> {
    src.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .filter(|w| !w.is_empty())
        .map(str::to_string)
        .collect()
}

/// Fresh ids in one item, numbered after every node it has.
struct Fresh<'a> {
    item: ItemId,
    nodes: &'a mut ItemNodes,
}

impl Fresh<'_> {
    fn expr(&mut self) -> ExprId {
        self.nodes.exprs += 1;
        ExprId {
            item: self.item,
            local: self.nodes.exprs - 1,
        }
    }
    fn block(&mut self) -> BlockId {
        self.nodes.blocks += 1;
        BlockId {
            item: self.item,
            local: self.nodes.blocks - 1,
        }
    }
}

/// The handler each user `with` installs, in walk order.
fn with_sites(p: &Program) -> impl Iterator<Item = &str> {
    (walk::nodes(walk::user_bodies(p).map(Child::Block))).filter_map(|n| match n {
        Child::Expr(Expr {
            kind: ExprKind::With { handler, .. },
            ..
        }) => Some(handler.as_str()),
        Child::Expr(_) | Child::Block(_) => None,
    })
}

// ---------------------------------------------------------------- alpha-renaming

/// What a binder binds, as far as name resolution distinguishes it: a callee resolves to a
/// local closure or callback, never to a capability or an opened region. `Cap` and the value
/// binders (`Local`, `Other`) are W-Name's namespaces (decision 271).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Bind {
    Local,
    Cap,
    Label,
    Other,
}

/// Names whose meaning does not come from a binder (`result`: the root of an `ensures` atom,
/// which a parameter may not take, R-EnsureFact clause 1).
const RESERVED: [&str; 8] = [
    "self", "_", "home", "heap", "caller", "ct", "foreign", "result",
];

/// Injective renaming of every binder in the user file to a fresh name, following the parser's
/// scoping: a `let` binds after its initialiser, `with`/`open` bind in their
/// body, parameters and capability parameters in the body and signature. A spelling W-Name
/// relates to another (a variant's, a `const`'s, a type parameter's, or one a unit binds both
/// as a value and as a capability) is kept: renaming it would remove the clash the verdict is
/// about.
struct Renamer {
    scopes: Vec<(String, String, Bind)>,
    taken: HashSet<String>,
    next: u32,
    keep: HashSet<String>,
    /// The functions that run for others, each with the one it runs for, the first of them where
    /// several do; the one whose signature is being bound; and each such signature's names.
    runs_for: HashMap<String, String>,
    group: Option<String>,
    alike: HashMap<(String, String), String>,
    /// The code unit being renamed, and every (unit, name, kind) bound so far.
    unit: usize,
    bound: Vec<(usize, String, Bind)>,
    /// Where the expression being renamed starts, and the last such start of a use of each
    /// binder, by its new spelling.
    at: Cell<u32>,
    last: RefCell<HashMap<String, u32>>,
    /// The shadowing pass's state, when this is that pass (`Shadow`).
    shadow: Option<Shadow>,
}

/// The shadowing pass over a program every binder of which is spelled apart (`Renamer::rename`):
/// inside a closure literal, each value (`Local`) or capability binder takes the spelling of a
/// distinct binder of its namespace in scope at the literal that the literal never mentions,
/// while there is one; every other binder keeps its spelling. No use inside the literal meant the
/// outer binding, so the program means the same, and what the literal takes from outside it
/// (`check::free_names`) is unchanged. Liveness is by name (core.md §4, "liveness by name";
/// decision 7747), so an outer binding a use inside the literal could keep live longer is no
/// candidate: one is used again past the literal, live across it anyway. The other direction
/// remains: a binder spelled like such an outer binding reads its later uses as its own, which
/// only R-Escape at a region literal's end asks of a parameter in the corpus, so a literal
/// binding a region keeps its parameters' spellings. (Without the first, three corpus cases
/// report more; without the second, R-owner-replace-with-lock does.)
#[derive(Default)]
struct Shadow {
    /// The last use of each binder of the renamed program (`Renamer::last`).
    last: HashMap<String, u32>,
    /// Inside a literal: the outer spellings left for its value and capability binders.
    pool: Option<(Vec<String>, Vec<String>)>,
    /// Binders given an outer spelling.
    renamed: usize,
}

impl Renamer {
    fn new(src: &str) -> Self {
        Renamer {
            scopes: Vec::new(),
            taken: words(src),
            next: 0,
            keep: HashSet::new(),
            runs_for: HashMap::new(),
            group: None,
            alike: HashMap::new(),
            unit: 0,
            bound: Vec::new(),
            at: Cell::new(0),
            last: RefCell::new(HashMap::new()),
            shadow: None,
        }
    }

    /// Renames `prog`, keeping the spellings a first pass over a copy finds W-Name relates;
    /// returns them, and the last use of each binder as renamed (`Shadow::last`).
    fn rename(src: &str, prog: &mut Program) -> (HashSet<String>, HashMap<String, u32>) {
        let mut dry = Renamer::new(src);
        dry.program(&mut prog.clone());
        let mut keep: HashSet<String> = (prog.enums.iter())
            .flat_map(|e| e.variants.iter().map(|v| v.name.clone()))
            .collect();
        keep.extend(prog.consts.iter().map(|c| c.name.clone()));
        let tparams = (prog.fns.iter().flat_map(|f| &f.tparams))
            .chain(prog.handlers.iter().flat_map(|h| &h.tparams))
            .chain(prog.structs.iter().flat_map(|s| &s.tparams));
        keep.extend(tparams.map(|tp| tp.name.clone()));
        // A field loop's or reflected literal's field binder names a type: W-Name relates its
        // spelling to a value's of the same unit (R-reflect-lit-binder-names-value).
        let loop_binders =
            (walk::nodes(walk::user_bodies(prog).map(Child::Block))).filter_map(|n| match n {
                Child::Expr(Expr {
                    kind:
                        ExprKind::FieldLoop { var, .. }
                        | ExprKind::ReflectLit {
                            clause: Some(weir::syntax::FieldClause { field: var, .. }),
                            ..
                        },
                    ..
                }) => Some(var.clone()),
                _ => None,
            });
        keep.extend(loop_binders.collect::<Vec<_>>());
        // (as a capability, as a value) per (unit, name).
        let mut kinds: HashMap<(usize, &str), (bool, bool)> = HashMap::new();
        for (u, n, k) in &dry.bound {
            let seen = kinds.entry((*u, n.as_str())).or_default();
            match k {
                Bind::Cap => seen.0 = true,
                Bind::Local | Bind::Other => seen.1 = true,
                Bind::Label => {}
            }
        }
        let both = kinds.into_iter().filter(|(_, (cap, value))| *cap && *value);
        keep.extend(both.map(|((_, n), _)| n.to_string()));
        let mut r = Renamer::new(src);
        r.keep = keep;
        r.program(prog);
        (r.keep, r.last.into_inner())
    }

    /// Gives the binders of `prog`'s closure literals outer spellings (`Shadow`), after `rename`
    /// returned `keep` and `last`; the number of binders it gave one.
    fn shadow(
        src: &str,
        (keep, last): (HashSet<String>, HashMap<String, u32>),
        prog: &mut Program,
    ) -> usize {
        let mut r = Renamer::new(src);
        r.keep = keep;
        r.shadow = Some(Shadow {
            last,
            ..Shadow::default()
        });
        r.program(prog);
        r.shadow.map_or(0, |s| s.renamed)
    }

    /// Renames closure literal `e` in `node`, its binders taking the outer spellings in scope
    /// here that it never mentions and that are used past it (`Shadow`), in the shadowing pass
    /// and outside every literal.
    fn literal(&mut self, e: &mut Expr) {
        let Some(s) = self.shadow.as_ref().filter(|s| s.pool.is_none()) else {
            return self.node(e);
        };
        let mentioned = words(&format!("{e:?}"));
        let (mut values, mut caps) = (Vec::new(), Vec::new());
        for (_, new, k) in &self.scopes {
            let fresh = !mentioned.contains(new)
                && s.last.get(new).is_some_and(|&at| at > e.span.hi)
                && !RESERVED.contains(&new.as_str())
                && !self.keep.contains(new)
                && !values.contains(new)
                && !caps.contains(new);
            match k {
                Bind::Local if fresh => values.push(new.clone()),
                Bind::Cap if fresh => caps.push(new.clone()),
                Bind::Local | Bind::Cap | Bind::Label | Bind::Other => {}
            }
        }
        self.shadow.as_mut().expect("shadowing").pool = Some((values, caps));
        self.node(e);
        self.shadow.as_mut().expect("shadowing").pool = None;
    }

    fn lookup(&self, n: &str) -> Option<&(String, String, Bind)> {
        self.scopes
            .iter()
            .rev()
            .find(|(old, _, k)| *k != Bind::Label && old == n)
    }

    fn bind(&mut self, name: &mut String, kind: Bind) {
        self.bound.push((self.unit, name.clone(), kind));
        let new = if RESERVED.contains(&name.as_str()) || self.keep.contains(name.as_str()) {
            name.clone()
        } else if let Some(s) = &mut self.shadow {
            let pool = s.pool.as_mut().and_then(|(values, caps)| match kind {
                Bind::Local => Some(values),
                Bind::Cap => Some(caps),
                Bind::Label | Bind::Other => None,
            });
            match pool.and_then(Vec::pop) {
                Some(outer) => {
                    s.renamed += 1;
                    outer
                }
                None => name.clone(),
            }
        } else if let Some(new) =
            (self.group.as_ref()).and_then(|g| self.alike.get(&(g.clone(), name.clone())))
        {
            new.clone()
        } else {
            loop {
                self.next += 1;
                let cand = format!("{name}_{}", self.next);
                if self.taken.insert(cand.clone()) {
                    break cand;
                }
            }
        };
        if let Some(g) = &self.group {
            (self.alike).insert((g.clone(), name.clone()), new.clone());
        }
        self.scopes.push((name.clone(), new.clone(), kind));
        *name = new;
    }

    fn name(&self, n: &mut String) {
        if let Some((_, new, _)) = self.lookup(n) {
            *n = new.clone();
            let mut last = self.last.borrow_mut();
            let at = last.entry(new.clone()).or_default();
            *at = (*at).max(self.at.get());
        }
    }

    /// A borrow's declared origins name parameters, at any depth (`P<&{x} Int, …>`,
    /// `&{x} &{x} Int`; decision 656).
    fn origins(&self, t: &mut Ty) {
        match t {
            Ty::Borrow(_, inner, origs) => {
                for origin in origs.iter_mut().flatten() {
                    if let Some(root) = origin.path.first_mut() {
                        self.name(root);
                    }
                    if let Some((lo, hi)) = &mut origin.range {
                        for term in [lo, hi] {
                            if let Some(root) = term.path.first_mut() {
                                self.name(root);
                            }
                        }
                    }
                }
                self.origins(inner);
            }
            Ty::Named(_, _, args) => args.iter_mut().for_each(|a| self.origins(a)),
            _ => {}
        }
    }

    fn ty(&mut self, t: &mut Ty) {
        let mut mapped = t.map_regions(&|r| {
            self.lookup(r)
                .map_or(r.to_string(), |(_, new, _)| new.clone())
        });
        self.origins(&mut mapped);
        if let Ty::Fn(f) = &mut mapped {
            let FnTy {
                rparams: rps,
                caps,
                params: ps,
                ret,
                ..
            } = &mut **f;
            let mark = self.scopes.len();
            self.bind_all(rps.iter_mut().map(|r| (r, Bind::Other)));
            self.bind_all(caps.iter_mut().map(|c| (&mut c.name, Bind::Other)));
            self.cap_params(caps);
            for p in ps {
                self.ty(p);
            }
            self.ty(ret);
            self.scopes.truncate(mark);
        }
        *t = mapped;
    }

    fn cap_arg(&self, c: &mut CapArg) {
        match &mut c.kind {
            CapArgKind::Name(n) | CapArgKind::Region(n, _) => self.name(n),
        }
    }

    fn block(&mut self, b: &mut Block) {
        let mark = self.scopes.len();
        for s in &mut b.stmts {
            match s {
                Stmt::Let { name, ty, init, .. } => {
                    self.expr(init);
                    if let Some(t) = ty {
                        self.ty(t);
                    }
                    self.bind(name, Bind::Local);
                }
                Stmt::Expr(e) => self.expr(e),
            }
        }
        if let Some(t) = &mut b.tail {
            self.expr(t);
        }
        self.scopes.truncate(mark);
    }

    /// Binds one binding group (a parameter list): a name repeated within it is one binder.
    fn bind_all<'n>(&mut self, binders: impl IntoIterator<Item = (&'n mut String, Bind)>) {
        let start = self.scopes.len();
        for (n, k) in binders {
            match self.scopes[start..].iter().find(|(old, _, _)| old == n) {
                Some((_, new, _)) => {
                    let new = new.clone();
                    self.scopes.push((n.clone(), new.clone(), k));
                    *n = new;
                }
                None => self.bind(n, k),
            }
        }
    }

    /// `body` with `binders` bound, then unbound.
    fn scoped<'n>(
        &mut self,
        binders: impl IntoIterator<Item = (&'n mut String, Bind)>,
        body: &mut Block,
    ) {
        let mark = self.scopes.len();
        self.bind_all(binders);
        self.block(body);
        self.scopes.truncate(mark);
    }

    /// Renames label `l` to the label binder in scope spelled so, if any.
    fn label(&self, l: &mut Option<String>) {
        if let Some(l) = l
            && let Some((_, new, _)) =
                (self.scopes.iter().rev()).find(|(old, _, k)| *k == Bind::Label && old == l)
        {
            *l = new.clone();
        }
    }

    /// `e`; a closure literal opens a literal of the shadowing pass (`literal`).
    fn expr(&mut self, e: &mut Expr) {
        self.at.set(e.span.lo);
        if matches!(e.kind, ExprKind::Closure { .. }) {
            self.literal(e)
        } else {
            self.node(e)
        }
    }

    fn node(&mut self, e: &mut Expr) {
        match &mut e.kind {
            ExprKind::Unit
            | ExprKind::Int(_)
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::ByteStr(_) => {}
            ExprKind::IntLit(..)
            | ExprKind::FloatLit(..)
            | ExprKind::Uninit
            | ExprKind::Const(..)
            | ExprKind::ReflectLit { clause: None, .. } => {}
            ExprKind::Hole(_, ty) => ty.iter_mut().for_each(|(t, _)| self.ty(t)),
            ExprKind::Var(n) | ExprKind::Discard(n) | ExprKind::Forget(n) | ExprKind::Cancel(n) => {
                self.name(n)
            }
            ExprKind::StructLit(_, targs, fs) => {
                targs.iter_mut().for_each(|(t, _)| self.ty(t));
                fs.iter_mut().for_each(|f| self.expr(&mut f.value));
            }
            ExprKind::New {
                cap, targs, init, ..
            } => {
                self.cap_arg(cap);
                targs.iter_mut().for_each(|(t, _)| self.ty(t));
                init.exprs_mut().for_each(|x| self.expr(x));
            }
            ExprKind::Deref(x, caps) => {
                caps.iter_mut().for_each(|c| self.cap_arg(c));
                self.expr(x);
            }
            ExprKind::Dyn { cap, closure, .. } => {
                self.cap_arg(cap);
                self.expr(closure);
            }
            ExprKind::Field(x, _)
            | ExprKind::Borrow(_, x)
            | ExprKind::Event(x)
            | ExprKind::Abort(x) => self.expr(x),
            ExprKind::Resume(k, x) => {
                self.name(k);
                self.expr(x);
            }
            ExprKind::Assign(a, b) | ExprKind::Binary(_, a, b) => {
                self.expr(a);
                self.expr(b);
            }
            ExprKind::Call {
                callee,
                targs,
                caps,
                args,
            } => {
                // A built-in's name in call position is the built-in whatever binds it (decision 3913).
                if Builtin::from_name(callee).is_none()
                    && self
                        .lookup(callee)
                        .is_some_and(|(_, _, k)| *k == Bind::Local)
                {
                    self.name(callee);
                }
                targs.iter_mut().for_each(|(t, _)| self.ty(t));
                caps.iter_mut().for_each(|c| self.cap_arg(c));
                args.iter_mut().for_each(|a| self.expr(a));
            }
            ExprKind::ArrayLit(args) => args.iter_mut().for_each(|a| self.expr(a)),
            ExprKind::Perform { cap, args, .. } => {
                self.name(cap);
                args.iter_mut().for_each(|a| self.expr(a));
            }
            ExprKind::If(c, t, f) => {
                self.expr(c);
                self.block(t);
                self.block(f);
            }
            ExprKind::With {
                cap,
                targs,
                caps,
                args,
                body,
                ..
            } => {
                targs.iter_mut().for_each(|(t, _)| self.ty(t));
                // An unbound capability argument spelled like the new capability means it
                // (R-NoReentry diagnoses it as such).
                let own = caps.iter().position(|c| match &c.kind {
                    CapArgKind::Name(n) => *n == *cap && self.lookup(n).is_none(),
                    CapArgKind::Region(..) => false,
                });
                caps.iter_mut().for_each(|c| self.cap_arg(c));
                args.iter_mut().for_each(|a| self.expr(a));
                let mark = self.scopes.len();
                self.bind(cap, Bind::Cap);
                if let Some(i) = own {
                    caps[i].kind = CapArgKind::Name(cap.clone());
                }
                self.block(body);
                self.scopes.truncate(mark);
            }
            ExprKind::Activate { region, body } => {
                self.name(region);
                self.block(body);
            }
            ExprKind::Destroy { caps, var } => {
                caps.iter_mut().flatten().for_each(|c| self.cap_arg(c));
                self.name(var);
            }
            ExprKind::Loop(l, b) => self.scoped(l.iter_mut().map(|l| (l, Bind::Label)), b),
            ExprKind::For {
                label,
                var,
                lo,
                hi,
                body,
                ..
            } => {
                self.expr(lo);
                self.expr(hi);
                let labels = label.iter_mut().map(|l| (l, Bind::Label));
                self.scoped(labels.chain([(var, Bind::Other)]), body);
            }
            ExprKind::Block(b)
            | ExprKind::Shield(b)
            | ExprKind::Within(_, b)
            | ExprKind::Unsafe(b) => self.block(b),
            ExprKind::Par {
                cap, var, n, body, ..
            } => {
                self.name(cap);
                self.expr(n);
                self.scoped([(var, Bind::Other)], body);
            }
            ExprKind::OnAbort(x, g) => {
                self.expr(x);
                match g {
                    Guard::Block(b) => self.block(b),
                    Guard::Canonical(n, _) => self.name(n),
                }
            }
            ExprKind::Closure {
                rparams,
                caps,
                params,
                ret,
                body,
                moves,
            } => {
                // A moved name is a use of the local it moves, which keeps its name inside.
                for m in moves.iter_mut() {
                    self.name(&mut m.name);
                }
                let mark = self.scopes.len();
                self.bind_all(rparams.iter_mut().map(|r| (r, Bind::Other)));
                self.bind_all(caps.iter_mut().map(|c| (&mut c.name, Bind::Cap)));
                self.cap_params(caps);
                // Its parameters bind no region of its type (core.md R-Home clause 12).
                for p in params.iter_mut() {
                    self.ty(&mut p.ty);
                }
                self.ty(ret);
                for m in moves.iter_mut() {
                    match &mut m.guard {
                        Some(Guard::Block(b)) => self.block(b),
                        Some(Guard::Canonical(n, _)) => self.name(n),
                        None => {}
                    }
                }
                // Narrowed (decision 7747): a region literal's parameters keep their spellings.
                let values = (!rparams.is_empty())
                    .then(|| self.shadow.as_mut().and_then(|s| s.pool.as_mut()))
                    .flatten()
                    .map(|(values, _)| std::mem::take(values));
                self.bind_all(params.iter_mut().map(|p| (&mut p.name, Bind::Local)));
                if let Some(values) = values {
                    self.shadow
                        .as_mut()
                        .and_then(|s| s.pool.as_mut())
                        .expect("a literal")
                        .0 = values;
                }
                self.block(body);
                self.scopes.truncate(mark);
            }
            ExprKind::Match {
                scrutinee, arms, ..
            } => {
                self.expr(scrutinee);
                for a in arms {
                    let mark = self.scopes.len();
                    let binders = a.pats.iter_mut().flat_map(|p| &mut p.binders);
                    self.bind_all(binders.map(|(b, _)| (b, Bind::Local)));
                    self.expr(&mut a.body);
                    self.scopes.truncate(mark);
                }
            }
            ExprKind::Return(x) => {
                if let Some(x) = x {
                    self.expr(x);
                }
            }
            ExprKind::Break(l, x) => {
                self.label(l);
                if let Some(x) = x {
                    self.expr(x);
                }
            }
            ExprKind::Continue(l) => self.label(l),
            ExprKind::WithCanon {
                cap,
                targs,
                caps,
                body,
                ..
            } => {
                targs.iter_mut().for_each(|(t, _)| self.ty(t));
                caps.iter_mut().for_each(|c| self.cap_arg(c));
                self.scoped([(cap, Bind::Cap)], body);
            }
            // A field loop's binder names a type, so it keeps its spelling, as type
            // parameters do.
            ExprKind::FieldLoop { domain, body, .. }
            | ExprKind::ReflectLit {
                domain,
                clause: Some(weir::syntax::FieldClause { value: body, .. }),
            } => {
                if let LoopDomain::Variants(t, _) | LoopDomain::Fields(t, _) = domain {
                    self.ty(t);
                }
                self.block(body);
            }
            ExprKind::ReflectField(x, _) => self.expr(x),
            ExprKind::Reflect(q) => {
                if let ReflectQuery::TypeName(t, _) = q {
                    self.ty(t);
                }
            }
            ExprKind::VariantMatch {
                scrutinee,
                binder,
                then,
                otherwise,
                ..
            } => {
                self.expr(scrutinee);
                let mark = self.scopes.len();
                self.bind_all(binder.iter_mut().map(|(b, _)| (b, Bind::Local)));
                self.expr(then);
                self.scopes.truncate(mark);
                self.expr(otherwise);
            }
            ExprKind::ReflectMatch {
                scrutinee,
                binder,
                arm,
                ..
            } => {
                self.expr(scrutinee);
                let mark = self.scopes.len();
                self.bind_all(binder.iter_mut().map(|(b, _)| (b, Bind::Local)));
                self.expr(arm);
                self.scopes.truncate(mark);
            }
        }
    }

    /// The effect arguments, served regions and `inside` names of capability parameters bound
    /// already.
    fn cap_params(&mut self, caps: &mut [CapParam]) {
        for cp in caps {
            for (t, _) in &mut cp.effect_args {
                self.ty(t);
            }
            if let Some(r) = &mut cp.region {
                self.name(r);
            }
            for x in &mut cp.bound.inside {
                if let Inside::Name(n) = x {
                    self.name(n);
                }
            }
        }
    }

    fn program(&mut self, prog: &mut Program) {
        // What runs for a function names its parameters as that one does (R-Override clause 3),
        // so the two are renamed alike.
        for o in prog.canons.iter().flat_map(|c| &c.overrides) {
            let of = self.runs_for.get(&o.provided).unwrap_or(&o.provided);
            let of = of.clone();
            self.runs_for.insert(o.by.clone(), of.clone());
            self.runs_for.insert(o.provided.clone(), of);
        }
        for s in prog.structs.iter_mut().filter(|s| user(s.span)) {
            self.unit += 1;
            if let Some(d) = &mut s.drop {
                let caps = d.caps.iter_mut().map(|c| (&mut c.name, Bind::Cap));
                self.scoped(caps, &mut d.body);
            }
        }
        for f in prog.fns.iter_mut().filter(|f| user(f.span)) {
            self.unit += 1;
            let mark = self.scopes.len();
            let rps = (f.tparams.iter_mut())
                .filter(|tp| tp.bound.sort == ParamSort::Region)
                .map(|tp| (&mut tp.name, Bind::Other));
            self.bind_all(rps);
            let caps = f.caps.iter_mut().map(|c| (&mut c.name, Bind::Cap));
            let params = f.params.iter_mut().map(|p| (&mut p.name, Bind::Local));
            self.group = self.runs_for.get(&f.name).cloned();
            self.bind_all(caps.chain(params));
            self.group = None;
            for tp in &mut f.tparams {
                if let Some(ds) = &mut tp.bound.drops {
                    for (d, _) in ds {
                        self.name(d);
                    }
                }
            }
            self.cap_params(&mut f.caps);
            for p in &mut f.params {
                self.ty(&mut p.ty);
            }
            self.ty(&mut f.ret);
            // A guard's binder is no scoped name, but one naming a parameter reads as it does.
            for g in f.ensures.iter_mut().filter_map(|e| e.guard.as_mut()) {
                self.name(&mut g.binder);
            }
            let ensures = f.ensures.iter_mut().map(|e| &mut e.fact);
            for r in f.requires.iter_mut().chain(ensures) {
                for t in [&mut r.lhs, &mut r.rhs] {
                    if let Some(root) = t.path.first_mut() {
                        self.name(root);
                    }
                }
            }
            self.block(&mut f.body);
            self.scopes.truncate(mark);
        }
        for c in prog.consts.iter_mut().filter(|c| user(c.span)) {
            self.unit += 1;
            let mark = self.scopes.len();
            // The initialiser's capabilities are not written: the parser names them after the
            // root effects, so they keep their spelling.
            for cp in &c.caps {
                self.bound.push((self.unit, cp.name.clone(), Bind::Cap));
                (self.scopes).push((cp.name.clone(), cp.name.clone(), Bind::Cap));
            }
            self.ty(&mut c.ty);
            self.block(&mut c.body);
            self.scopes.truncate(mark);
        }
        for x in prog.externs.iter_mut().filter(|x| user(x.span)) {
            self.unit += 1;
            let mark = self.scopes.len();
            self.bind_all(x.params.iter_mut().map(|p| (&mut p.name, Bind::Local)));
            for p in &mut x.params {
                self.ty(&mut p.ty);
            }
            self.ty(&mut x.ret);
            if let Some(ExternLink::Pointer(p)) = &mut x.link {
                self.name(p);
            }
            if let Some(body) = &mut x.body {
                self.block(body);
            }
            self.scopes.truncate(mark);
        }
        for h in prog.handlers.iter_mut().filter(|h| user(h.span)) {
            self.unit += 1;
            let mark = self.scopes.len();
            let rps = (h.tparams.iter_mut())
                .filter(|tp| tp.bound.sort == ParamSort::Region)
                .map(|tp| (&mut tp.name, Bind::Other));
            self.bind_all(rps);
            self.bind_all(h.caps.iter_mut().map(|c| (&mut c.name, Bind::Cap)));
            for tp in &mut h.tparams {
                if let Some(ds) = &mut tp.bound.drops {
                    for (d, _) in ds {
                        self.name(d);
                    }
                }
            }
            for (t, _) in &mut h.effect_args {
                self.ty(t);
            }
            self.cap_params(&mut h.caps);
            if let Some(r) = &mut h.attrs.region_from {
                self.name(r);
            }
            // Fields are read as `self.f`: field names, not binders.
            for p in &mut h.fields {
                self.ty(&mut p.ty);
            }
            for c in &mut h.clauses {
                let inner = self.scopes.len();
                let params = c.params.iter_mut().map(|p| (&mut p.name, Bind::Local));
                let cont = c.cont.iter_mut().map(|k| (k, Bind::Local));
                self.bind_all(params.chain(cont));
                for p in &mut c.params {
                    self.ty(&mut p.ty);
                }
                self.block(&mut c.body);
                self.scopes.truncate(inner);
            }
            if let Some(b) = &mut h.finally {
                let own = h.finally_cap.iter_mut().map(|c| (c, Bind::Cap));
                self.scoped(own, b);
            }
            self.scopes.truncate(mark);
        }
    }
}

/// Decision 27: region identities, like every binding, are independent of spelling.
fn alpha_renaming_keeps_diagnostics(c: &Case) -> Result<(), String> {
    // Its report is that one capability's name hides another's; renamed apart, none is hidden.
    if c.name.ends_with("reject/R-canonical-cap-hidden.w") {
        return Ok(());
    }
    let mut renamed = load(c);
    Renamer::rename(&c.src, &mut renamed);
    same_pairs(
        c.sm(),
        "alpha-renamed",
        &c.report().diags,
        &check(&renamed).diags,
    )
}

/// Decision 7746: what a closure literal takes from outside it is its free names
/// (`check::free_names`), so a binder inside it spelled like an outer binding it never uses
/// changes nothing: the alpha-renamed program, each of whose literals' binders then takes such
/// an outer spelling (`Shadow`), reports what the case does.
fn shadowing_renaming_keeps_diagnostics(c: &Case) -> Result<(), String> {
    let mut renamed = load(c);
    let kept = Renamer::rename(&c.src, &mut renamed);
    if Renamer::shadow(&c.src, kept, &mut renamed) == 0 {
        return Ok(());
    }
    same_pairs(
        c.sm(),
        "shadowed",
        &c.report().diags,
        &check(&renamed).diags,
    )
}

// ---------------------------------------------------------------- item reordering

/// How a permutation reorders the suffix of each item list from its first item `moves` admits:
/// the user file's in a Core W program, every file's but the prelude's (which come first) in a
/// surface one.
enum Permutation {
    /// Every two items swap places.
    Reverse,
    Shuffle(common::Rng),
}

impl Permutation {
    fn apply<T>(&mut self, v: &mut [T], moves: fn(Span) -> bool, span: impl Fn(&T) -> Span) {
        let start = v.iter().position(|x| moves(span(x))).unwrap_or(v.len());
        let tail = &mut v[start..];
        match self {
            Permutation::Reverse => tail.reverse(),
            Permutation::Shuffle(rng) => {
                for i in (1..tail.len()).rev() {
                    tail.swap(i, rng.below(i + 1));
                }
            }
        }
    }
}

/// One order `order_keeps` checks a program under.
enum Order {
    /// Every item list permuted: the order every walk over the program's items visits them in,
    /// liveness's numbering of their code among them.
    Permuted(Permutation),
    /// Function `i` of `Program::fns` brought to the front, every other item in place: the
    /// first unit liveness numbers, which one draw of a shuffle rarely makes a given function.
    Front(usize),
}

impl Order {
    fn reorder(&mut self, p: &mut Program, moves: fn(Span) -> bool) {
        match self {
            Order::Front(i) => p.fns[..=*i].rotate_right(1),
            Order::Permuted(order) => {
                order.apply(&mut p.effects, moves, |x| x.span);
                order.apply(&mut p.limits, moves, |x| x.span);
                order.apply(&mut p.structs, moves, |x| x.span);
                order.apply(&mut p.enums, moves, |x| x.span);
                order.apply(&mut p.fns, moves, |x| x.span);
                order.apply(&mut p.externs, moves, |x| x.span);
                order.apply(&mut p.handlers, moves, |x| x.span);
                order.apply(&mut p.consts, moves, |x| x.span);
                order.apply(&mut p.canons, moves, |x| x.span);
                order.apply(&mut p.canon_bounds, moves, |x| x.span);
            }
        }
    }
}

/// The orders `order_keeps` checks a program under.
#[derive(Clone, Copy)]
struct Orders {
    /// The items a shuffle or the reversal moves (`Permutation::apply`).
    moves: fn(Span) -> bool,
    /// Seeded shuffles, before the reversal.
    shuffles: u64,
    /// The functions each brought to the front alone (`Order::Front`).
    front: fn(Span) -> bool,
}

/// Whether two user items share a name: the first declaration wins, so order matters there.
fn has_duplicate_items(prog: &Program) -> bool {
    let mut seen = HashSet::new();
    let items = (prog.effects.iter().map(|e| (&e.name, e.span)))
        .chain(prog.structs.iter().map(|s| (&s.name, s.span)))
        .chain(prog.enums.iter().map(|e| (&e.name, e.span)))
        .chain(
            prog.enums
                .iter()
                .flat_map(|e| e.variants.iter().map(|v| (&v.name, v.span))),
        )
        .chain(prog.fns.iter().map(|f| (&f.name, f.span)))
        .chain(prog.externs.iter().map(|x| (&x.name, x.span)))
        .chain(prog.handlers.iter().map(|h| (&h.name, h.span)))
        .chain(prog.consts.iter().map(|c| (&c.name, c.span)));
    let mut aliases = HashSet::new();
    items
        .filter(|(_, s)| user(*s))
        .any(|(n, _)| !seen.insert(n))
        || (prog.limits.iter())
            .filter(|a| user(a.span))
            .any(|a| !aliases.insert(&a.name))
}

/// Ok when `prog`, whose check is `want`, reports the same under every order of `orders`: its
/// shuffles, seeded by `name`, the reversal, and each function it names brought to the front.
/// The same is the (rule, line) set and every unit's interface (R-Bound's bounds, a handler's
/// answer and resume envelope, each summary). Where two user items share a name, or two
/// `canon`s overlap, the first declaration in the list wins and the report moves with the
/// order, so only the rule set is compared there: neither lines nor interfaces are.
fn order_keeps(
    name: &str,
    orders: Orders,
    sm: &SourceMap,
    prog: &Program,
    want: &Report,
) -> Result<(), String> {
    let want_iface = want.interfaces(prog);
    let overlap = |d: &Diag| d.rule == Rule::Canon && d.msg.contains("overlaps the one for");
    let dup = has_duplicate_items(prog) || want.diags.iter().any(overlap);
    let seed = name
        .bytes()
        .fold(0u64, |h, b| h.wrapping_mul(31).wrapping_add(b as u64));
    let shuffles = (0..orders.shuffles).map(|k| {
        let order = Order::Permuted(Permutation::Shuffle(common::Rng::new(seed ^ k)));
        (format!("permutation {k}"), order)
    });
    let reverse = (
        "the reversal".to_string(),
        Order::Permuted(Permutation::Reverse),
    );
    let fronts = (prog.fns.iter().enumerate().skip(1))
        .filter(|(_, f)| (orders.front)(f.span))
        .map(|(i, f)| (format!("`{}` first", f.name), Order::Front(i)));
    for (what, mut order) in shuffles.chain([reverse]).chain(fronts) {
        let mut p = prog.clone();
        order.reorder(&mut p, orders.moves);
        let r = check(&p);
        let (got, got_iface) = (&r.diags, r.interfaces(&p));
        if dup {
            let rules = |ds: &[Diag]| ds.iter().map(|d| d.rule).collect::<BTreeSet<_>>();
            if rules(&want.diags) != rules(got) {
                return Err(format!(
                    "{what} (duplicate items): rules {:?} -> {:?}",
                    rules(&want.diags),
                    rules(got)
                ));
            }
            continue;
        }
        same_pairs(sm, &what, &want.diags, got)?;
        if want_iface != got_iface {
            let missing: Vec<_> = want_iface
                .iter()
                .filter(|l| !got_iface.contains(l))
                .collect();
            let unexpected: Vec<_> = got_iface
                .iter()
                .filter(|l| !want_iface.contains(l))
                .collect();
            return Err(format!(
                "{what}: interfaces: missing {missing:?}, unexpected {unexpected:?}"
            ));
        }
    }
    Ok(())
}

/// Items are declarations, not statements: their order never matters (`order_keeps`), since
/// inference is a function of the program (core.md §3.7, *Rounds*).
fn item_order_keeps_diagnostics(c: &Case) -> Result<(), String> {
    let orders = Orders {
        moves: user,
        shuffles: PERMUTATIONS,
        front: user,
    };
    order_keeps(&c.name, orders, c.sm(), c.prog(), c.report())
}

/// `item_order_keeps_diagnostics` over every tests/surface accept program and every std module
/// checked as a library, loaded as `weir check` and `weir interface` load them, std's items
/// reordered with the program's and each of the program's own functions brought to the front:
/// the first function liveness numbered once lost its first loop position, so a summary hung
/// on which unit came first (decision 12170).
fn item_order_keeps_surface_interfaces(path: &Path, lib: bool) -> Result<(), String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let name = path
        .strip_prefix(root)
        .unwrap_or(path)
        .display()
        .to_string();
    let src = std::fs::read_to_string(path).expect("readable");
    let opts = weir::cli::Command::Check { explain: None }.load_options(lib);
    let an = Analysis::load(&name, &src, &weir::package::FsLoader, opts);
    let prog = (an.program()).map_err(|e| format!("elaboration: {e:?}"))?;
    // A std module's own functions are std's: fronting each costs a check apiece, about
    // 3,440 checks of the modules, so only a program's own are brought to the front.
    let front: fn(Span) -> bool = match lib {
        true => |_| false,
        false => |s| s.file == FileId::ENTRY,
    };
    let orders = Orders {
        moves: |s| s.file != FileId::Prelude,
        shuffles: SURFACE_PERMUTATIONS,
        front,
    };
    let want = an.report().expect("elaborated");
    order_keeps(&name, orders, an.sources(), prog, want)
}

/// `item_order_keeps_surface_interfaces`' programs: tests/surface/accept's, and std's modules
/// (`true`: checked as libraries), sorted.
fn surface_and_std_files() -> Vec<(PathBuf, bool)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files: Vec<(PathBuf, bool)> = Vec::new();
    let mut dirs = vec![
        (root.join("tests/surface/accept"), false),
        (root.join("std"), true),
    ];
    while let Some((dir, lib)) = dirs.pop() {
        for e in std::fs::read_dir(&dir).expect("a directory").flatten() {
            let p = e.path();
            match p.is_dir() {
                true => dirs.push((p, lib)),
                false if p.extension().is_some_and(|x| x == "weir") => files.push((p, lib)),
                false => {}
            }
        }
    }
    files.sort();
    files
}

// ---------------------------------------------------------------- dead let insertion

/// `let _wN = 0;` at the start of every user block changes nothing the checker reports.
fn dead_lets_keep_diagnostics(c: &Case) -> Result<(), String> {
    let mut p = load(c);
    let mut nodes = p.items.clone();
    let mut taken = words(&c.src);
    let mut n = 0;
    for body in walk::user_bodies_mut(&mut p) {
        walk::walk_mut(ChildMut::Block(body), &mut |node| {
            let ChildMut::Block(b) = node else { return };
            let name = loop {
                n += 1;
                let cand = format!("_w{n}");
                if taken.insert(cand.clone()) {
                    break cand;
                }
            };
            // Located at the block's `{`, so it sorts where the block starts.
            let at = Span {
                hi: b.span.lo + 1,
                ..b.span
            };
            let item = b.span.item;
            let init = Expr {
                kind: ExprKind::Int(0),
                span: at,
                id: Fresh {
                    item,
                    nodes: &mut nodes[item.index()],
                }
                .expr(),
            };
            b.stmts.insert(
                0,
                Stmt::Let {
                    name,
                    ty: None,
                    ty_span: Span::default(),
                    init,
                    span: at,
                },
            );
        });
    }
    p.items = nodes;
    same_pairs(c.sm(), "dead lets", &c.report().diags, &check(&p).diags)
}

// ---------------------------------------------------------------- position independence

/// Lines inserted at the top of the user file.
const SHIFT: u32 = 3;

/// Moving the program down by `SHIFT` lines leaves every diagnostic and interface equal (spans
/// count from their item's first token, decision 324; no message, note or interface names a
/// position, decision 322) and moves every user-file diagnostic and note by exactly that: what
/// lets an edit leave other items' results reusable.
fn shifting_lines_moves_only_positions(c: &Case) -> Result<(), String> {
    let body = c.src.strip_prefix('\u{feff}').unwrap_or(&c.src);
    let shifted = format!("{}{body}", "\n".repeat(SHIFT as usize));
    let shifted = Analysis::new(&c.name, &shifted);
    let sm = shifted.sources();
    let got = (shifted.report()).map_err(|e| format!("shifted: {}", sm.show(e)))?;
    let want = c.report();
    if want.diags != got.diags {
        return Err(format!(
            "diagnostics differ:\n{:?}\n--- shifted:\n{:?}",
            want.diags, got.diags
        ));
    }
    if want.interfaces(c.prog()) != got.interfaces(shifted.program().expect("parses")) {
        return Err("interfaces differ".into());
    }
    let spans = (want.diags.iter())
        .flat_map(|d| std::iter::once(d.span).chain(d.notes.iter().map(|n| n.span)));
    for s in spans {
        let (w, g) = (c.sm().loc(s), sm.loc(s));
        let by = if user(s) { SHIFT } else { 0 };
        if (w.line + by, w.col) != (g.line, g.col) {
            return Err(format!(
                "{s:?} at {}:{} moved to {}:{}",
                w.line, w.col, g.line, g.col
            ));
        }
    }
    Ok(())
}

// ---------------------------------------------------------------- determinism

/// The checker's hash maps never leak iteration order into what it reports.
fn checking_is_deterministic(c: &Case) -> Result<(), String> {
    let first = &c.report().diags;
    for i in 1..REPEATS {
        let again = check(c.prog()).diags;
        if again != *first {
            return Err(format!("run {i} differs:\n{first:?}\n---\n{again:?}"));
        }
    }
    Ok(())
}

// ---------------------------------------------------------------- handler substitution

/// Gives every block and expression under `b` a fresh id in `b`'s item, as if parsed after
/// everything else in it.
fn renumber(b: &mut Block, p: &mut Program) {
    let item = b.span.item;
    let mut fresh = Fresh {
        item,
        nodes: &mut p.items[item.index()],
    };
    walk::walk_mut(ChildMut::Block(b), &mut |n| match n {
        ChildMut::Expr(e) => e.id = fresh.expr(),
        ChildMut::Block(b) => b.id = fresh.block(),
    });
}

/// `prog` with a copy of handler `h`, under the fresh name `to`, installed at the `k`-th user
/// `with` only.
fn with_copied_handler(prog: &Program, k: usize, h: &HandlerDecl, to: &str) -> Program {
    let mut p = prog.clone();
    let mut h = h.clone();
    h.name = to.to_string();
    for cl in &mut h.clauses {
        renumber(&mut cl.body, &mut p);
    }
    if let Some(b) = &mut h.finally {
        renumber(b, &mut p);
    }
    p.handlers.push(h);
    let mut seen = 0;
    for body in walk::user_bodies_mut(&mut p) {
        walk::walk_mut(ChildMut::Block(body), &mut |n| {
            if let ChildMut::Expr(Expr {
                kind: ExprKind::With { handler, .. },
                ..
            }) = n
            {
                if seen == k {
                    *handler = to.to_string();
                }
                seen += 1;
            }
        });
    }
    p
}

static SUBSTITUTED: AtomicUsize = AtomicUsize::new(0);

/// Principle 5 (AGENTS invariant 6): acceptance depends on declared kinds and rows, never on
/// which handler instance is installed. A `with` installing a fresh-named copy of its handler
/// (identical declaration, so identical kinds, attrs and rows; same spans) reports the same.
/// Only a handler no other shares a name with, and no `canon` declaration names, is copied: a
/// copy of a canonical handler is not canonical, so R-Canon clause 10 neither holds its plain
/// installation to canonical nor lets its clauses take their trait capabilities as canonical
/// installations (decision 4097). Nor is a `link` or `model` handler: its declaration is its
/// effect's one linked handler or model (W-Root clause 7), so a copy is a second one, which the
/// rule rejects whichever `with` names it. Nor is the prelude's `Widest`, which the checker and
/// lowering know by its name (`prelude::is_widest`): it answers `Isa.level` with no clause
/// (W-Root clause 9), so a copy is an `Isa` handler missing that clause (decision 14237).
fn handler_substitution_keeps_diagnostics(c: &Case) -> Result<(), String> {
    let prog = c.prog();
    let want = &c.report().diags;
    let mut named: HashMap<&str, Vec<&HandlerDecl>> = HashMap::new();
    for h in &prog.handlers {
        named.entry(&h.name).or_default().push(h);
    }
    let canonical: HashSet<&str> = prog.canons.iter().map(|d| d.handler.as_str()).collect();
    let taken = words(&c.src);
    for (k, from) in with_sites(prog).enumerate() {
        let Some([h]) = named.get(from).map(Vec::as_slice) else {
            continue;
        };
        if canonical.contains(from) || h.foreign.is_some() || weir::prelude::is_widest(h) {
            continue;
        }
        let to = (0..)
            .map(|i| format!("{from}Copy{i}"))
            .find(|n| !taken.contains(n))
            .expect("a fresh name");
        let p = with_copied_handler(prog, k, h, &to);
        SUBSTITUTED.fetch_add(1, Ordering::Relaxed);
        same_pairs(
            c.sm(),
            &format!("`with` site {k} on a handler copy"),
            want,
            &check(&p).diags,
        )?;
    }
    Ok(())
}

// ---------------------------------------------------------------- body opacity

static OPAQUE: AtomicUsize = AtomicUsize::new(0);

/// A block of `tail` alone, at `span`: every node a replacement adds sits in the replaced body.
fn tail_block(tail: Expr, span: Span) -> Block {
    Block {
        stmts: Vec::new(),
        tail: Some(Box::new(tail)),
        span,
        end: span,
        id: BlockId::default(),
    }
}

fn node(kind: ExprKind, span: Span) -> Expr {
    Expr {
        kind,
        span,
        id: ExprId::default(),
    }
}

/// Whether `f` and `g` have the same capability parameters, parameters and result: what callers
/// see of a function besides its interface.
fn same_signature(f: &FnDecl, g: &FnDecl) -> bool {
    fn caps(x: &FnDecl) -> impl Iterator<Item = (&String, &String)> {
        x.caps.iter().map(|c| (&c.name, &c.effect))
    }
    fn params(x: &FnDecl) -> impl Iterator<Item = (&String, &Ty)> {
        x.params.iter().map(|p| (&p.name, &p.ty))
    }
    caps(f).eq(caps(g)) && params(f).eq(params(g)) && f.ret == g.ret
}

/// Replacement bodies for `pub` function `i` of `prog`: one that diverges (`loop { () }`), the
/// body in both branches of `if coin()`, the body inside a nested block after a `let`, and the
/// body of every other function with the same capability parameters, parameters and result.
fn replacements(prog: &Program, i: usize) -> Vec<(&'static str, Block)> {
    let f = &prog.fns[i];
    let at = f.body.span;
    let unit = || node(ExprKind::Unit, at);
    let mut out = vec![
        (
            "diverging",
            tail_block(node(ExprKind::Loop(None, tail_block(unit(), at)), at), at),
        ),
        (
            "doubled",
            tail_block(
                node(
                    ExprKind::If(
                        Box::new(node(
                            ExprKind::Call {
                                callee: "coin".into(),
                                targs: Vec::new(),
                                caps: Vec::new(),
                                args: Vec::new(),
                            },
                            at,
                        )),
                        f.body.clone(),
                        f.body.clone(),
                    ),
                    at,
                ),
                at,
            ),
        ),
    ];
    // A path that destroys the type-parameter values it was handed and then diverges: only the
    // summary's `destroys` (R-TypeBound clause 9) tells callers (Modularity E4c).
    let destroys: Vec<Stmt> = (f.params.iter())
        .filter(|p| matches!(&p.ty, Ty::Param(_)))
        .map(|p| {
            let d = ExprKind::Destroy {
                caps: None,
                var: p.name.clone(),
            };
            Stmt::Expr(node(d, at))
        })
        .collect();
    if !destroys.is_empty() {
        let mut gone = tail_block(node(ExprKind::Loop(None, tail_block(unit(), at)), at), at);
        gone.stmts = destroys;
        let coin = node(
            ExprKind::Call {
                callee: "coin".into(),
                targs: Vec::new(),
                caps: Vec::new(),
                args: Vec::new(),
            },
            at,
        );
        let choose = ExprKind::If(Box::new(coin), gone, f.body.clone());
        out.push(("destroying", tail_block(node(choose, at), at)));
    }
    let mut nested = tail_block(node(ExprKind::Block(f.body.clone()), at), at);
    nested.stmts.push(Stmt::Let {
        name: "opaque_unit".into(),
        ty: None,
        ty_span: at,
        init: unit(),
        span: at,
    });
    out.push(("nested", nested));
    for (j, g) in prog.fns.iter().enumerate() {
        if j != i && user(g.span) && same_signature(f, g) {
            out.push(("sibling", g.body.clone()));
        }
    }
    out
}

/// Principle 6 as P3 restates it (design decision 43): a caller sees a function only through its
/// printed interface. For every user `pub` function of a corpus case, each replacement body
/// (`replacements`) whose function prints the same interface (`weir interface`: bounds,
/// summary, envelopes, divergence) must leave every other item's interface and every
/// diagnostic outside the function's lines unchanged. A replacement whose interface differs is
/// skipped: that change is a visible API change (`weir interface --check`). This exercises the
/// printer's completeness: a summary fact callers read but the interface omits would let two
/// bodies print alike and check callers differently.
fn body_opacity_keeps_callers(c: &Case) -> Result<(), String> {
    let prog = c.prog();
    let want = &c.report().diags;
    let want_iface = c.report().interfaces(prog);
    for (i, f) in prog.fns.iter().enumerate() {
        if !f.public || !user(f.span) {
            continue;
        }
        let own = c.sm().loc(f.span).line..=c.sm().loc(f.body.end).line;
        let outside = |ds: &[Diag]| -> BTreeSet<(Rule, u32)> {
            rule_lines(c.sm(), ds)
                .into_iter()
                .filter(|(_, l)| !own.contains(l))
                .collect()
        };
        let item = InterfaceItem::Fn(f.name.clone());
        let want_mine = want_iface.iter().find(|x| x.item == item);
        for (what, mut body) in replacements(prog, i) {
            let mut p = prog.clone();
            renumber(&mut body, &mut p);
            p.fns[i].body = body;
            let r = check(&p);
            let (got, got_iface) = (&r.diags, r.interfaces(&p));
            if want_mine != got_iface.iter().find(|x| x.item == item) {
                continue;
            }
            OPAQUE.fetch_add(1, Ordering::Relaxed);
            if want_iface != got_iface {
                return Err(format!(
                    "`{}` {what}: another item's interface changed",
                    f.name
                ));
            }
            let (w, g) = (outside(want), outside(got));
            if w != g {
                return Err(format!(
                    "`{}` {what}: callers' diagnostics {w:?} -> {g:?}",
                    f.name
                ));
            }
        }
    }
    Ok(())
}

// ---------------------------------------------------------------- hand-instantiation (monomorphisation)

static MONOMORPHISED: AtomicUsize = AtomicUsize::new(0);

fn mangle_ty(ty: &Ty) -> String {
    match ty {
        Ty::Unit => "Unit".into(),
        Ty::Int => "Int".into(),
        Ty::Fixed(it) => it.name().to_string(),
        Ty::Float(ft) => ft.name().to_string(),
        Ty::Simd(n, l) => format!("Simd{}x{}", n.value().unwrap_or(0), mangle_ty(&l.ty())),
        Ty::Mask(n, l) => format!("Mask{}x{}", n.value().unwrap_or(0), mangle_ty(&l.ty())),
        Ty::Bool => "Bool".into(),
        Ty::Char => "char".into(),
        Ty::Str => "Str".into(),
        Ty::Never => "Never".into(),
        Ty::Error => "Err".into(),
        Ty::Waker => "Waker".into(),
        Ty::Fd => "Fd".into(),
        Ty::Group => "Group".into(),
        Ty::Mem(r) => format!("Mem_{}", r.replace('_', "U")),
        Ty::Atomic(t) => format!("Atomic_{}", mangle_ty(t)),
        Ty::Mutex(t) => format!("Mutex_{}", mangle_ty(t)),
        Ty::Array(n, t) => format!("Array{}_{}", n.value().unwrap_or(0), mangle_ty(t)),
        Ty::NewQueue => "NewQueue".into(),
        Ty::NewSlots => "NewSlots".into(),
        Ty::Param(n) => format!("P_{n}"),
        Ty::Named(n, h, args) => {
            let mut s = n.to_string();
            if !args.is_empty() {
                for a in args {
                    s.push('_');
                    s.push_str(&mangle_ty(a));
                }
            }
            if let Some(h) = h {
                s.push_str("_R_");
                s.push_str(&h.replace('_', "U"));
            }
            s
        }
        Ty::Boxed(r, t) => format!("Box_{}_{}", r.replace('_', "U"), mangle_ty(t)),
        Ty::Borrow(Mutability::Mut, t, _) => format!("Mut_{}", mangle_ty(t)),
        Ty::Borrow(Mutability::Shared, t, _) => format!("Ref_{}", mangle_ty(t)),
        Ty::RRef(r, t) => format!("RRef_{}_{}", r.replace('_', "U"), mangle_ty(t)),
        Ty::Ptr(r, t) => format!("Ptr_{}_{}", r.replace('_', "U"), mangle_ty(t)),
        Ty::Slice(t) => format!("Slice_{}", mangle_ty(t)),
        Ty::Gen(r, t) => format!("Gen_{}_{}", r.replace('_', "U"), mangle_ty(t)),
        Ty::Rc(c, r, t) => format!("{}_{}_{}", c.type_name(), r.replace('_', "U"), mangle_ty(t)),
        Ty::Cont(t, k) => format!("Cont_{}_{k}", mangle_ty(t)),
        Ty::Queue(t, k) => format!("Queue_{}_{k}", mangle_ty(t)),
        Ty::Slots(t, k) => format!("Slots_{}_{k}", mangle_ty(t)),
        Ty::Fn(f) => {
            let mut s = "Fn".to_string();
            for p in &f.params {
                s.push('_');
                s.push_str(&mangle_ty(p));
            }
            s.push_str("_Ret_");
            s.push_str(&mangle_ty(&f.ret));
            s
        }
        Ty::Dyn(r, m, h, f) => {
            let mut s = format!("Dyn_{}_{}_{h:?}", r.replace('_', "U"), m.is_mut());
            for p in &f.params {
                s.push('_');
                s.push_str(&mangle_ty(p));
            }
            s.push_str("_Ret_");
            s.push_str(&mangle_ty(&f.ret));
            s
        }
        Ty::Owner(c, _, ts) => {
            let mut s = format!("Own_{c:?}");
            for t in ts {
                s.push('_');
                s.push_str(&mangle_ty(t));
            }
            s
        }
        Ty::Answer(_) => "Ans".into(),
    }
}

fn mangle_inst(base: &str, args: &[Ty]) -> String {
    if args.is_empty() {
        return base.to_string();
    }
    let mut s = format!("{base}__M");
    for a in args {
        s.push('_');
        s.push_str(&mangle_ty(a));
    }
    s
}

/// `ty` as an instance key: the region of every pointer-like type erased to `_` and a borrow's
/// written origins erased (a named type's home, a budget's regions and a `fn` type's binders
/// kept). An origin (`&{x} Int`) names a parameter of the function writing it, which a copy
/// declared at top level cannot name, and the mangled name never spells it: `W<&{x} Int>` and
/// `W<&Int>` are one instance, `W__M_Ref_Int`, with field types `&Int` (decision 10035).
fn strip_region_identities(ty: &Ty) -> Ty {
    let strip = |t: &Ty| Box::new(strip_region_identities(t));
    match ty {
        Ty::Named(n, h, args) => Ty::Named(
            n.clone(),
            h.clone(),
            args.iter().map(strip_region_identities).collect(),
        ),
        Ty::Boxed(_, t) => Ty::Boxed("_".into(), strip(t)),
        Ty::RRef(_, t) => Ty::RRef("_".into(), strip(t)),
        Ty::Ptr(_, t) => Ty::Ptr("_".into(), strip(t)),
        Ty::Mem(_) => Ty::Mem("_".into()),
        Ty::Slice(t) => Ty::Slice(strip(t)),
        Ty::Gen(_, t) => Ty::Gen("_".into(), strip(t)),
        Ty::Rc(c, _, t) => Ty::Rc(*c, "_".into(), strip(t)),
        Ty::Borrow(m, t, _) => Ty::Borrow(*m, strip(t), None),
        Ty::Atomic(t) => Ty::Atomic(strip(t)),
        Ty::Mutex(t) => Ty::Mutex(strip(t)),
        Ty::Array(n, t) => Ty::Array(n.clone(), strip(t)),
        Ty::Cont(t, k) => Ty::Cont(strip(t), *k),
        Ty::Queue(t, k) => Ty::Queue(strip(t), *k),
        Ty::Slots(t, k) => Ty::Slots(strip(t), *k),
        Ty::Fn(f) => Ty::Fn(Box::new(FnTy {
            rparams: f.rparams.clone(),
            caps: f.caps.clone(),
            params: f.params.iter().map(strip_region_identities).collect(),
            ret: strip_region_identities(&f.ret),
            limit: f.limit.clone(),
            portable: f.portable,
        })),
        Ty::Dyn(_, m, h, f) => Ty::Dyn(
            "_".into(),
            *m,
            *h,
            Box::new(FnTy {
                rparams: f.rparams.clone(),
                caps: f.caps.clone(),
                params: f.params.iter().map(strip_region_identities).collect(),
                ret: strip_region_identities(&f.ret),
                limit: f.limit.clone(),
                portable: f.portable,
            }),
        ),
        Ty::Owner(c, _, ts) => {
            Ty::Owner(*c, None, ts.iter().map(strip_region_identities).collect())
        }
        Ty::Unit
        | Ty::Int
        | Ty::Fixed(_)
        | Ty::Float(_)
        | Ty::Simd(..)
        | Ty::Mask(..)
        | Ty::Bool
        | Ty::Char
        | Ty::Str
        | Ty::Never
        | Ty::Error
        | Ty::Param(_)
        | Ty::NewQueue
        | Ty::Waker
        | Ty::Fd
        | Ty::Group
        | Ty::NewSlots
        | Ty::Answer(_) => ty.clone(),
    }
}

/// The type arguments an expression applies: a call's, a struct literal's, a `new`'s, a `with`'s.
fn type_args(k: &ExprKind) -> &[(Ty, Span)] {
    match k {
        ExprKind::StructLit(_, targs, _)
        | ExprKind::New { targs, .. }
        | ExprKind::Call { targs, .. }
        | ExprKind::With { targs, .. }
        | ExprKind::WithCanon { targs, .. } => targs,
        ExprKind::FieldLoop { .. }
        | ExprKind::ReflectField(..)
        | ExprKind::Reflect(_)
        | ExprKind::VariantMatch { .. }
        | ExprKind::ReflectLit { .. }
        | ExprKind::ReflectMatch { .. } => &[],
        ExprKind::Unit
        | ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::ByteStr(_)
        | ExprKind::Var(_)
        | ExprKind::Field(..)
        | ExprKind::ArrayLit(_)
        | ExprKind::Borrow(..)
        | ExprKind::Deref(..)
        | ExprKind::Assign(..)
        | ExprKind::Perform { .. }
        | ExprKind::If(..)
        | ExprKind::Activate { .. }
        | ExprKind::Discard(_)
        | ExprKind::Forget(_)
        | ExprKind::Destroy { .. }
        | ExprKind::Event(_)
        | ExprKind::Loop(..)
        | ExprKind::For { .. }
        | ExprKind::Block(_)
        | ExprKind::Shield(_)
        | ExprKind::Within(..)
        | ExprKind::Unsafe(_)
        | ExprKind::OnAbort(..)
        | ExprKind::Closure { .. }
        | ExprKind::Dyn { .. }
        | ExprKind::Binary(..)
        | ExprKind::Resume(..)
        | ExprKind::Cancel(_)
        | ExprKind::Abort(_)
        | ExprKind::Par { .. }
        | ExprKind::Match { .. }
        | ExprKind::Return(_)
        | ExprKind::Break(..)
        | ExprKind::Continue(_)
        | ExprKind::IntLit(..)
        | ExprKind::FloatLit(..)
        | ExprKind::Hole(..)
        | ExprKind::Uninit
        | ExprKind::Const(..) => &[],
    }
}

/// `Throw<Str>`, the prelude's `Throw` at its default: the copy keeps it as the prelude's
/// `Throw`, declared monomorphic at `Str`, rather than an instance.
fn prelude_throw(effect: &str, args: &[Ty]) -> bool {
    effect == "Throw" && args == [Ty::Str]
}

/// What an instance is of.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Of {
    Effect,
    Struct,
    Enum,
    Handler,
    Fn,
}

/// A program's declarations by name, and each variant's enum.
struct Decls<'p> {
    structs: BTreeMap<&'p str, &'p StructDecl>,
    enums: BTreeMap<&'p str, &'p EnumDecl>,
    variants: BTreeMap<&'p str, &'p str>,
    effects: BTreeMap<&'p str, &'p EffectDecl>,
    fns: BTreeMap<&'p str, &'p FnDecl>,
    handlers: BTreeMap<&'p str, &'p HandlerDecl>,
    /// Each trait effect's bound handler (`Program::canon_bounds`), by the effect's name.
    bounds: BTreeMap<&'p str, &'p HandlerDecl>,
}

impl<'p> Decls<'p> {
    fn new(p: &'p Program) -> Self {
        let variants = (p.enums.iter()).flat_map(|e| {
            e.variants
                .iter()
                .map(|v| (v.name.as_str(), e.name.as_str()))
        });
        Decls {
            structs: p.structs.iter().map(|s| (s.name.as_str(), s)).collect(),
            enums: p.enums.iter().map(|e| (e.name.as_str(), e)).collect(),
            variants: variants.collect(),
            effects: p.effects.iter().map(|e| (e.name.as_str(), e)).collect(),
            fns: p.fns.iter().map(|f| (f.name.as_str(), f)).collect(),
            handlers: p.handlers.iter().map(|h| (h.name.as_str(), h)).collect(),
            bounds: (p.canon_bounds.iter())
                .map(|h| (h.effect.as_str(), h))
                .collect(),
        }
    }

    /// A prelude enum (`Option`, `Result`): kept generic.
    fn prelude_enum(&self, name: &str) -> bool {
        (self.enums.get(name)).is_some_and(|e| e.span.file == FileId::Prelude)
    }
}

/// The instances a hand instantiation needs, found while rewriting the program's applications.
struct Collector<'p> {
    d: Decls<'p>,
    insts: BTreeSet<(Of, String, Vec<Ty>)>,
    /// The instances recorded and not yet declared.
    q: VecDeque<(Of, String, Vec<Ty>)>,
}

/// Types of the source's locals, by name.
type Locals = BTreeMap<String, Ty>;

impl Collector<'_> {
    /// Records instance `name<args>`, queueing it the first time.
    fn need(&mut self, of: Of, name: &str, args: &[Ty]) {
        let key = (of, name.to_string(), args.to_vec());
        if self.insts.insert(key.clone()) {
            self.q.push_back(key);
        }
    }

    /// The arguments of the instances of `name` recorded so far.
    fn instances(&self, of: Of, name: &str) -> impl Iterator<Item = &[Ty]> {
        (self.insts.range((of, name.to_string(), Vec::new())..))
            .take_while(move |(o, n, _)| *o == of && n == name)
            .map(|(_, _, args)| args.as_slice())
    }

    fn inner(&mut self, t: &Ty) -> Box<Ty> {
        Box::new(self.visit_ty(t, &[]))
    }

    fn visit_ty(&mut self, ty: &Ty, sub: &[(String, Ty)]) -> Ty {
        match ty.subst_ty(sub) {
            Ty::Named(n, h, args) => {
                let args: Vec<Ty> = args.iter().map(|a| self.visit_ty(a, &[])).collect();
                if args.is_empty() || self.d.prelude_enum(&n) {
                    return Ty::Named(n, h, args);
                }
                let key: Vec<Ty> = args.iter().map(strip_region_identities).collect();
                self.need(Of::Struct, &n, &key);
                self.need(Of::Enum, &n, &key);
                Ty::Named(mangle_inst(&n, &key).into(), h, Vec::new())
            }
            Ty::Boxed(r, t) => Ty::Boxed(r, self.inner(&t)),
            Ty::Borrow(m, t, origs) => Ty::Borrow(m, self.inner(&t), origs),
            Ty::RRef(r, t) => Ty::RRef(r, self.inner(&t)),
            Ty::Ptr(r, t) => Ty::Ptr(r, self.inner(&t)),
            Ty::Slice(t) => Ty::Slice(self.inner(&t)),
            Ty::Gen(r, t) => Ty::Gen(r, self.inner(&t)),
            Ty::Rc(c, r, t) => Ty::Rc(c, r, self.inner(&t)),
            Ty::Atomic(t) => Ty::Atomic(self.inner(&t)),
            Ty::Mutex(t) => Ty::Mutex(self.inner(&t)),
            Ty::Array(n, t) => Ty::Array(n, self.inner(&t)),
            Ty::Cont(t, k) => Ty::Cont(self.inner(&t), k),
            Ty::Queue(t, k) => Ty::Queue(self.inner(&t), k),
            Ty::Slots(t, k) => Ty::Slots(self.inner(&t), k),
            Ty::Fn(mut f) => {
                f.params = f.params.iter().map(|p| self.visit_ty(p, &[])).collect();
                f.ret = self.visit_ty(&f.ret, &[]);
                Ty::Fn(f)
            }
            Ty::Dyn(r, m, h, mut f) => {
                f.params = f.params.iter().map(|p| self.visit_ty(p, &[])).collect();
                f.ret = self.visit_ty(&f.ret, &[]);
                Ty::Dyn(r, m, h, f)
            }
            Ty::Owner(c, r, ts) => {
                Ty::Owner(c, r, ts.iter().map(|t| self.visit_ty(t, &[])).collect())
            }
            leaf @ (Ty::Unit
            | Ty::Int
            | Ty::Fixed(_)
            | Ty::Float(_)
            | Ty::Simd(..)
            | Ty::Mask(..)
            | Ty::Bool
            | Ty::Char
            | Ty::Str
            | Ty::Never
            | Ty::Error
            | Ty::Param(_)
            | Ty::NewQueue
            | Ty::Waker
            | Ty::Fd
            | Ty::Group
            | Ty::Mem(_)
            | Ty::NewSlots
            | Ty::Answer(_)) => leaf,
        }
    }

    fn visit_eff(&mut self, name: &str, args: &[(Ty, Span)], sub: &[(String, Ty)]) -> String {
        let Some(decl) = self.d.effects.get(name).copied() else {
            return name.to_string();
        };
        if decl.tparams.is_empty() {
            return name.to_string();
        }
        let mut full: Vec<Ty> = args.iter().map(|(t, _)| t.subst_ty(sub)).collect();
        fill_type_defaults(&decl.tparams, &mut full);
        if prelude_throw(name, &full) {
            return name.to_string();
        }
        let key: Vec<Ty> = (full.iter())
            .map(|t| strip_region_identities(&self.visit_ty(t, &[])))
            .collect();
        self.need(Of::Effect, name, &key);
        mangle_inst(name, &key)
    }

    fn visit_cap_param(&mut self, cp: &CapParam, sub: &[(String, Ty)]) -> CapParam {
        CapParam {
            effect: self.visit_eff(&cp.effect, &cp.effect_args, sub),
            effect_args: Vec::new(),
            ..cp.clone()
        }
    }

    fn visit_param(&mut self, p: &Param, sub: &[(String, Ty)]) -> Param {
        Param {
            ty: self.visit_ty(&p.ty, sub),
            ..p.clone()
        }
    }

    /// An item's parameters `ps` visited, each bound in `locals` at its generic type.
    fn bind_params(
        &mut self,
        ps: &[Param],
        sub: &[(String, Ty)],
        locals: &mut Locals,
    ) -> Vec<Param> {
        (ps.iter())
            .map(|p| {
                locals.insert(p.name.clone(), p.ty.clone());
                self.visit_param(p, sub)
            })
            .collect()
    }

    fn visit_block(&mut self, b: &Block, sub: &[(String, Ty)], locals: &mut Locals) -> Block {
        let mut stmts = Vec::new();
        for s in &b.stmts {
            match s {
                Stmt::Let {
                    name,
                    ty,
                    ty_span,
                    init,
                    span,
                } => {
                    let new_init = self.visit_expr(init, sub, locals);
                    let new_ty = ty.as_ref().map(|t| {
                        locals.insert(name.clone(), t.subst_ty(sub));
                        self.visit_ty(t, sub)
                    });
                    if new_ty.is_none()
                        && let Some(inferred) = self.infer_expr_ty(&init.kind, sub, locals)
                    {
                        locals.insert(name.clone(), inferred);
                    }
                    stmts.push(Stmt::Let {
                        name: name.clone(),
                        ty: new_ty,
                        ty_span: *ty_span,
                        init: new_init,
                        span: *span,
                    });
                }
                Stmt::Expr(e) => stmts.push(Stmt::Expr(self.visit_expr(e, sub, locals))),
            }
        }
        let tail = (b.tail.as_ref()).map(|t| self.visit_boxed(t, sub, locals));
        Block {
            stmts,
            tail,
            span: b.span,
            end: b.end,
            id: b.id,
        }
    }

    /// The source's type of `k`, where a local, a variant, a literal or a conversion shows it.
    fn infer_expr_ty(&self, k: &ExprKind, sub: &[(String, Ty)], locals: &Locals) -> Option<Ty> {
        let erased = |t: &Ty| strip_region_identities(&t.subst_ty(sub));
        let option = |t: Ty| Ty::Named("Option".into(), None, vec![t]);
        match k {
            ExprKind::IntLit(_, Some(it)) => Some(Ty::Fixed(*it)),
            ExprKind::FloatLit(_, Some(ft)) => Some(Ty::Float(*ft)),
            ExprKind::Var(x) => {
                if let Some(t) = locals.get(x) {
                    return Some(t.clone());
                }
                let en = self.d.variants.get(x.as_str())?;
                let generic = !self.d.enums.get(en)?.tparams.is_empty();
                (!generic).then(|| Ty::Named((*en).into(), None, Vec::new()))
            }
            ExprKind::Call {
                callee,
                targs,
                args,
                ..
            } => {
                if let Some(en) = self.d.variants.get(callee.as_str()) {
                    let args = targs.iter().map(|(t, _)| erased(t)).collect();
                    return Some(Ty::Named((*en).into(), None, args));
                }
                match (Builtin::from_name(callee)?, targs.as_slice()) {
                    (Builtin::Convert(ConvertOp::TryFrom), [_, (dst, _)]) => {
                        Some(option(erased(dst)))
                    }
                    (
                        Builtin::Convert(ConvertOp::From | ConvertOp::Wrap | ConvertOp::Sat),
                        [_, (dst, _)],
                    ) => Some(erased(dst)),
                    (
                        Builtin::CheckedAdd
                        | Builtin::CheckedSub
                        | Builtin::CheckedMul
                        | Builtin::CheckedDiv
                        | Builtin::CheckedRem,
                        _,
                    ) => {
                        let a0 = args.first()?;
                        self.infer_expr_ty(&a0.kind, sub, locals).map(option)
                    }
                    // No other built-in's result type is one the copy needs.
                    _ => None,
                }
            }
            ExprKind::StructLit(n, targs, _) => {
                let args = targs.iter().map(|(t, _)| erased(t)).collect();
                Some(Ty::Named(n.as_str().into(), None, args))
            }
            ExprKind::Borrow(_, inner) | ExprKind::Deref(inner, _) => {
                self.infer_expr_ty(&inner.kind, sub, locals)
            }
            // A field read is its declared type at the receiver's instance (a glue copy's `self`
            // is the declaration over its own parameters, which `sub` instantiates). Without it
            // `let p = self.f; match p { P(l, t) => … }` kept the generic struct's name in the
            // pattern, W-Name in the copy of an accepted program (decision 7327).
            ExprKind::Field(recv, f) => {
                let Ty::Named(n, _, targs) = self.infer_expr_ty(&recv.kind, sub, locals)? else {
                    return None;
                };
                let decl = self.d.structs.get(n.as_str())?;
                let fty = &decl.fields.iter().find(|p| &p.name == f)?.ty;
                Some(erased(&fty.subst_ty(&subst_for(&decl.tparams, &targs))))
            }
            ExprKind::Activate { body, .. } | ExprKind::Block(body) => {
                (body.tail.as_ref()).and_then(|t| self.infer_expr_ty(&t.kind, sub, locals))
            }
            ExprKind::Unit
            | ExprKind::Int(_)
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::ByteStr(_)
            | ExprKind::IntLit(_, None)
            | ExprKind::FloatLit(_, None)
            | ExprKind::New { .. }
            | ExprKind::ArrayLit(_)
            | ExprKind::Assign(..)
            | ExprKind::Perform { .. }
            | ExprKind::If(..)
            | ExprKind::With { .. }
            | ExprKind::Discard(_)
            | ExprKind::Forget(_)
            | ExprKind::Destroy { .. }
            | ExprKind::Event(_)
            | ExprKind::Loop(..)
            | ExprKind::For { .. }
            | ExprKind::Shield(_)
            | ExprKind::Within(..)
            | ExprKind::Unsafe(_)
            | ExprKind::OnAbort(..)
            | ExprKind::Closure { .. }
            | ExprKind::Dyn { .. }
            | ExprKind::Binary(..)
            | ExprKind::Resume(..)
            | ExprKind::Cancel(_)
            | ExprKind::Abort(_)
            | ExprKind::Par { .. }
            | ExprKind::Match { .. }
            | ExprKind::Return(_)
            | ExprKind::Break(..)
            | ExprKind::Continue(_)
            | ExprKind::Hole(..)
            | ExprKind::Uninit
            | ExprKind::Const(..)
            | ExprKind::WithCanon { .. }
            | ExprKind::FieldLoop { .. }
            | ExprKind::ReflectField(..)
            | ExprKind::Reflect(_)
            | ExprKind::VariantMatch { .. }
            | ExprKind::ReflectLit { .. }
            | ExprKind::ReflectMatch { .. } => None,
        }
    }

    /// The pointee type of a raw pointer expression in the generic source's own types: a local
    /// `Ptr[_] T`, `ptr_offset(p, _)` of one, or a field `x.f` of a struct local `x`.
    fn raw_ptr_pointee(&self, e: &Expr, locals: &Locals) -> Option<Ty> {
        let ptr = match &e.kind {
            ExprKind::Var(x) => locals.get(x)?.clone(),
            ExprKind::Call { callee, args, .. }
                if Builtin::from_name(callee) == Some(Builtin::Raw(RawOp::PtrOffset)) =>
            {
                return self.raw_ptr_pointee(args.first()?, locals);
            }
            ExprKind::Field(recv, f) => {
                let ExprKind::Var(x) = &recv.kind else {
                    return None;
                };
                let Ty::Named(n, _, targs) = locals.get(x)? else {
                    return None;
                };
                let decl = self.d.structs.get(n.as_str())?;
                let fty = &decl.fields.iter().find(|p| &p.name == f)?.ty;
                fty.subst_ty(&subst_for(&decl.tparams, targs))
            }
            // No other expression is a pointer whose pointee the copy needs.
            _ => return None,
        };
        let Ty::Ptr(_, t) = ptr else { return None };
        Some(*t)
    }

    fn visit_boxed(&mut self, x: &Expr, sub: &[(String, Ty)], locals: &mut Locals) -> Box<Expr> {
        Box::new(self.visit_expr(x, sub, locals))
    }

    fn visit_exprs(&mut self, xs: &[Expr], sub: &[(String, Ty)], locals: &mut Locals) -> Vec<Expr> {
        xs.iter().map(|x| self.visit_expr(x, sub, locals)).collect()
    }

    fn visit_fields(
        &mut self,
        fs: &[FieldInit],
        sub: &[(String, Ty)],
        locals: &mut Locals,
    ) -> Vec<FieldInit> {
        (fs.iter())
            .map(|f| FieldInit {
                value: self.visit_expr(&f.value, sub, locals),
                ..f.clone()
            })
            .collect()
    }

    /// `targs` visited, keeping their regions: the type arguments of a built-in or of a prelude
    /// enum's variant.
    fn visit_targs(&mut self, targs: &[(Ty, Span)], sub: &[(String, Ty)]) -> Vec<(Ty, Span)> {
        (targs.iter())
            .map(|(t, s)| (self.visit_ty(t, sub), *s))
            .collect()
    }

    /// `targs` visited as an instance key.
    fn inst_args(&mut self, targs: &[(Ty, Span)], sub: &[(String, Ty)]) -> Vec<Ty> {
        (targs.iter())
            .map(|(t, _)| strip_region_identities(&self.visit_ty(t, sub)))
            .collect()
    }

    fn visit_expr(&mut self, e: &Expr, sub: &[(String, Ty)], locals: &mut Locals) -> Expr {
        let kind = match &e.kind {
            ExprKind::StructLit(n, targs, fs) => {
                let fs = self.visit_fields(fs, sub, locals);
                if targs.is_empty() {
                    ExprKind::StructLit(n.clone(), Vec::new(), fs)
                } else {
                    let args = self.inst_args(targs, sub);
                    self.need(Of::Struct, n, &args);
                    ExprKind::StructLit(mangle_inst(n, &args), Vec::new(), fs)
                }
            }
            ExprKind::New {
                cap,
                name,
                targs,
                init,
            } => {
                let init = match init {
                    NewInit::Struct(fs) => NewInit::Struct(self.visit_fields(fs, sub, locals)),
                    NewInit::Variant(args) => {
                        NewInit::Variant(args.as_ref().map(|a| self.visit_exprs(a, sub, locals)))
                    }
                    NewInit::Value(x) => NewInit::Value(Box::new(self.visit_expr(x, sub, locals))),
                };
                let variant_of = self.d.variants.get(name.as_str()).copied();
                let (name, targs) = if targs.is_empty() {
                    (name.clone(), Vec::new())
                } else {
                    match (&init, variant_of) {
                        (NewInit::Variant(_), Some(en)) if self.d.prelude_enum(en) => {
                            (name.clone(), self.visit_targs(targs, sub))
                        }
                        (NewInit::Struct(_), _) => {
                            let args = self.inst_args(targs, sub);
                            self.need(Of::Struct, name, &args);
                            (mangle_inst(name, &args), Vec::new())
                        }
                        (NewInit::Variant(_) | NewInit::Value(_), en) => {
                            let args = self.inst_args(targs, sub);
                            if let Some(en) = en {
                                self.need(Of::Enum, en, &args);
                            }
                            (mangle_inst(name, &args), Vec::new())
                        }
                    }
                };
                ExprKind::New {
                    cap: cap.clone(),
                    name,
                    targs,
                    init,
                }
            }
            ExprKind::Call {
                callee,
                targs,
                caps,
                args,
            } => {
                // `destroy_raw[caps](p)` on a pointee of type parameter `T` drops its caps, as
                // `destroy[caps] x` does for a `T` local: the generic checker matches caps only
                // against `drops` bounds, and the instance's glue resolves lexically.
                let builtin = Builtin::from_name(callee);
                let raw_param_pointee = builtin == Some(Builtin::Raw(RawOp::DestroyRaw))
                    && !sub.is_empty()
                    && args.first().is_some_and(|p| {
                        matches!(self.raw_ptr_pointee(p, locals), Some(Ty::Param(_)))
                    });
                let args = self.visit_exprs(args, sub, locals);
                let variant_of = self.d.variants.get(callee.as_str()).copied();
                let (callee, targs) = if targs.is_empty() {
                    (callee.clone(), Vec::new())
                } else if builtin.is_some() || variant_of.is_some_and(|en| self.d.prelude_enum(en))
                {
                    (callee.clone(), self.visit_targs(targs, sub))
                } else {
                    let inst_args = self.inst_args(targs, sub);
                    match variant_of {
                        Some(en) => self.need(Of::Enum, en, &inst_args),
                        None => self.need(Of::Fn, callee, &inst_args),
                    }
                    (mangle_inst(callee, &inst_args), Vec::new())
                };
                ExprKind::Call {
                    callee,
                    targs,
                    caps: match raw_param_pointee {
                        true => Vec::new(),
                        false => caps.clone(),
                    },
                    args,
                }
            }
            ExprKind::With {
                cap,
                handler,
                handler_span,
                targs,
                caps,
                args,
                body,
            } => {
                let args = self.visit_exprs(args, sub, locals);
                let body = self.visit_block(body, sub, locals);
                let handler = if targs.is_empty() {
                    handler.clone()
                } else {
                    let inst_args = self.inst_args(targs, sub);
                    self.need(Of::Handler, handler, &inst_args);
                    mangle_inst(handler, &inst_args)
                };
                ExprKind::With {
                    cap: cap.clone(),
                    handler,
                    handler_span: *handler_span,
                    targs: Vec::new(),
                    caps: caps.clone(),
                    args,
                    body,
                }
            }
            ExprKind::Match {
                mode,
                scrutinee,
                arms,
            } => {
                let mut enum_args: Option<Vec<Ty>> = None;
                if let Some(Ty::Named(en, _, targs)) =
                    self.infer_expr_ty(&scrutinee.kind, sub, locals)
                    && !targs.is_empty()
                    && !self.d.prelude_enum(&en)
                {
                    // A parameter (and a glue's `self`) is bound at its generic type
                    // (`bind_params`): `sub` instantiates it, as it does nothing to a type a `let`
                    // inferred. Without it `match p { P(l, u) => … }` on a parameter `p: P<U>`
                    // named `P__M_P_U`, W-Name in the copy of an accepted program (decision 7327).
                    let args = targs
                        .iter()
                        .map(|t| strip_region_identities(&self.visit_ty(t, sub)));
                    enum_args = Some(args.collect());
                }
                if enum_args.is_none() {
                    for p in arms.iter().flat_map(|a| &a.pats) {
                        if let Some(en) = self.d.variants.get(p.variant.as_str())
                            && !self.d.prelude_enum(en)
                            && self
                                .d
                                .enums
                                .get(en)
                                .is_some_and(|ed| !ed.tparams.is_empty())
                        {
                            let mut found = self.instances(Of::Enum, en);
                            if let (Some(args), None) = (found.next(), found.next()) {
                                enum_args = Some(args.to_vec());
                            }
                        }
                    }
                }
                let scrutinee = self.visit_boxed(scrutinee, sub, locals);
                let arms = (arms.iter())
                    .map(|a| MatchArm {
                        pats: (a.pats.iter())
                            .map(|p| VariantPat {
                                variant: match &enum_args {
                                    Some(ts) if !ts.is_empty() && p.variant != "_" => {
                                        mangle_inst(&p.variant, ts)
                                    }
                                    Some(_) | None => p.variant.clone(),
                                },
                                ..p.clone()
                            })
                            .collect(),
                        body: self.visit_expr(&a.body, sub, locals),
                        span: a.span,
                    })
                    .collect();
                ExprKind::Match {
                    mode: *mode,
                    scrutinee,
                    arms,
                }
            }
            ExprKind::Closure {
                rparams,
                caps,
                params,
                ret,
                body,
                moves,
            } => {
                let mut inner = locals.clone();
                let caps = (caps.iter())
                    .map(|c| self.visit_cap_param(c, sub))
                    .collect();
                let params = (params.iter())
                    .map(|p| {
                        inner.insert(p.name.clone(), p.ty.subst_ty(sub));
                        self.visit_param(p, sub)
                    })
                    .collect();
                let ret = self.visit_ty(ret, sub);
                let moves = (moves.iter())
                    .map(|m| Moved {
                        guard: m.guard.as_ref().map(|g| match g {
                            Guard::Block(b) => Guard::Block(self.visit_block(b, sub, &mut inner)),
                            Guard::Canonical(v, sp) => Guard::Canonical(v.clone(), *sp),
                        }),
                        ..m.clone()
                    })
                    .collect();
                let body = self.visit_block(body, sub, &mut inner);
                ExprKind::Closure {
                    rparams: rparams.clone(),
                    caps,
                    params,
                    ret,
                    body,
                    moves,
                }
            }
            ExprKind::Dyn {
                cap,
                mutability,
                holds,
                closure,
            } => ExprKind::Dyn {
                cap: cap.clone(),
                mutability: *mutability,
                holds: *holds,
                closure: Box::new(self.visit_expr(closure, sub, locals)),
            },
            ExprKind::Field(x, f) => ExprKind::Field(self.visit_boxed(x, sub, locals), f.clone()),
            ExprKind::Borrow(m, x) => ExprKind::Borrow(*m, self.visit_boxed(x, sub, locals)),
            ExprKind::Deref(x, caps) => {
                ExprKind::Deref(self.visit_boxed(x, sub, locals), caps.clone())
            }
            ExprKind::Event(x) => ExprKind::Event(self.visit_boxed(x, sub, locals)),
            ExprKind::Resume(k, x) => ExprKind::Resume(k.clone(), self.visit_boxed(x, sub, locals)),
            ExprKind::Abort(x) => ExprKind::Abort(self.visit_boxed(x, sub, locals)),
            ExprKind::Assign(a, b) => ExprKind::Assign(
                self.visit_boxed(a, sub, locals),
                self.visit_boxed(b, sub, locals),
            ),
            ExprKind::Binary(op, a, b) => ExprKind::Binary(
                *op,
                self.visit_boxed(a, sub, locals),
                self.visit_boxed(b, sub, locals),
            ),
            ExprKind::ArrayLit(es) => ExprKind::ArrayLit(self.visit_exprs(es, sub, locals)),
            ExprKind::Perform { cap, op, args } => ExprKind::Perform {
                cap: cap.clone(),
                op: op.clone(),
                args: self.visit_exprs(args, sub, locals),
            },
            ExprKind::If(c, t, f) => ExprKind::If(
                self.visit_boxed(c, sub, locals),
                self.visit_block(t, sub, locals),
                self.visit_block(f, sub, locals),
            ),
            ExprKind::Activate { region, body } => ExprKind::Activate {
                region: region.clone(),
                body: self.visit_block(body, sub, locals),
            },
            ExprKind::OnAbort(x, g) => {
                let x = self.visit_boxed(x, sub, locals);
                let g = match g {
                    Guard::Block(b) => Guard::Block(self.visit_block(b, sub, locals)),
                    Guard::Canonical(v, sp) => Guard::Canonical(v.clone(), *sp),
                };
                ExprKind::OnAbort(x, g)
            }
            ExprKind::Loop(l, b) => ExprKind::Loop(l.clone(), self.visit_block(b, sub, locals)),
            ExprKind::For {
                label,
                var,
                var_span,
                lo,
                hi,
                inclusive,
                body,
            } => ExprKind::For {
                label: label.clone(),
                var: var.clone(),
                var_span: *var_span,
                lo: self.visit_boxed(lo, sub, locals),
                hi: self.visit_boxed(hi, sub, locals),
                inclusive: *inclusive,
                body: self.visit_block(body, sub, locals),
            },
            ExprKind::Block(b) => ExprKind::Block(self.visit_block(b, sub, locals)),
            ExprKind::Shield(b) => ExprKind::Shield(self.visit_block(b, sub, locals)),
            ExprKind::Within(w, b) => ExprKind::Within(w.clone(), self.visit_block(b, sub, locals)),
            ExprKind::Unsafe(b) => ExprKind::Unsafe(self.visit_block(b, sub, locals)),
            ExprKind::Par {
                cap,
                cap_span,
                var,
                n,
                body,
            } => ExprKind::Par {
                cap: cap.clone(),
                cap_span: *cap_span,
                var: var.clone(),
                n: self.visit_boxed(n, sub, locals),
                body: self.visit_block(body, sub, locals),
            },
            ExprKind::Return(v) => {
                ExprKind::Return(v.as_ref().map(|x| self.visit_boxed(x, sub, locals)))
            }
            ExprKind::Break(l, v) => ExprKind::Break(
                l.clone(),
                v.as_ref().map(|x| self.visit_boxed(x, sub, locals)),
            ),
            ExprKind::Destroy { caps, var } => {
                let param = locals.get(var).is_some_and(|t| matches!(t, Ty::Param(_)));
                ExprKind::Destroy {
                    caps: match param && !sub.is_empty() {
                        true => None,
                        false => caps.clone(),
                    },
                    var: var.clone(),
                }
            }
            ExprKind::Hole(n, ty) => ExprKind::Hole(
                n.clone(),
                ty.as_ref().map(|(t, s)| (self.visit_ty(t, sub), *s)),
            ),
            leaf @ (ExprKind::Unit
            | ExprKind::Int(_)
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::ByteStr(_)
            | ExprKind::Var(_)
            | ExprKind::Discard(_)
            | ExprKind::Forget(_)
            | ExprKind::Cancel(_)
            | ExprKind::Continue(_)
            | ExprKind::IntLit(..)
            | ExprKind::FloatLit(..)
            | ExprKind::Uninit
            | ExprKind::Const(..)
            | ExprKind::WithCanon { .. }
            | ExprKind::FieldLoop { .. }
            | ExprKind::ReflectField(..)
            | ExprKind::Reflect(_)
            | ExprKind::VariantMatch { .. }
            | ExprKind::ReflectLit { .. }
            | ExprKind::ReflectMatch { .. }) => leaf.clone(),
        };
        Expr {
            kind,
            span: e.span,
            id: e.id,
        }
    }

    /// Declares every recorded instance in `out`, recording the instances they need in turn.
    fn declare_instances(&mut self, out: &mut Program) {
        while let Some((of, name, args)) = self.q.pop_front() {
            let inst = mangle_inst(&name, &args);
            match of {
                Of::Effect => {
                    let Some(decl) = self.d.effects.get(name.as_str()).copied() else {
                        continue;
                    };
                    let sub = subst_for(&decl.tparams, &args);
                    let ops = (decl.ops.iter())
                        .map(|o| OpDecl {
                            kind: o.kind,
                            name: o.name.clone(),
                            params: o.params.iter().map(|p| self.visit_param(p, &sub)).collect(),
                            ret: self.visit_ty(&o.ret, &sub),
                            ret_span: o.ret_span,
                            row: o.row.clone(),
                            terminates: o.terminates,
                            ensures: o.ensures.clone(),
                            span: o.span,
                        })
                        .collect();
                    // A trait effect's copy is a trait effect: its bound is the bound's copy
                    // (`copy_bound`).
                    self.copy_bound(&name, &args, out);
                    out.effects.push(EffectDecl {
                        name: inst,
                        tparams: Vec::new(),
                        parents: decl.parents.clone(),
                        ops,
                        span: decl.span,
                    });
                }
                Of::Struct => {
                    let Some(decl) = self.d.structs.get(name.as_str()).copied() else {
                        continue;
                    };
                    let sub = subst_for(&decl.tparams, &args);
                    let fields = (decl.fields.iter())
                        .map(|f| self.visit_param(f, &sub))
                        .collect();
                    let drop = decl.drop.as_ref().map(|d| {
                        let own =
                            TypeParam::types(&decl.tparams).map(|tp| Ty::Param(tp.name.clone()));
                        let own = Ty::Named(decl.name.as_str().into(), None, own.collect());
                        let mut locals = Locals::from([("self".to_string(), own)]);
                        let caps = (d.caps.iter())
                            .map(|c| self.visit_cap_param(c, &sub))
                            .collect();
                        let mut body = self.visit_block(&d.body, &sub, &mut locals);
                        renumber(&mut body, out);
                        DropDecl { caps, body }
                    });
                    let on_abort = decl.on_abort.as_ref().map(|g| {
                        self.need(Of::Fn, g, &args);
                        mangle_inst(g, &args)
                    });
                    out.structs.push(StructDecl {
                        exported: decl.exported,
                        name: inst,
                        // Reflection yields the generic declaration's name.
                        shown: Some(decl.shown_name().to_string()),
                        tparams: Vec::new(),
                        destr: decl.destr,
                        copy: decl.copy,
                        fix: decl.fix,
                        affine: decl.affine,
                        align: decl.align,
                        // Instantiated: its parameters are gone, so the assertion holds of the copy.
                        unsafe_portable: decl.unsafe_portable.as_ref().map(|_| Vec::new()),
                        invariant: decl.invariant.clone(),
                        on_abort,
                        fields,
                        drop,
                        span: decl.span,
                    });
                }
                Of::Enum => {
                    let Some(decl) = self.d.enums.get(name.as_str()).copied() else {
                        continue;
                    };
                    let sub = subst_for(&decl.tparams, &args);
                    let variants = (decl.variants.iter())
                        .map(|v| VariantDecl {
                            name: mangle_inst(&v.name, &args),
                            shown: Some(v.shown_name().to_string()),
                            fields: (v.fields.iter())
                                .map(|(t, sp)| (self.visit_ty(t, &sub), *sp))
                                .collect(),
                            names: v.names.clone(),
                            span: v.span,
                        })
                        .collect();
                    out.enums.push(EnumDecl {
                        exported: decl.exported,
                        name: inst,
                        shown: Some(decl.shown_name().to_string()),
                        tparams: Vec::new(),
                        destr: decl.destr,
                        copy: decl.copy,
                        fix: decl.fix,
                        affine: decl.affine,
                        align: decl.align,
                        variants,
                        span: decl.span,
                    });
                }
                Of::Handler => {
                    let Some(decl) = self.d.handlers.get(name.as_str()).copied() else {
                        continue;
                    };
                    let h = self.copy_handler(decl, &args, out);
                    out.handlers.push(h);
                }
                Of::Fn => {
                    let Some(decl) = self.d.fns.get(name.as_str()).copied() else {
                        continue;
                    };
                    let sub = subst_for(&decl.tparams, &args);
                    let caps = (decl.caps.iter())
                        .map(|c| self.visit_cap_param(c, &sub))
                        .collect();
                    let mut locals = Locals::new();
                    let params = self.bind_params(&decl.params, &sub, &mut locals);
                    let ret = self.visit_ty(&decl.ret, &sub);
                    let mut body = self.visit_block(&decl.body, &sub, &mut locals);
                    renumber(&mut body, out);
                    out.fns.push(FnDecl {
                        public: decl.public,
                        evaluable: decl.evaluable,
                        is_unsafe: decl.is_unsafe,
                        export: decl.export.clone(),
                        test: decl.test,
                        inline: decl.inline,
                        name: inst,
                        tparams: region_params(&decl.tparams),
                        caps,
                        params,
                        ret,
                        ret_span: decl.ret_span,
                        limit: decl.limit.clone(),
                        limit_span: decl.limit_span,
                        requires: decl.requires.clone(),
                        ensures: decl.ensures.clone(),
                        body,
                        span: decl.span,
                    });
                }
            }
        }
    }
}

impl Collector<'_> {
    /// Handler `decl`'s copy at type arguments `args`, named as its instance, its clause and
    /// `finally` nodes numbered afresh in `out`.
    fn copy_handler(&mut self, decl: &HandlerDecl, args: &[Ty], out: &mut Program) -> HandlerDecl {
        let sub = subst_for(&decl.tparams, args);
        let caps = (decl.caps.iter())
            .map(|c| self.visit_cap_param(c, &sub))
            .collect();
        let effect = self.visit_eff(&decl.effect, &decl.effect_args, &sub);
        let mut locals = Locals::new();
        let fields = self.bind_params(&decl.fields, &sub, &mut locals);
        let clauses = (decl.clauses.iter())
            .map(|cl| {
                let mut locals = locals.clone();
                let params = self.bind_params(&cl.params, &sub, &mut locals);
                let mut body = self.visit_block(&cl.body, &sub, &mut locals);
                renumber(&mut body, out);
                Clause {
                    kind: cl.kind,
                    inline: cl.inline,
                    op: cl.op.clone(),
                    params,
                    cont: cl.cont.clone(),
                    body,
                    span: cl.span,
                }
            })
            .collect();
        let finally = decl.finally.as_ref().map(|fb| {
            let mut b = self.visit_block(fb, &sub, &mut locals);
            renumber(&mut b, out);
            b
        });
        HandlerDecl {
            name: mangle_inst(&decl.name, args),
            tparams: region_params(&decl.tparams),
            caps,
            fields,
            effect,
            effect_args: Vec::new(),
            attrs: decl.attrs.clone(),
            foreign: decl.foreign,
            clauses,
            finally_cap: decl.finally_cap.clone(),
            finally,
            span: decl.span,
            open: decl.open,
        }
    }

    /// The copy of trait effect `effect`'s bound handler at `args` into `out.canon_bounds`, if
    /// `effect` is a trait effect. Its copy must stay one, since what the checker admits of a
    /// trait effect's op differs from an ordinary op's (R-HandOut clauses 5, 7): the bounds are
    /// derived at parse (`syntax::derive_canon_bounds`), and a copy built in memory is parsed by
    /// nothing, so without this an instance of a trait effect checks as an ordinary effect,
    /// which its printed source does not (decision 15520).
    fn copy_bound(&mut self, effect: &str, args: &[Ty], out: &mut Program) {
        if let Some(b) = self.d.bounds.get(effect).copied() {
            let h = self.copy_handler(b, args, out);
            out.canon_bounds.push(h);
        }
    }
}

fn has_type_params(tps: &[TypeParam]) -> bool {
    TypeParam::types(tps).next().is_some()
}

fn region_params(tps: &[TypeParam]) -> Vec<TypeParam> {
    tps.iter()
        .filter(|tp| tp.bound.sort == ParamSort::Region)
        .cloned()
        .collect()
}

/// Decision 425: a box as a type argument (`Buf<Box[_] P>`, `Option<Box[heap] P>`) has no
/// faithful copy. A struct field cannot name `_` (W-Name), and a monomorphic `Option<Box[r] P>`
/// is rejected (R-TypeBound) where the generic's undeclared `drops` bound was accepted.
fn boxed(t: &Ty) -> bool {
    match t {
        Ty::Boxed(..) => true,
        Ty::Named(_, _, ts) | Ty::Owner(_, _, ts) => ts.iter().any(boxed),
        Ty::Ptr(_, t)
        | Ty::RRef(_, t)
        | Ty::Slice(t)
        | Ty::Rc(_, _, t)
        | Ty::Gen(_, t)
        | Ty::Borrow(_, t, _)
        | Ty::Atomic(t)
        | Ty::Mutex(t)
        | Ty::Cont(t, _)
        | Ty::Queue(t, _)
        | Ty::Slots(t, _)
        | Ty::Array(_, t) => boxed(t),
        Ty::Fn(f) | Ty::Dyn(_, _, _, f) => f.params.iter().any(boxed) || boxed(&f.ret),
        Ty::Unit
        | Ty::Int
        | Ty::Fixed(_)
        | Ty::Float(_)
        | Ty::Simd(..)
        | Ty::Mask(..)
        | Ty::Bool
        | Ty::Char
        | Ty::Str
        | Ty::Never
        | Ty::Error
        | Ty::Param(_)
        | Ty::NewQueue
        | Ty::Waker
        | Ty::Fd
        | Ty::Group
        | Ty::Mem(_)
        | Ty::NewSlots
        | Ty::Answer(_) => false,
    }
}

/// Recomputes the structural kinds of the copy's monomorphic structs and enums from their
/// concrete fields (R-Kinds checks the declared ones against those), to a fixpoint: a field may
/// be of a copy whose kinds this recomputes too.
fn settle_kinds(out: &mut Program) {
    use weir::syntax::Destr;
    loop {
        let idx = weir::check::Index::new(out);
        let structs: Vec<_> = (out.structs.iter())
            .map(|s| {
                let mut d = s.destr;
                for f in &s.fields {
                    let fd = idx.destr(&f.ty);
                    if !(fd == Destr::Linear && s.destr == Destr::Destruct && s.drop.is_some()) {
                        d = d.max(fd);
                    }
                }
                let c = s.copy
                    && d == Destr::Forget
                    && s.drop.is_none()
                    && s.fields
                        .iter()
                        .all(|f| idx.is_copy_with(&f.ty, TParams::NONE));
                let fx = s.fix
                    || s.fields
                        .iter()
                        .any(|f| idx.is_fix_with(&f.ty, TParams::NONE));
                // A U3 assertion stands for the fields (decision 431).
                let af = s.affine
                    || s.unsafe_portable.is_none()
                        && s.fields
                            .iter()
                            .any(|f| !idx.portable_with(&f.ty, TParams::NONE));
                (d, c, fx, af)
            })
            .collect();
        let enums: Vec<_> = (out.enums.iter())
            .map(|e| {
                if !e.tparams.is_empty() {
                    return (e.destr, e.copy, e.fix, e.affine);
                }
                let fields = || e.variants.iter().flat_map(|v| &v.fields).map(|(t, _)| t);
                let d = fields().fold(e.destr, |d, t| d.max(idx.destr(t)));
                let c = e.copy
                    && d == Destr::Forget
                    && fields().all(|t| idx.is_copy_with(t, TParams::NONE));
                let fx = e.fix || fields().any(|t| idx.is_fix_with(t, TParams::NONE));
                let af = e.affine || fields().any(|t| !idx.portable_with(t, TParams::NONE));
                (d, c, fx, af)
            })
            .collect();
        drop(idx);
        let mut changed = false;
        for (s, k) in out.structs.iter_mut().zip(structs) {
            changed |= (s.destr, s.copy, s.fix, s.affine) != k;
            (s.destr, s.copy, s.fix, s.affine) = k;
        }
        for (e, k) in out.enums.iter_mut().zip(enums) {
            changed |= (e.destr, e.copy, e.fix, e.affine) != k;
            (e.destr, e.copy, e.fix, e.affine) = k;
        }
        if !changed {
            return;
        }
    }
}

/// Hand-instantiates every generic item of `orig` into one monomorphic copy per distinct concrete
/// instantiation used, rewriting all type/effect/fn/handler/struct/variant applications.
/// Returns `None` if `orig` uses no user generic items or instantiations.
fn hand_instantiate(orig: &Program) -> Option<Program> {
    // A `canon` installation resolves by type at instantiation; a field loop reflects the type
    // argument's declaration: neither has a hand-written monomorphic copy.
    let reflects = (walk::nodes(walk::user_bodies(orig).map(Child::Block))).any(|n| {
        matches!(
            n,
            Child::Expr(Expr {
                kind: ExprKind::WithCanon { .. } | ExprKind::FieldLoop { .. },
                ..
            })
        )
    });
    if !orig.canons.is_empty() || reflects {
        return None;
    }
    let has_user_generics = (orig.structs.iter().map(|s| (s.span, &s.tparams)))
        .chain(orig.enums.iter().map(|e| (e.span, &e.tparams)))
        .chain(orig.effects.iter().map(|e| (e.span, &e.tparams)))
        .chain(orig.fns.iter().map(|f| (f.span, &f.tparams)))
        .chain(orig.handlers.iter().map(|h| (h.span, &h.tparams)))
        .any(|(span, tps)| user(span) && has_type_params(tps));
    // A monomorphic effect cannot be region-parametric, and instance keys erase regions to `_`:
    // a handler handling an effect at its own region parameter, or a type argument naming an
    // owner or region parameter (`Wrap<Box[a] P>`), has no faithful copy.
    let names_region = |t: &Ty| {
        let mut rs = Vec::new();
        t.regions(&mut rs);
        rs.iter()
            .any(|r| !["_", "caller", "heap", "home"].contains(&r.as_str()))
    };
    let mut used_generic = has_user_generics;
    for n in walk::nodes(walk::user_bodies(orig).map(Child::Block)) {
        let Child::Expr(e) = n else { continue };
        let targs = type_args(&e.kind);
        let builtin = matches!(&e.kind, ExprKind::Call { callee, .. } if Builtin::from_name(callee).is_some());
        if targs.is_empty() || builtin {
            continue;
        }
        if targs.iter().any(|(t, _)| names_region(t) || boxed(t)) {
            return None;
        }
        used_generic = true;
    }
    if !used_generic {
        return None;
    }
    let fn_caps = orig.fns.iter().filter(|f| user(f.span)).map(|f| &f.caps);
    let caps = fn_caps.chain(
        orig.handlers
            .iter()
            .filter(|h| user(h.span))
            .map(|h| &h.caps),
    );
    let cap_args = caps.flatten().flat_map(|c| &c.effect_args);
    let handler_args = orig.handlers.iter().flat_map(|h| &h.effect_args);
    if cap_args
        .chain(handler_args)
        .any(|(t, _)| names_region(t) || boxed(t))
    {
        return None;
    }

    let mut col = Collector {
        d: Decls::new(orig),
        insts: BTreeSet::new(),
        q: VecDeque::new(),
    };
    let mut out = Program {
        uses: orig.uses.clone(),
        std_files: orig.std_files.clone(),
        implicit_files: orig.implicit_files.clone(),
        packages: orig.packages.clone(),
        effects: Vec::new(),
        limits: orig.limits.clone(),
        structs: Vec::new(),
        enums: Vec::new(),
        handlers: Vec::new(),
        fns: Vec::new(),
        externs: Vec::new(),
        consts: Vec::new(),
        canons: Vec::new(),
        canon_bounds: Vec::new(),
        const_refs: Vec::new(),
        items: orig.items.clone(),
        interfaces: orig.interfaces.clone(),
        unsafes: orig.unsafes.clone(),
        unsafe_panics: Vec::new(),
        absent: orig.absent.clone(),
        unreached: orig.unreached.clone(),
    };

    for e in &orig.effects {
        if e.name == "Throw" {
            // `prelude_throw`: monomorphic at its default.
            let mut e = e.clone();
            e.tparams.clear();
            for p in e.ops.iter_mut().flat_map(|op| &mut op.params) {
                p.ty = Ty::Str;
            }
            out.effects.push(e);
        } else if !has_type_params(&e.tparams) {
            // A monomorphic effect's op may still name a generic type (`op poke(x: &N<Int>)`):
            // its signature names the instance's copy, as a function's does.
            let mut e = e.clone();
            for op in &mut e.ops {
                op.params = op.params.iter().map(|p| col.visit_param(p, &[])).collect();
                op.ret = col.visit_ty(&op.ret, &[]);
            }
            col.copy_bound(&e.name, &[], &mut out);
            out.effects.push(e);
        }
    }
    for s in orig.structs.iter().filter(|s| !has_type_params(&s.tparams)) {
        let mut s = s.clone();
        for f in &mut s.fields {
            f.ty = col.visit_ty(&f.ty, &[]);
        }
        if let Some(d) = &mut s.drop {
            d.caps = d.caps.iter().map(|c| col.visit_cap_param(c, &[])).collect();
            d.body = col.visit_block(&d.body, &[], &mut Locals::new());
        }
        out.structs.push(s);
    }
    for e in &orig.enums {
        let mut e = e.clone();
        if !col.d.prelude_enum(&e.name) {
            if has_type_params(&e.tparams) {
                continue;
            }
            for (t, _) in e.variants.iter_mut().flat_map(|v| &mut v.fields) {
                *t = col.visit_ty(t, &[]);
            }
        }
        out.enums.push(e);
    }
    for h in orig
        .handlers
        .iter()
        .filter(|h| !has_type_params(&h.tparams))
    {
        let mut h = h.clone();
        h.caps = h.caps.iter().map(|c| col.visit_cap_param(c, &[])).collect();
        h.effect = col.visit_eff(&h.effect, &h.effect_args, &[]);
        h.effect_args.clear();
        let mut locals = Locals::new();
        h.fields = col.bind_params(&h.fields, &[], &mut locals);
        for cl in &mut h.clauses {
            let mut locals = locals.clone();
            cl.params = col.bind_params(&cl.params, &[], &mut locals);
            cl.body = col.visit_block(&cl.body, &[], &mut locals);
        }
        if let Some(fb) = &mut h.finally {
            *fb = col.visit_block(fb, &[], &mut locals);
        }
        out.handlers.push(h);
    }
    for f in orig.fns.iter().filter(|f| !has_type_params(&f.tparams)) {
        let mut f = f.clone();
        f.caps = f.caps.iter().map(|c| col.visit_cap_param(c, &[])).collect();
        let mut locals = Locals::new();
        f.params = col.bind_params(&f.params, &[], &mut locals);
        f.ret = col.visit_ty(&f.ret, &[]);
        f.body = col.visit_block(&f.body, &[], &mut locals);
        out.fns.push(f);
    }
    for x in &orig.externs {
        let mut x = x.clone();
        let mut locals = Locals::new();
        x.params = col.bind_params(&x.params, &[], &mut locals);
        x.ret = col.visit_ty(&x.ret, &[]);
        x.body = (x.body.as_ref()).map(|b| col.visit_block(b, &[], &mut locals));
        out.externs.push(x);
    }
    for c in &orig.consts {
        let mut c = c.clone();
        c.ty = col.visit_ty(&c.ty, &[]);
        c.body = col.visit_block(&c.body, &[], &mut Locals::new());
        out.consts.push(c);
    }

    // A user generic item no application instantiated is instantiated once, at its defaults (the
    // arguments before each substituted into it) or `Int`, so that every generic item of the
    // program is exercised by a monomorphic copy.
    let generics = (orig
        .effects
        .iter()
        .map(|e| (Of::Effect, &e.name, &e.tparams, e.span)))
    .chain(
        orig.structs
            .iter()
            .map(|s| (Of::Struct, &s.name, &s.tparams, s.span)),
    )
    .chain(
        orig.enums
            .iter()
            .map(|e| (Of::Enum, &e.name, &e.tparams, e.span)),
    )
    .chain(
        orig.handlers
            .iter()
            .map(|h| (Of::Handler, &h.name, &h.tparams, h.span)),
    )
    .chain(
        orig.fns
            .iter()
            .map(|f| (Of::Fn, &f.name, &f.tparams, f.span)),
    );
    for (of, name, tps, span) in generics {
        if user(span) && has_type_params(tps) && col.instances(of, name).next().is_none() {
            let mut sub: Vec<(&str, Ty)> = Vec::new();
            for tp in TypeParam::types(tps) {
                let t = tp
                    .default
                    .as_ref()
                    .map_or(Ty::Int, |(d, _)| d.subst_ty(&sub));
                sub.push((&tp.name, t));
            }
            let args: Vec<Ty> = sub.into_iter().map(|(_, t)| t).collect();
            col.need(of, name, &args);
        }
    }
    col.declare_instances(&mut out);
    // A homed type argument keeps the home it was written at (`&N<N<Int>>`: the inner `N<Int>`
    // at `_`), and a field of a type parameter's type holds it there; a monomorphic copy would
    // write that region in a field, which W-Name allows only as `home` or `heap`.
    let field_region = |t: &Ty| {
        let mut rs = Vec::new();
        t.regions(&mut rs);
        rs.iter().any(|r| r != "home" && r != "heap")
    };
    let fields = (out
        .structs
        .iter()
        .flat_map(|s| s.fields.iter().map(|f| &f.ty)))
    .chain(
        (out.enums.iter()).flat_map(|e| e.variants.iter().flat_map(|v| &v.fields).map(|(t, _)| t)),
    );
    if fields.into_iter().any(field_region) {
        return None;
    }
    settle_kinds(&mut out);
    // The copies' names are their own, so what is derived from the items is derived again.
    weir::syntax::derive_tables(&mut out);
    Some(out)
}

/// Hand-instantiates single-region-parameter items (`fn f<r: region>`, `handler H<r: region>`)
/// into ambient-region items (`r` replaced by `_`), exercising region-parameter substitution.
fn hand_instantiate_regions(orig: &Program) -> Option<Program> {
    fn subst_block_region(b: &mut Block, rp: &str, to: &str) {
        walk::walk_mut(ChildMut::Block(b), &mut |n| match n {
            ChildMut::Block(blk) => {
                for s in &mut blk.stmts {
                    if let Stmt::Let { ty: Some(t), .. } = s {
                        *t = t.subst_region(rp, to);
                    }
                }
            }
            ChildMut::Expr(e) => match &mut e.kind {
                ExprKind::Closure {
                    rparams,
                    caps,
                    params,
                    ret,
                    body,
                    moves: _,
                } => {
                    // A closure binder spelled `rp` shadows it: rename the binder first, so
                    // the substitution cannot capture it (decision 240).
                    let to = if rparams.iter().any(|r| r == rp) {
                        let fresh = format!("{rp}_inner");
                        for r in rparams.iter_mut().filter(|r| *r == rp) {
                            *r = fresh.clone();
                        }
                        subst_block_region(body, rp, &fresh);
                        fresh
                    } else {
                        to.to_string()
                    };
                    for c in caps {
                        if c.region.as_deref() == Some(rp) {
                            c.region = (to != "_").then(|| to.clone());
                        }
                        for (t, _) in &mut c.effect_args {
                            *t = t.subst_region(rp, &to);
                        }
                    }
                    for p in params {
                        p.ty = p.ty.subst_region(rp, &to);
                    }
                    *ret = ret.subst_region(rp, &to);
                }
                ExprKind::StructLit(_, targs, _)
                | ExprKind::New { targs, .. }
                | ExprKind::Call { targs, .. }
                | ExprKind::With { targs, .. }
                | ExprKind::WithCanon { targs, .. } => {
                    for (t, _) in targs {
                        *t = t.subst_region(rp, to);
                    }
                }
                ExprKind::FieldLoop {
                    domain: LoopDomain::Variants(t, _) | LoopDomain::Fields(t, _),
                    ..
                }
                | ExprKind::ReflectLit {
                    domain: LoopDomain::Variants(t, _) | LoopDomain::Fields(t, _),
                    ..
                }
                | ExprKind::Reflect(ReflectQuery::TypeName(t, _)) => {
                    *t = t.subst_region(rp, to);
                }
                ExprKind::Hole(_, ty) => {
                    if let Some((t, _)) = ty {
                        *t = t.subst_region(rp, to);
                    }
                }
                ExprKind::Unit
                | ExprKind::Int(_)
                | ExprKind::Bool(_)
                | ExprKind::Char(_)
                | ExprKind::Str(_)
                | ExprKind::ByteStr(_)
                | ExprKind::Var(_)
                | ExprKind::Field(..)
                | ExprKind::ArrayLit(_)
                | ExprKind::Borrow(..)
                | ExprKind::Deref(..)
                | ExprKind::Assign(..)
                | ExprKind::Perform { .. }
                | ExprKind::If(..)
                | ExprKind::Activate { .. }
                | ExprKind::Discard(_)
                | ExprKind::Forget(_)
                | ExprKind::Destroy { .. }
                | ExprKind::Event(_)
                | ExprKind::Loop(..)
                | ExprKind::For { .. }
                | ExprKind::Block(_)
                | ExprKind::Shield(_)
                | ExprKind::Within(..)
                | ExprKind::Unsafe(_)
                | ExprKind::OnAbort(..)
                | ExprKind::Binary(..)
                | ExprKind::Resume(..)
                | ExprKind::Cancel(_)
                | ExprKind::Abort(_)
                | ExprKind::Par { .. }
                | ExprKind::Match { .. }
                | ExprKind::Return(_)
                | ExprKind::Break(..)
                | ExprKind::Continue(_)
                | ExprKind::IntLit(..)
                | ExprKind::FloatLit(..)
                | ExprKind::Uninit
                | ExprKind::Const(..)
                | ExprKind::FieldLoop { .. }
                | ExprKind::ReflectField(..)
                | ExprKind::Reflect(_)
                | ExprKind::VariantMatch { .. }
                | ExprKind::ReflectLit { .. }
                | ExprKind::ReflectMatch { .. }
                | ExprKind::Dyn { .. } => {}
            },
        });
    }
    // `r` becomes `_` only where nothing else fixes `_`: a capability serving the ambient region
    // would tie `r` to its region at every call. A function's parameter only its result names
    // takes the call's expected region, which `_` never does (decision 10800): it stays.
    let can_replace = |tps: &[TypeParam], caps: &[CapParam], params: &[Param], ret: Option<&Ty>| {
        if !(tps.len() == 1 && tps[0].bound.sort == ParamSort::Region) {
            return false;
        }
        if (caps.iter())
            .any(|c| c.region.is_none() && ["Alloc", "Free"].contains(&c.effect.as_str()))
        {
            return false;
        }
        let mut rs = Vec::new();
        for p in params {
            p.ty.regions(&mut rs);
        }
        for (t, _) in caps.iter().flat_map(|c| &c.effect_args) {
            t.regions(&mut rs);
        }
        let rp = &tps[0].name;
        let fixed = rs.contains(rp) || caps.iter().any(|c| c.region.as_ref() == Some(rp));
        if ret.is_some() && !fixed {
            return false;
        }
        if let Some(r) = ret {
            r.regions(&mut rs);
        }
        !rs.iter().any(|x| x == "_" || x == "caller")
    };
    let has_rparams = orig
        .fns
        .iter()
        .any(|f| user(f.span) && can_replace(&f.tparams, &f.caps, &f.params, Some(&f.ret)))
        || orig
            .handlers
            .iter()
            .any(|h| user(h.span) && can_replace(&h.tparams, &h.caps, &h.fields, None));
    if !has_rparams {
        return None;
    }
    // The region parameter `rp` of capability parameters `caps` becomes the ambient region; a
    // capability's effect arguments name the region too (decision 265).
    let ambient_caps = |caps: &mut [CapParam], rp: &str| {
        for c in caps {
            if c.region.as_deref() == Some(rp) {
                c.region = None;
            }
            for (t, _) in &mut c.effect_args {
                *t = t.subst_region(rp, "_");
            }
        }
    };
    let mut out = orig.clone();
    // What runs for a function serves a caller's argument in any region, so it keeps the region
    // parameter it has for it (R-Override clause 3).
    let runs: HashSet<&str> = (orig.canons.iter().flat_map(|c| &c.overrides))
        .map(|o| o.by.as_str())
        .collect();
    let free = |f: &&mut FnDecl| user(f.span) && !runs.contains(f.name.as_str());
    for f in out.fns.iter_mut().filter(free) {
        if !can_replace(&f.tparams, &f.caps, &f.params, Some(&f.ret)) {
            continue;
        }
        let rp = f.tparams.remove(0).name;
        ambient_caps(&mut f.caps, &rp);
        for p in &mut f.params {
            p.ty = p.ty.subst_region(&rp, "_");
        }
        f.ret = f.ret.subst_region(&rp, "_");
        subst_block_region(&mut f.body, &rp, "_");
    }
    for h in out.handlers.iter_mut().filter(|h| user(h.span)) {
        if !can_replace(&h.tparams, &h.caps, &h.fields, None) {
            continue;
        }
        let rp = h.tparams.remove(0).name;
        ambient_caps(&mut h.caps, &rp);
        for f in &mut h.fields {
            f.ty = f.ty.subst_region(&rp, "_");
        }
        for (t, _) in &mut h.effect_args {
            *t = t.subst_region(&rp, "_");
        }
        for cl in &mut h.clauses {
            for p in &mut cl.params {
                p.ty = p.ty.subst_region(&rp, "_");
            }
            subst_block_region(&mut cl.body, &rp, "_");
        }
        if let Some(fb) = &mut h.finally {
            subst_block_region(fb, &rp, "_");
        }
    }
    Some(out)
}

/// Both hand instantiations of `prog`, accepted, are accepted. An instance may leave unused a
/// capability its generic signature needed (a type parameter's `drops {…}`, R-UnusedCap), so
/// one rejected only by R-UnusedCap is judged with the rule's fix applied.
fn instantiations_keep_verdict(prog: &Program) -> Result<(), String> {
    let copies = [
        ("monomorphised", hand_instantiate(prog)),
        ("region-instantiated", hand_instantiate_regions(prog)),
    ];
    for (what, copy) in copies {
        let Some(copy) = copy else { continue };
        MONOMORPHISED.fetch_add(1, Ordering::Relaxed);
        let mut src = weir::print::program(&copy);
        let mut rules: Vec<Rule> = check(&copy).diags.iter().map(|d| d.rule).collect();
        if !rules.is_empty() && rules.iter().all(|r| *r == Rule::UnusedCap) {
            src = common::unused::drop_unused_caps(src);
            rules = match Analysis::new("instance.w", &src).report() {
                Ok(r) => r.diags.iter().map(|d| d.rule).collect(),
                Err(e) => {
                    return Err(format!(
                        "{what} program, unused capabilities dropped, fails: {e:?}:\n{src}"
                    ));
                }
            };
        }
        if !rules.is_empty() {
            return Err(format!("{what} program rejected: {rules:?}:\n{src}"));
        }
    }
    Ok(())
}

/// Substitution lemma as an executable oracle (design §13, WP4a): for every accepted corpus case
/// and generated program that uses generic items, replacing each generic item by one monomorphic
/// copy per distinct instantiation used keeps it accepted.
fn hand_instantiation_keeps_accepted_verdict(c: &Case) -> Result<(), String> {
    // An op that takes a `T` may store nothing in it, so the calls between store nothing (R-Store
    // clause 17 charges the clause that does); in a copy the op takes the `Mutex` itself, and each
    // handler on the way may.
    if c.name
        .ends_with("accept/A-store-clause-behind-type-param.w")
    {
        return Ok(());
    }
    // A `T` answered is no borrow of what the argument points to; the `&Int` a copy writes there
    // is elided, so of every argument (R-Loan clause 2), and the caller's writes end it.
    if c.name
        .ends_with("accept/A-escape-read-out-of-a-type-parameter.w")
    {
        return Ok(());
    }
    match c.report().diags.is_empty() {
        true => instantiations_keep_verdict(c.prog()),
        false => Ok(()),
    }
}

/// `hand_instantiation_keeps_accepted_verdict` over a generated program.
fn hand_instantiation_keeps_accepted_verdict_generated(g: &Generated) -> Result<(), String> {
    g.accepted().map_or(Ok(()), instantiations_keep_verdict)
}

/// Seed 34 of round r9800, reduced: a result type writes the type argument with an origin
/// (`Wr<&{x} Int>`) and the literal returned without (`Wr<&Int>`). The instance key kept the
/// origin while the mangled name dropped it, so the copy declared `Wr__M_Ref_Int` twice, W-Name
/// (decision 10035).
fn hand_instantiation_one_instance_per_origin_erased_argument() -> Result<(), String> {
    let src = "struct Wr<T>: destruct { r: T }\n\
        fn put(x: &Int) -> Wr<&{x} Int> {\n\
            Wr<&Int> { r: x }\n\
        }\n\
        fn main() -> Int {\n\
            { let z = 1; let b = put(&z); destroy b };\n\
            0\n\
        }\n";
    let an = Analysis::new("pinned.w", src);
    let report = an.report().expect("parsed");
    assert!(
        report.diags.is_empty(),
        "original rejected: {:?}",
        report.diags
    );
    let prog = an.program().expect("checked");
    let copy = hand_instantiate(prog).expect("a generic program is copied");
    let wr: Vec<&str> = (copy.structs.iter().map(|s| s.name.as_str()))
        .filter(|n| n.starts_with("Wr"))
        .collect();
    assert_eq!(wr, ["Wr__M_Ref_Int"]);
    instantiations_keep_verdict(prog)
}

/// The monomorphised copy of each `.w` program in `$WEIR_MONO_DIR`, written beside it as
/// `<name>.mono` (none when `hand_instantiate` makes none), accepted or not: the instance matrix
/// (spikes/r7100-index-walks/instances.py) sets each program's verdict against its copy's.
fn hand_instantiate_files(dir: &Path) {
    for e in std::fs::read_dir(dir).expect("a directory").flatten() {
        let p = e.path();
        if p.extension().is_none_or(|x| x != "w") {
            continue;
        }
        let src = std::fs::read_to_string(&p).expect("a program");
        let an = Analysis::new("generated.w", &src);
        if let Ok(prog) = an.program()
            && let Some(copy) = hand_instantiate(prog)
        {
            std::fs::write(p.with_extension("mono"), weir::print::program(&copy)).expect("written");
        }
    }
}

// ---------------------------------------------------------------- annotating inferred types

/// Whether `t` can be written where it was inferred: no answer type, error, `!`, unbound
/// `queue()`/`slots()` value, callback type (a `let` binds a closure literal), region identity
/// renamed apart from its spelling (`a#2`), or an allocator clause's own instance region
/// (`Mem[self]`), which no source names.
fn writable(t: &Ty) -> bool {
    let mut rs = Vec::new();
    t.regions(&mut rs);
    if rs.iter().any(|r| r.contains('#') || r == "self") {
        return false;
    }
    match t {
        Ty::Never | Ty::Error | Ty::NewQueue | Ty::NewSlots | Ty::Answer(_) | Ty::Fn(_) => false,
        Ty::Named(_, _, args) => args.iter().all(writable),
        Ty::Boxed(_, t)
        | Ty::RRef(_, t)
        | Ty::Ptr(_, t)
        | Ty::Slice(t)
        | Ty::Gen(_, t)
        | Ty::Rc(_, _, t)
        | Ty::Borrow(_, t, _)
        | Ty::Cont(t, _)
        | Ty::Queue(t, _)
        | Ty::Atomic(t)
        | Ty::Mutex(t)
        | Ty::Slots(t, _) => writable(t),
        Ty::Owner(_, _, ts) => ts.iter().all(writable),
        _ => true,
    }
}

/// An accepted program stays accepted when every unannotated `let x = e` of the user's code is
/// written `let x: T = e`, `T` the type the check inferred for it: a written type is never
/// stricter than the inferred one (Expressiveness F9 of design review 2, decision
/// 642). How many `let`s were annotated is returned.
fn annotated_keeps_accepted(an: &Analysis) -> Result<usize, String> {
    let Some(idx) = an.accepted() else {
        return Ok(0);
    };
    let prog = idx.program();
    let lets = || {
        walk::user_bodies(prog)
            .flat_map(|b| walk::nodes([Child::Block(b)]))
            .filter_map(|node| match node {
                Child::Block(b) => Some(b),
                _ => None,
            })
            .flat_map(|b| &b.stmts)
            .filter_map(|s| match s {
                Stmt::Let { init, .. } => idx.let_ty(init),
                _ => None,
            })
    };
    // A region name the program also renders renamed apart (`b#2`) is ambiguous written.
    let shadowed: HashSet<String> = lets()
        .flat_map(|t| {
            let s = t.to_string();
            (s.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '#')))
                .filter_map(|w| w.split_once('#').map(|(b, _)| b.to_string()))
                .collect::<Vec<_>>()
        })
        .collect();
    let clear = |t: &Ty| {
        let s = t.to_string();
        writable(t)
            && !(s.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')))
                .any(|w| shadowed.contains(w))
    };
    let mut p = prog.clone();
    let mut n = 0;
    for body in walk::user_bodies_mut(&mut p) {
        walk::walk_mut(ChildMut::Block(body), &mut |node| {
            let ChildMut::Block(b) = node else { return };
            for s in &mut b.stmts {
                if let Stmt::Let {
                    ty: ty @ None,
                    ty_span,
                    init,
                    ..
                } = s
                    && let Some(t) = idx.let_ty(init).filter(|t| clear(t))
                {
                    *ty = Some(t.clone());
                    *ty_span = init.span;
                    n += 1;
                }
            }
        });
    }
    let mut got = check(&p).diags;
    // A closure reaches a region by a handle it captured, where the region's name is not in scope:
    // such a type cannot be written there.
    let unnamed = |d: &weir::check::Diag| {
        d.rule == Rule::Name && d.msg.ends_with("` is not a region in scope")
    };
    if !got.is_empty() && got.iter().all(unnamed) {
        for body in walk::user_bodies_mut(&mut p) {
            walk::walk_mut(ChildMut::Block(body), &mut |node| {
                let ChildMut::Block(b) = node else { return };
                for s in &mut b.stmts {
                    if let Stmt::Let { ty, ty_span, .. } = s
                        && ty.is_some()
                        && got.iter().any(|d| d.span == *ty_span)
                    {
                        *ty = None;
                        n -= 1;
                    }
                }
            });
        }
        got = check(&p).diags;
    }
    match got.is_empty() {
        true => Ok(n),
        false => Err(format!(
            "annotating {n} inferred `let` types rejects it: {}",
            (got.iter().map(|d| an.sources().show(d).to_string()))
                .collect::<Vec<_>>()
                .join("; ")
        )),
    }
}

/// `let`s [`annotating_inferred_let_types_keeps_verdict`] annotated, over both corpora.
static ANNOTATED: AtomicUsize = AtomicUsize::new(0);

/// [`annotated_keeps_accepted`] over the surface corpus, the surface examples and the Core W
/// corpus. The surface elaborator writes most `let` types itself, so most annotated `let`s
/// are the Core W corpus's.
fn annotating_inferred_let_types_keeps_verdict(c: &Case) -> Result<(), String> {
    let n = annotated_keeps_accepted(c.an())?;
    ANNOTATED.fetch_add(n, Ordering::Relaxed);
    Ok(())
}

/// `annotating_inferred_let_types_keeps_verdict` over a surface program.
fn annotating_inferred_let_types_keeps_verdict_surface(f: &Path) -> Result<(), String> {
    let name = f.to_string_lossy();
    let src = std::fs::read_to_string(f).expect("read surface case");
    let n = annotated_keeps_accepted(&Analysis::new(&name, &src))?;
    ANNOTATED.fetch_add(n, Ordering::Relaxed);
    Ok(())
}

/// The surface programs `annotating_inferred_let_types_keeps_verdict` annotates: tests/surface/
/// accept's and the surface examples.
fn annotated_files() -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = common::case_files_ext(&root.join("tests/surface"), "accept", "weir");
    files.extend(common::surface_example_files());
    files
}

// ---------------------------------------------------------------- inline hints

/// Functions and clauses `inline_hints_change_nothing_but_themselves` hinted, each once a form.
static HINTED: AtomicUsize = AtomicUsize::new(0);

/// How many tests/surface accept programs `inline_hints_change_nothing_but_themselves` runs
/// over, a sample `HINT_SEED` draws: four analyses each, sized to the property's CPU budget in
/// the gate.
const HINT_PROGRAMS: usize = 400;
const HINT_SEED: u64 = 14390;

/// `HINT_PROGRAMS` of tests/surface/accept's programs, drawn by `HINT_SEED`.
fn hinted_files() -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = common::case_files_ext(&root.join("tests/surface"), "accept", "weir");
    files.sort();
    let mut rng = common::Rng::new(HINT_SEED);
    for i in 0..files.len() {
        let j = i + rng.below(files.len() - i);
        files.swap(i, j);
    }
    files.truncate(HINT_PROGRAMS);
    files
}

/// Where surface program `src` takes an inline hint it lacks (surface.md §3): the first byte of
/// each top-level function but a built-in (`main` and a test included), each method of an `impl`
/// but a built-in, each provided method of a trait and each clause of a handler.
fn hint_sites(src: &str) -> Vec<usize> {
    use weir::surface::read::ast::ItemAttr;
    use weir::surface::read::cst::{Node, SyntaxKind as K};
    let (root, errors) = weir::surface::read::parse::parse(FileId::ENTRY, src);
    if !errors.is_empty() {
        return Vec::new();
    }
    let takes = |n: &Node| {
        ![ItemAttr::Builtin, ItemAttr::Inline, ItemAttr::Cold]
            .iter()
            .any(|&a| n.has_attr(src, a))
    };
    let mut at = Vec::new();
    for item in root.child_nodes() {
        let members = match item.kind {
            K::Fn => {
                if takes(item) {
                    at.push(item.lo as usize);
                }
                continue;
            }
            K::Impl | K::Trait => K::ImplMethod,
            K::Handler => K::Clause,
            _ => continue,
        };
        at.extend(
            (item.child_nodes_of(members))
                .filter(|m| takes(m))
                .map(|m| m.lo as usize),
        );
    }
    at
}

/// The elaborated Core W and the (rule, line) set `weir check` reports, warnings included.
fn hint_view(name: &str, src: &str) -> (Option<String>, BTreeSet<(&'static str, u32)>) {
    let an = Analysis::new_surface(name, src, &weir::package::FsLoader);
    let core = an.program().ok().map(weir::print::program);
    let pairs = (weir::diagnostics::collect(&an, weir::diagnostics::Scope::Check).iter())
        .map(|d| (d.code.name(), d.primary.line))
        .collect();
    (core, pairs)
}

/// Design decision 95: an inline hint is native code's alone. Every function and clause of a
/// surface accept program that takes one, hinted `#[inline]`, then `#[inline(always)]`, then
/// `#[inline(never)]` (each before its first token, so no line moves), elaborates to the
/// program's Core W with a hint line before each of them (and each row instance of a hinted
/// generic), nothing else changed, and gets the same verdict and (rule, line) set.
fn inline_hints_change_nothing_but_themselves(f: &Path) -> Result<(), String> {
    let name = f.to_string_lossy();
    let src = std::fs::read_to_string(f).expect("read surface case");
    let sites = hint_sites(&src);
    if sites.is_empty() {
        return Ok(());
    }
    let (core, pairs) = hint_view(&name, &src);
    let core = core.ok_or("an accept program elaborates")?;
    for form in ["inline", "inline(always)", "inline(never)"] {
        let mut hinted = src.clone();
        for &at in sites.iter().rev() {
            hinted.insert_str(at, &format!("#[{form}] "));
        }
        let (got, got_pairs) = hint_view(&name, &hinted);
        let got = got.ok_or_else(|| format!("`#[{form}]` everywhere: does not elaborate"))?;
        if got_pairs != pairs {
            return Err(format!(
                "`#[{form}]` everywhere reports {got_pairs:?}, unhinted {pairs:?}"
            ));
        }
        // The program's own hints of the form, written before, aside.
        let line = format!("#[{form}]");
        let split = |c: &str| -> (usize, Vec<String>) {
            let (marks, rest): (Vec<&str>, Vec<&str>) = c.lines().partition(|l| l.trim() == line);
            (marks.len(), rest.into_iter().map(str::to_string).collect())
        };
        let ((had, want), (_, rest)) = (split(&core), split(&got));
        // Each site marks its own unit, and a generic function's row instances (`f__row_k`,
        // `rows::instantiate`) are copies of it, its hint included: every `fn f__row_k` of a
        // marked `fn f` is marked too. A row instance of a handler (its trait impl's) copies
        // its clauses' marks under the clauses' own names, so the marks on no function's row
        // instance are at least one a site.
        let (marked, fns) = marked_units(&got, &line);
        let own = marked.iter().filter(|u| !u.contains("__row_")).count();
        if own < had_units(&core, &line) + sites.len() {
            return Err(format!(
                "`#[{form}]` on {} functions and clauses marks {} units of the Core W (beside {had} written):\n{got}",
                sites.len(),
                own.saturating_sub(had_units(&core, &line)),
            ));
        }
        let m = &marked;
        let unmarked_copy = (marked.iter())
            .filter(|u| !u.contains("__row_"))
            .flat_map(|u| {
                let copy = format!("{u}__row_");
                (fns.iter()).filter(move |f| f.starts_with(&copy) && !m.contains(f))
            })
            .next();
        if let Some(f) = unmarked_copy {
            return Err(format!(
                "`#[{form}]` everywhere leaves the row instance `{f}` of a hinted function unmarked:\n{got}"
            ));
        }
        if rest != want {
            return Err(format!(
                "`#[{form}]` everywhere elaborates to other Core W:\n{got}\nunhinted:\n{core}"
            ));
        }
    }
    HINTED.fetch_add(sites.len(), Ordering::Relaxed);
    Ok(())
}

/// The name a printed Core W declaration line declares: a function's after `fn`, a clause's
/// op; `None` for any other line.
fn unit_name(decl: &str) -> Option<String> {
    let t = decl.trim_start();
    let t = t.strip_prefix("pub ").unwrap_or(t);
    let t = t.strip_prefix("const ").unwrap_or(t);
    let t = t.strip_prefix("export \"C\" ").unwrap_or(t);
    let rest = t
        .strip_prefix("fn ")
        .or_else(|| t.split_once(' ').map(|(_, r)| r))?;
    let name: String = rest
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_')
        .collect();
    (!name.is_empty()).then_some(name)
}

/// The units of printed Core W `core` a `mark` line stands before, each once a mark (a function
/// by its name, a clause by its op's, indented), and the name of every top-level function.
fn marked_units(core: &str, mark: &str) -> (Vec<String>, Vec<String>) {
    let lines: Vec<&str> = core.lines().collect();
    let mut marked = Vec::new();
    for (i, l) in lines.iter().enumerate() {
        if l.trim() == mark
            && let Some(name) = lines.get(i + 1).and_then(|d| unit_name(d))
        {
            let indent = &l[..l.len() - l.trim_start().len()];
            marked.push(format!("{indent}{name}"));
        }
    }
    let fns = (lines.iter())
        .filter(|l| !l.starts_with(' ') && (l.contains("fn ")))
        .filter_map(|l| {
            let t = l.strip_prefix("pub ").unwrap_or(l);
            let t = t.strip_prefix("const ").unwrap_or(t);
            let t = t.strip_prefix("export \"C\" ").unwrap_or(t);
            t.starts_with("fn ").then(|| unit_name(t)).flatten()
        })
        .collect();
    (marked, fns)
}

/// How many units of printed Core W `core` carry `mark` but no row instance.
fn had_units(core: &str, mark: &str) -> usize {
    let (marked, _) = marked_units(core, mark);
    marked.iter().filter(|u| !u.contains("__row_")).count()
}

// ---------------------------------------------------------------- bound monotonicity

static WIDENED: AtomicUsize = AtomicUsize::new(0);

/// The ground atoms a bound's `ground` component lists (W-Name clause 8).
const GROUND_ATOMS: [&str; 7] = [
    "heap", "block", "io", "halt", "thread", "diverge", "foreign",
];

/// One step up the bound lattice, taken by every bound a program writes at once.
#[derive(Clone, Debug)]
enum Step {
    /// The effect is added to every `names only` set and dropped from every `names except` one.
    Effect(String),
    /// Every `names only` and `names except` becomes `names any`.
    Any,
    /// The atom is added to every `ground` set and dropped from every `ground except` one.
    Atom(&'static str),
}

/// `src` with every bound it writes (a `bound` item, a `with`, a `within`, an envelope) taken one
/// `step` up, or `None` when the step changes none. Every bound moves by the same step, so a
/// bound within another stays within it: the handing code's own bound (R-BoundSupply clause 4,
/// R-Residual clause 3) and a callback's envelope are what callers hold, and widened alone they
/// would withdraw what their callers relied on.
fn widen(src: &str, step: &Step) -> Option<String> {
    let mut out = String::with_capacity(src.len() + 16);
    let mut rest = src;
    let mut changed = false;
    loop {
        let found = [
            "names only {",
            "names except {",
            "ground except {",
            "ground {",
        ]
        .iter()
        .filter_map(|h| rest.find(h).map(|i| (i, *h)))
        .min_by_key(|(i, h)| (*i, std::cmp::Reverse(h.len())));
        let Some((at, head)) = found else {
            out.push_str(rest);
            break;
        };
        let open = at + head.len();
        let Some(len) = rest[open..].find('}') else {
            out.push_str(rest);
            break;
        };
        let mut list: Vec<String> = (rest[open..open + len].split(','))
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
            .collect();
        out.push_str(&rest[..at]);
        let names = head.starts_with("names");
        let except = head.contains("except");
        let elem = match (step, names) {
            (Step::Effect(e), true) => Some(e.as_str()),
            (Step::Atom(a), false) => Some(*a),
            _ => None,
        };
        let new = match (step, elem) {
            (Step::Any, _) if names => Some("names any".to_string()),
            (_, Some(e)) => {
                let has = list.iter().any(|x| x == e);
                match (except, has) {
                    (false, false) => list.push(e.to_string()),
                    (true, true) => list.retain(|x| x != e),
                    _ => {}
                }
                (except == has).then(|| match (except, list.is_empty() && names) {
                    (true, true) => "names any".to_string(),
                    _ => format!("{} {{{}}}", head.trim_end_matches(" {"), list.join(", ")),
                })
            }
            _ => None,
        };
        changed |= new.is_some();
        out.push_str(new.as_deref().unwrap_or(&rest[at..open + len + 1]));
        rest = &rest[open + len + 1..];
    }
    changed.then_some(out)
}

/// The effects `prog` names: its own declarations, every capability parameter's, and every one
/// its bounds list.
fn named_effects(prog: &Program, src: &str) -> BTreeSet<String> {
    let mut out: BTreeSet<String> = (prog.effects.iter())
        .filter(|e| user(e.span))
        .map(|e| e.name.clone())
        .collect();
    let fns = prog
        .fns
        .iter()
        .filter(|f| user(f.span))
        .flat_map(|f| &f.caps);
    let handlers = (prog.handlers.iter())
        .filter(|h| user(h.span))
        .flat_map(|h| &h.caps);
    out.extend(fns.chain(handlers).map(|c| c.effect.clone()));
    for head in ["names only {", "names except {"] {
        for (i, _) in src.match_indices(head) {
            let list = &src[i + head.len()..];
            let end = list.find('}').unwrap_or(0);
            out.extend(
                (list[..end].split(','))
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .map(String::from),
            );
        }
    }
    out
}

/// Every step up from the bounds `src` writes over the effects `prog` names. Not `diverge`
/// where a `terminal` clause may run: its restriction (R-Conform clause 6) is no bound a program
/// writes, so it stays, and a function bounded by one admitting `diverge` no longer has its
/// callers hold what it hands such a clause (A-terminal-callback-handed-owner-bounded-row).
fn steps(prog: &Program, src: &str) -> Vec<Step> {
    let mut out: Vec<Step> = named_effects(prog, src)
        .into_iter()
        .map(Step::Effect)
        .collect();
    out.push(Step::Any);
    let terminal = src.contains("terminal ");
    out.extend(
        (GROUND_ATOMS.into_iter())
            .filter(|a| !(terminal && *a == "diverge"))
            .map(Step::Atom),
    );
    out
}

/// `src` with the prelude's `realtime` bound written as a bound item of its own, which a step
/// moves with the rest; `src` as it is where it names none.
fn own_realtime(src: &str) -> String {
    const NAME: &str = "realtime";
    let word = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || c == '_');
    let mut out = String::with_capacity(src.len() + 64);
    let mut rest = src;
    let mut named = false;
    while let Some(i) = rest.find(NAME) {
        let before = rest[..i].chars().next_back();
        let after = rest[i + NAME.len()..].chars().next();
        out.push_str(&rest[..i]);
        match word(before) || word(after) {
            true => out.push_str(NAME),
            false => {
                out.push_str("realtime_own");
                named = true;
            }
        }
        rest = &rest[i + NAME.len()..];
    }
    out.push_str(rest);
    match named {
        true => out + "\nlimit realtime_own = ground {halt} edges {A};\n",
        false => out,
    }
}

/// Whether `src` checks with no diagnostic.
fn accepted(name: &str, src: &str) -> Result<bool, String> {
    let an = Analysis::new(name, src);
    (an.report())
        .map(|r| r.diags.is_empty())
        .map_err(|e| format!("{}", an.sources().show(e)))
}

/// The law over one accepted program: each step up keeps it accepted.
fn widening_keeps_accepted(name: &str, prog: &Program, src: &str) -> Result<(), String> {
    let src = &own_realtime(src);
    if !accepted(name, src)? {
        return Err(format!(
            "written with its own `realtime`, it is refused:\n{src}"
        ));
    }
    for step in steps(prog, src) {
        let Some(wide) = widen(src, &step) else {
            continue;
        };
        WIDENED.fetch_add(1, Ordering::Relaxed);
        if !accepted(name, &wide)? {
            let an = Analysis::new(name, &wide);
            let got = rule_lines(an.sources(), &an.report().expect("parsed").diags);
            return Err(format!("{step:?} refuses it: {got:?}\n{wide}"));
        }
    }
    Ok(())
}

/// What every program of the bound families declares (round r11349's review hunts of
/// R-BoundSupply, spikes/r11349-boundsupply/review2_gen.py).
const FAMILY_HEAD: &str = r#"extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
struct Wf<T>: destruct { c: T }
struct Wr<T>: destruct { a: &Arena, t: T }
struct Wo<T>: destruct { a: Arena, t: T }
struct Wp<T>: destruct { a: &Pool[Q], t: T }
effect Eat<S> { tail op eat(x: S) -> Unit row {} terminates; }
handler HE<V> for Eat<V> { tail eat(x: V) { destroy x } }
canon<V> Eat<V> = HE<V>;
effect Kt<S> { tail op put(x: S) -> Unit; }
handler HG<V> for Kt<V> { tail put(x: V) { destroy x } }
effect Kc { tail op go() -> Unit; }
effect Kd { tail op gd() -> Unit; }
effect Kcd : Kc + Kd {}
"#;

/// A user `Alloc` over the root's, whose `alloc` and `free` clauses call an extern with no row
/// (`foreign`) or not, by `pokes` (alloc, free).
fn backing_handler((alloc, free): (bool, bool)) -> String {
    let p = |b: bool| if b { "poke(1); " } else { "" };
    format!(
        "handler Bk[up: Alloc] for Alloc region up {{ tail alloc(l: Layout) {{ {}up.alloc(l) }} tail free(m: Mem[_]) {{ {}up.free(m) }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}",
        p(alloc),
        p(free)
    )
}

/// A family S parameter shape: its declared type, the argument, the body before and after the
/// use, the binder used, and the type a use of the whole parameter names.
type Shape = (
    &'static str,
    &'static str,
    &'static str,
    &'static str,
    &'static str,
    Option<&'static str>,
);

/// A family's name and its program at a bound item's text.
type Family = (String, Box<dyn Fn(&str) -> String + Sync>);

/// Family S: an arena over `Bk` reaches a callee bounded by `B` at a type parameter, in a
/// declared parameter type (`shape`, a `Shape`), destroyed there (`usage`), directly or through a
/// generic, bounded generic or concrete forwarder (`route`).
fn family_s(shape: usize, usage: &str, route: &str, pokes: bool, bound: &str) -> String {
    let shapes: [Shape; 13] = [
        ("T", "a", "", "x", "", None),
        (
            "Option<T>",
            "Some<Arena>(a)",
            "match x { Some(e) => { ",
            "e",
            " }, None => { () } }",
            None,
        ),
        (
            "Option<T>",
            "Some<Arena>(a)",
            "",
            "x",
            "",
            Some("Option<T>"),
        ),
        (
            "Wf<T>",
            "Wf<Arena> { c: a }",
            "match x { Wf(e) => { ",
            "e",
            " } }",
            None,
        ),
        ("Wf<T>", "Wf<Arena> { c: a }", "", "x", "", Some("Wf<T>")),
        (
            "Wr<T>",
            "Wr<Arena> { a: &a0, t: a }",
            "match x { Wr(b, e) => { ",
            "e",
            " } }",
            None,
        ),
        (
            "Wo<T>",
            "Wo<Arena> { a: a0, t: a }",
            "match x { Wo(b, e) => { ",
            "e",
            "; keep(b) } }",
            None,
        ),
        (
            "Wo<T>",
            "Wo<Arena> { a: a0, t: a }",
            "",
            "x",
            "",
            Some("Wo<T>"),
        ),
        (
            "Wo<T>",
            "Wo<Arena> { a: a0, t: a }",
            "match x { Wo(b, e) => { ",
            "e",
            "; forget b } }",
            None,
        ),
        (
            "Wp<T>",
            "Wp<Arena> { a: &p0, t: a }",
            "match x { Wp(b, e) => { ",
            "e",
            " } }",
            None,
        ),
        (
            "&mut T",
            "&mut a",
            "{ let o = replace(x, y); ",
            "o",
            " }",
            None,
        ),
        (
            "&mut Wo<T>",
            "&mut w",
            "{ let o = replace(&mut x.t, y); ",
            "o",
            " }",
            None,
        ),
        (
            "&mut Wr<T>",
            "&mut w",
            "{ let o = replace(&mut x.t, y); ",
            "o",
            " }",
            None,
        ),
    ];
    let (pty, val, pre, var, post, whole) = shapes[shape];
    let mut items = vec![
        backing_handler((pokes, pokes)),
        bound.to_string(),
        "fn keep(b: Arena) -> Unit { () }".to_string(),
    ];
    let body = match (usage, whole) {
        ("destroy", Some(_)) => "destroy x".to_string(),
        ("destroy", None) => format!("{pre}destroy {var}{post}"),
        ("canon", Some(t)) => format!("with hh = canon Eat<{t}> {{ hh.eat(x) }}"),
        ("canon", None) => format!("{pre}with hh = canon Eat<T> {{ hh.eat({var}) }}{post}"),
        ("hput", Some(t)) => format!("with hh = HG<{t}> {{ hh.put(x) }}"),
        ("hput", None) => format!("{pre}with hh = HG<T> {{ hh.put({var}) }}{post}"),
        (f, Some(t)) => format!("{f}<{t}>(x)"),
        (f, None) => format!("{pre}{f}<T>({var}){post}"),
    };
    match usage {
        "geat" => items.push("fn geat<T>(q: T) -> Unit { destroy q }".into()),
        "brt" => items.push("fn brt<T>(q: T) -> Unit within B { destroy q }".into()),
        _ => {}
    }
    let tb = if usage == "canon" { ": canon(Eat)" } else { "" };
    let byref = pty.starts_with("&mut");
    let (ex, ta) = match byref {
        true => (", y: T", "Option<Arena>"),
        false => ("", "Arena"),
    };
    items.push(format!(
        "fn rt<T{tb}>(x: {pty}{ex}) -> Unit within B {{ {body} }}"
    ));
    let (yarg, ypass) = match byref {
        true => (", Some<Arena>(arena[al]())", ", y"),
        false => ("", ""),
    };
    let call = match route {
        "direct" => format!("rt<{ta}>(v{yarg})"),
        "cfwd" => {
            let conc = pty.replace('T', ta);
            let y = if byref {
                format!(", y: {ta}")
            } else {
                String::new()
            };
            items.push(format!(
                "fn mk(x: {conc}{y}) -> Unit {{ rt<{ta}>(x{ypass}) }}"
            ));
            format!("mk(v{yarg})")
        }
        _ => {
            let b = if route == "gfwdB" { " within B" } else { "" };
            items.push(format!(
                "fn mk<T{tb}>(x: {pty}{ex}) -> Unit{b} {{ rt<T>(x{ypass}) }}"
            ));
            format!("mk<{ta}>(v{yarg})")
        }
    };
    let mut setup = "let p0 = pool[al](); let a0 = arena[al](); let a = arena[bk](); with a { let z = alloc_ref(a, Q { x: 1 }); () };".to_string();
    let tail = match shape {
        11 => {
            setup += " let w = Wo<Option<Arena>> { a: a0, t: Some<Arena>(a) }; let v = &mut w;";
            " destroy w;"
        }
        12 => {
            setup += " let w = Wr<Option<Arena>> { a: &a0, t: Some<Arena>(a) }; let v = &mut w;";
            " destroy w;"
        }
        10 => {
            setup += " let oa = Some<Arena>(a); let v = &mut oa;";
            " destroy oa;"
        }
        _ => {
            setup += &format!(" let v = {val};");
            ""
        }
    };
    format!(
        "{FAMILY_HEAD}{}\nfn main[al: Alloc]() -> Int {{ with bk = Bk[al] {{ {setup} {call};{tail} destroy p0; 1 }} }}\n",
        items.join("\n")
    )
}

/// Family P: a capability supplied for a capability parameter of another (narrower or including)
/// effect of a callee bounded by `B`, by scenario, the backing's and `Hcd`'s clauses calling the
/// extern by `pokes` (alloc or `go`, free or `gd`).
fn family_p(scen: &str, pokes: (bool, bool), bound: &str) -> String {
    let p = |b: bool, n: u8| {
        if b {
            format!("poke({n}); ")
        } else {
            String::new()
        }
    };
    let hcd = format!(
        "handler Hcd for Kcd {{ tail go() {{ {}() }} tail gd() {{ {}() }} }}",
        p(pokes.0, 1),
        p(pokes.1, 2)
    );
    let mk = "let q = new[bk] Q { x: 1 };";
    let rtf = "fn rt[f: Free](q: Box[_] Q) -> Unit within B { destroy[f] q }";
    let (items, body): (Vec<String>, String) = match scen {
        "al_f" => (vec![rtf.into()], "let q = new[al] Q { x: 1 }; rt[al](q)".into()),
        "bk_f" => (vec![rtf.into()], format!("{mk} rt[bk](q)")),
        "bk_a" => (
            vec!["fn rt[a: Alloc]() -> Unit within B { let z = new[a] Q { x: 2 }; destroy[a] z }".into()],
            "rt[bk]()".into(),
        ),
        "bk_af" => (
            vec!["fn rt[a: Alloc, f: Free](q: Box[_] Q) -> Unit within B { let z = new[a] Q { x: 2 }; destroy[a] z; destroy[f] q }".into()],
            format!("{mk} rt[al, bk](q)"),
        ),
        "hcd_c" => (
            vec!["fn rt[k: Kc]() -> Unit within B { k.go() }".into()],
            "with h = Hcd { rt[h]() }".into(),
        ),
        "hcd_cd" => (
            vec!["fn rt[k: Kc, d: Kd]() -> Unit within B { k.go(); d.gd() }".into()],
            "with h = Hcd { rt[h, h]() }".into(),
        ),
        "fwd2" | "fwd2B" => {
            let b = if scen == "fwd2B" { " within B" } else { "" };
            (
                vec![
                    "fn m1[a: Alloc](q: Box[_] Q) -> Unit { m2[a](q) }".into(),
                    format!("fn m2[f: Free](q: Box[_] Q) -> Unit{b} {{ rt[f](q) }}"),
                    rtf.into(),
                ],
                format!("{mk} m1[bk](q)"),
            )
        }
        "afwd" => (
            vec!["fn m1[a: Alloc](q: Box[_] Q) -> Unit { rt[a](q) }".into(), rtf.into()],
            format!("{mk} m1[bk](q)"),
        ),
        "cbcap" => (
            vec!["fn rt[f: Free](g: fn[f2: Free](Box[_] Q) -> Unit, q: Box[_] Q) -> Unit within B { g[f](q) }".into()],
            format!("{mk} let q2 = new[bk] Q {{ x: 3 }}; rt[bk](fn[f2: Free] |p: Box[_] Q| -> Unit {{ destroy[f2] p }}, q); destroy[bk] q2"),
        ),
        "cbenv" => (
            vec!["fn run[a: Alloc](g: fn[f: Free](Box[_] Q) -> Unit within B, q: Box[_] Q) -> Unit { g[a](q) }".into()],
            format!("{mk} run[bk](fn[f: Free] |p: Box[_] Q| -> Unit {{ destroy[f] p }}, q)"),
        ),
        "hcap" | "hcapw" => {
            let mut items = vec![
                "effect Kx { tail op kill(q: Box[heap] Q) -> Unit; }".into(),
                "handler Hf[f: Free[heap]] for Kx { tail kill(q: Box[heap] Q) { destroy[f] q } }".into(),
            ];
            let body = match scen {
                "hcap" => {
                    items.push("fn rt[k: Kx](q: Box[heap] Q) -> Unit within B { k.kill(q) }".into());
                    format!("{mk} with k = Hf[bk] {{ rt[k](q) }}")
                }
                _ => format!("{mk} with k = Hf[bk] {{ within B {{ k.kill(q) }} }}"),
            };
            (items, body)
        }
        "dynp" => (
            Vec::new(),
            format!("{mk} let d = dyn[al] fn[f: Free] |p: Box[heap] Q| -> Unit {{ destroy[f] p }}; within B {{ d[bk](q) }}; destroy[al] d"),
        ),
        _ => (
            vec!["fn fr[f: Free](q: Box[_] Q) -> Unit { destroy[f] q }".into()],
            format!("{mk} within B {{ fr[bk](q) }}"),
        ),
    };
    let bound = match scen {
        "hcap" | "hcapw" => bound.replace("Kc", "Kx"),
        _ => bound.to_string(),
    };
    let items = items.join("\n");
    match scen {
        "hcd_c" | "hcd_cd" => {
            format!("{FAMILY_HEAD}{hcd}\n{bound}\n{items}\nfn main() -> Int {{ {body}; 1 }}\n")
        }
        _ => format!(
            "{FAMILY_HEAD}{}\n{hcd}\n{bound}\n{items}\nfn main[al: Alloc]() -> Int {{ with bk = Bk[al] {{ {body}; 1 }} }}\n",
            backing_handler(pokes)
        ),
    }
}

/// A bound of the families' lattice: its names (`None`, any) and its ground atoms.
type Point = (Option<&'static [&'static str]>, &'static [&'static str]);

/// Whether `a` admits no more than `b`.
fn below((na, ga): Point, (nb, gb): Point) -> bool {
    let names = match (na, nb) {
        (_, None) => true,
        (None, Some(_)) => false,
        (Some(a), Some(b)) => a.iter().all(|x| b.contains(x)),
    };
    names && ga.iter().all(|x| gb.contains(x))
}

fn bound_item((names, ground): Point) -> String {
    let names = match names {
        None => "names any".to_string(),
        Some(ns) => format!("names only {{{}}}", ns.join(", ")),
    };
    format!("limit B = {names} ground {{{}}};", ground.join(", "))
}

const GROUNDS: [&[&str]; 3] = [
    &["halt"],
    &["heap", "block", "halt", "diverge"],
    &["heap", "block", "halt", "diverge", "foreign"],
];

/// The lattice points over `names`, each with every ground of `GROUNDS`.
fn lattice(names: &[Option<&'static [&'static str]>]) -> Vec<Point> {
    (names.iter())
        .flat_map(|n| GROUNDS.iter().map(move |g| (*n, *g)))
        .collect()
}

/// The law over one family: its program at each lattice point (`make`), and no point accepted
/// below one refused.
fn family_monotone(name: &str, points: &[Point], make: &dyn Fn(&str) -> String) -> Vec<String> {
    let verdicts: Vec<(Point, Result<bool, String>)> = (points.iter())
        .map(|&b| (b, common::guarded(|| accepted(name, &make(&bound_item(b))))))
        .collect();
    let mut out = Vec::new();
    for (a, va) in &verdicts {
        for (b, vb) in &verdicts {
            if let (Ok(true), Ok(false)) = (va, vb)
                && below(*a, *b)
            {
                out.push(format!(
                    "{name}: accepted under `{}`, refused under `{}`",
                    bound_item(*a),
                    bound_item(*b)
                ));
            }
        }
    }
    out.extend((verdicts.into_iter()).filter_map(|(b, v)| {
        v.err()
            .map(|e| format!("{name} at `{}`: {e}", bound_item(b)))
    }));
    out
}

/// R-Residual, R-BoundSupply: acceptance is monotone in the bound. A program accepted is
/// accepted when every bound it writes admits strictly more by one step (`widen`): an effect it
/// names, `names any`, or a ground atom. Over every accepted corpus case and generated program
/// that writes a bound, and over two families whose verdicts are compared at every point of a
/// lattice (round r11349's review hunts of R-BoundSupply: an owner reaching a bounded callee at
/// a type parameter of a parameter type that may also see one, decisions 11383 and 11387; a
/// capability supplied for a parameter of another effect, decision 11384).
fn widening_a_bound_keeps_acceptance(c: &Case) -> Result<(), String> {
    let bounded = c.src.contains("names ") || c.src.contains("ground ");
    match bounded && c.report().diags.is_empty() {
        true => widening_keeps_accepted(&c.name, c.prog(), &c.src),
        false => Ok(()),
    }
}

/// `widening_a_bound_keeps_acceptance` over a generated program.
fn widening_a_bound_keeps_acceptance_generated(g: &Generated) -> Result<(), String> {
    let bounded = g.src.contains("names ") || g.src.contains("ground ");
    match g.accepted().filter(|_| bounded) {
        Some(prog) => widening_keeps_accepted("generated.w", prog, &g.src),
        None => Ok(()),
    }
}

/// `widening_a_bound_keeps_acceptance`'s families, each with whether it is an `S-` family (its
/// lattice is `S_NAMES`', else `P_NAMES`').
fn families() -> Vec<(Family, bool)> {
    let mut families: Vec<(Family, bool)> = Vec::new();
    for shape in 0..13 {
        for usage in ["destroy", "geat", "brt", "canon", "hput"] {
            for route in ["direct", "gfwd", "cfwd", "gfwdB"] {
                for pokes in [true, false] {
                    let name = format!("S-{shape}-{usage}-{route}-{pokes}");
                    let make = move |b: &str| family_s(shape, usage, route, pokes, b);
                    families.push(((name, Box::new(make)), true));
                }
            }
        }
    }
    let scens = [
        "al_f", "bk_f", "bk_a", "bk_af", "hcd_c", "hcd_cd", "fwd2", "fwd2B", "cbcap", "cbenv",
        "hcap", "hcapw", "dynp", "wfr", "afwd",
    ];
    for scen in scens {
        for pokes in [(true, true), (false, true), (true, false), (false, false)] {
            let name = format!("P-{scen}-{pokes:?}");
            let make = move |b: &str| family_p(scen, pokes, b);
            families.push(((name, Box::new(make)), false));
        }
    }
    families
}

const S_NAMES: [Option<&[&str]>; 4] = [Some(&[]), Some(&["Free"]), Some(&["Alloc"]), None];
const P_NAMES: [Option<&[&str]>; 8] = [
    Some(&[]),
    Some(&["Free"]),
    Some(&["Alloc"]),
    Some(&["Kc"]),
    Some(&["Free", "Kc"]),
    Some(&["Alloc", "Kc"]),
    Some(&["Alloc", "Kc", "Kd"]),
    None,
];

// ---------------------------------------------------------------- the cases

type CorpusProp = fn(&Case) -> Result<(), String>;

/// The properties run on every corpus case, in their cases' order.
const CORPUS_PROPS: [(&str, CorpusProp); 11] = [
    (
        "alpha_renaming_keeps_diagnostics",
        alpha_renaming_keeps_diagnostics,
    ),
    (
        "shadowing_renaming_keeps_diagnostics",
        shadowing_renaming_keeps_diagnostics,
    ),
    ("item_order_keeps_diagnostics", item_order_keeps_diagnostics),
    ("dead_lets_keep_diagnostics", dead_lets_keep_diagnostics),
    (
        "shifting_lines_moves_only_positions",
        shifting_lines_moves_only_positions,
    ),
    ("checking_is_deterministic", checking_is_deterministic),
    (
        "handler_substitution_keeps_diagnostics",
        handler_substitution_keeps_diagnostics,
    ),
    ("body_opacity_keeps_callers", body_opacity_keeps_callers),
    (
        "hand_instantiation_keeps_accepted_verdict",
        hand_instantiation_keeps_accepted_verdict,
    ),
    (
        "annotating_inferred_let_types_keeps_verdict",
        annotating_inferred_let_types_keeps_verdict,
    ),
    (
        "widening_a_bound_keeps_acceptance",
        widening_a_bound_keeps_acceptance,
    ),
];

/// A property's count of what it transformed, judged once every case of the property ran:
/// (property, count, least, what it counts).
static COUNTS: [(&str, &AtomicUsize, usize, &str); 6] = [
    (
        "inline_hints_change_nothing_but_themselves",
        &HINTED,
        200,
        "functions and clauses hinted",
    ),
    (
        "handler_substitution_keeps_diagnostics",
        &SUBSTITUTED,
        101,
        "`with` sites substituted",
    ),
    (
        "body_opacity_keeps_callers",
        &OPAQUE,
        21,
        "replacement bodies with the same interface",
    ),
    (
        "hand_instantiation_keeps_accepted_verdict",
        &MONOMORPHISED,
        10,
        "generic programs monomorphised",
    ),
    (
        "annotating_inferred_let_types_keeps_verdict",
        &ANNOTATED,
        500,
        "`let`s annotated",
    ),
    (
        "widening_a_bound_keeps_acceptance",
        &WIDENED,
        500,
        "bounds widened",
    ),
];

/// What one case runs.
enum Job {
    /// A property of `corpus[i]`.
    Corpus(CorpusProp, usize),
    /// `item_order_keeps_surface_interfaces` of a surface program or std module (`true`).
    SurfaceOrder(PathBuf, bool),
    /// `annotating_inferred_let_types_keeps_verdict` of a surface program.
    Annotate(PathBuf),
    /// `inline_hints_change_nothing_but_themselves` of a surface program.
    Hinted(PathBuf),
    /// `hand_instantiation_keeps_accepted_verdict` of a generated program.
    Instantiate(u64),
    /// `widening_a_bound_keeps_acceptance` of a generated program.
    Widen(u64),
    /// `widening_a_bound_keeps_acceptance` of `families()[i]`.
    Family(usize),
    OneInstance,
}

struct Item {
    property: &'static str,
    name: String,
    job: Job,
}

fn main() -> ExitCode {
    if let Some(dir) = std::env::var_os("WEIR_MONO_DIR") {
        hand_instantiate_files(Path::new(&dir));
        return ExitCode::SUCCESS;
    }
    let sel = common::Selection::from_args();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let rel = |p: &Path| p.strip_prefix(root).unwrap_or(p).display().to_string();
    let corpus: Vec<Case> = (common::programs().into_iter())
        .map(|p| Case {
            name: p.name,
            src: p.src,
            an: OnceLock::new(),
        })
        .collect();
    let surface = surface_and_std_files();
    let families = families();
    let mut items = Vec::new();
    let mut push = |property: &'static str, subject: &str, job| {
        let name = match subject {
            "" => property.to_string(),
            _ => format!("{property}::{subject}"),
        };
        items.push(Item {
            property,
            name,
            job,
        });
    };
    // First: a std module elaborated with all of std is the longest kind of case.
    for (path, lib) in &surface {
        let job = Job::SurfaceOrder(path.clone(), *lib);
        push("item_order_keeps_surface_interfaces", &rel(path), job);
    }
    for (property, prop) in CORPUS_PROPS {
        for (i, c) in corpus.iter().enumerate() {
            push(property, &c.name, Job::Corpus(prop, i));
        }
    }
    for seed in 0..GENERATED {
        let subject = format!("generated/{seed}");
        push(
            "hand_instantiation_keeps_accepted_verdict",
            &subject,
            Job::Instantiate(seed),
        );
    }
    push(
        "hand_instantiation_one_instance_per_origin_erased_argument",
        "",
        Job::OneInstance,
    );
    for path in annotated_files() {
        let subject = rel(&path);
        push(
            "annotating_inferred_let_types_keeps_verdict",
            &subject,
            Job::Annotate(path),
        );
    }
    for path in hinted_files() {
        let subject = rel(&path);
        push(
            "inline_hints_change_nothing_but_themselves",
            &subject,
            Job::Hinted(path),
        );
    }
    for seed in 0..GENERATED {
        let subject = format!("generated/{seed}");
        push(
            "widening_a_bound_keeps_acceptance",
            &subject,
            Job::Widen(seed),
        );
    }
    for (i, ((name, _), _)) in families.iter().enumerate() {
        let subject = format!("family/{name}");
        push(
            "widening_a_bound_keeps_acceptance",
            &subject,
            Job::Family(i),
        );
    }
    let of =
        |items: &[Item], property: &str| items.iter().filter(|c| c.property == property).count();
    let counted: Vec<usize> = COUNTS.iter().map(|(p, ..)| of(&items, p)).collect();
    items.retain(|c| sel.selects(&c.name));
    if sel.listed(items.iter().map(|c| c.name.as_str())) {
        return ExitCode::SUCCESS;
    }
    let mut fail = 0;
    if corpus.is_empty() || surface.len() <= 800 {
        println!(
            "FAIL programs: {} corpus cases, {} surface programs and std modules (more than 800)",
            corpus.len(),
            surface.len()
        );
        fail += 1;
    }
    let (s_points, p_points) = (lattice(&S_NAMES), lattice(&P_NAMES));
    let generated: Vec<OnceLock<Generated>> = (0..GENERATED).map(|_| OnceLock::new()).collect();
    let generated = |seed: u64| generated[seed as usize].get_or_init(|| Generated::of(seed));
    let run = |c: &Item| match &c.job {
        &Job::Corpus(prop, i) => prop(&corpus[i]),
        Job::SurfaceOrder(path, lib) => item_order_keeps_surface_interfaces(path, *lib),
        Job::Annotate(path) => annotating_inferred_let_types_keeps_verdict_surface(path),
        Job::Hinted(path) => inline_hints_change_nothing_but_themselves(path),
        &Job::Instantiate(seed) => {
            hand_instantiation_keeps_accepted_verdict_generated(generated(seed))
        }
        &Job::Widen(seed) => widening_a_bound_keeps_acceptance_generated(generated(seed)),
        &Job::Family(i) => {
            let ((name, make), s) = &families[i];
            let points = if *s { &s_points } else { &p_points };
            let fails = family_monotone(name, points, &**make);
            match fails.is_empty() {
                true => Ok(()),
                false => Err(fails.join("\n")),
            }
        }
        Job::OneInstance => hand_instantiation_one_instance_per_origin_erased_argument(),
    };
    let unblessed = None::<fn(&Item) -> _>;
    let (pass, failed) = common::run_cases(&items, |c| &c.name, unblessed, run);
    fail += failed;
    for ((property, count, least, what), all) in COUNTS.iter().zip(counted) {
        let n = count.load(Ordering::Relaxed);
        if failed == 0 && of(&items, property) == all && n < *least {
            println!("FAIL {property}: few {what} (got {n}, at least {least})");
            fail += 1;
        }
    }
    println!("\nmetamorphic: {pass} passed, {fail} failed");
    match fail {
        0 => ExitCode::SUCCESS,
        _ => ExitCode::FAILURE,
    }
}
