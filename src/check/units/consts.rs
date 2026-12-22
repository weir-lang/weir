//! `const` items (systems.md §12.3–§12.4): W-Const, and R-Comptime clause 2's silence in what
//! reaches a `const` without a value; the order their values are computed in is the index's
//! `ConstGraph`.

use super::*;

/// Whether `ty` is frozen (W-Const clause 1): `Unit`, `Bool`, `char`, `Int`, a fixed-width integer,
/// `Str`, a shared `&Slice u8` view of static bytes, an array of a frozen type, or a `forget`
/// struct or enum without a home whose fields are frozen; else the first part that is not.
fn not_frozen(idx: &Index, ty: &Ty, seen: &mut Vec<Ty>) -> Option<Ty> {
    match ty {
        Ty::Unit
        | Ty::Bool
        | Ty::Char
        | Ty::Int
        | Ty::Fixed(_)
        | Ty::Float(_)
        | Ty::Str
        | Ty::Error => None,
        // A static byte view, as a byte string is: it borrows nothing, as a `Str` owns nothing.
        Ty::Borrow(Mutability::Shared, _, None) if ty.is_byte_view(Mutability::Shared) => None,
        Ty::Array(_, t) => not_frozen(idx, t, seen),
        // A vector has no frozen form: a `const` of one is written as its lanes' `const`s.
        Ty::Simd(..) | Ty::Mask(..) => Some(ty.clone()),
        Ty::Named(n, None, targs) if !idx.homed(n) => {
            if seen.contains(ty) {
                return None;
            }
            if idx.destr_with(ty, TParams::NONE) != Destr::Forget
                || idx.needs_drop_with(ty, TParams::NONE)
            {
                return Some(ty.clone());
            }
            seen.push(ty.clone());
            let fields = idx.fields_at(n, targs)?;
            fields.iter().find_map(|f| not_frozen(idx, f, seen))
        }
        Ty::Named(..)
        | Ty::Never
        | Ty::NewQueue
        | Ty::Waker
        | Ty::Fd
        | Ty::Group
        | Ty::Mem(_)
        | Ty::NewSlots
        | Ty::Answer(_)
        | Ty::Dyn(..)
        | Ty::Param(_)
        | Ty::Owner(..)
        | Ty::Fn(..)
        | Ty::Borrow(..)
        | Ty::Boxed(..)
        | Ty::RRef(..)
        | Ty::Ptr(..)
        | Ty::Slice(..)
        | Ty::Gen(..)
        | Ty::Rc(..)
        | Ty::Cont(..)
        | Ty::Queue(..)
        | Ty::Atomic(_)
        | Ty::Mutex(_)
        | Ty::Slots(..) => Some(ty.clone()),
    }
}

impl<'p> Checker<'p> {
    /// W-Const, R-Bound at a `const` naming a capability the compile-time root lacks, and
    /// R-Comptime for an evaluation that gave no value (`report_eval`). Returns where each
    /// `const`'s evaluation reports, the only diagnostic here reading a value: its position in
    /// `diags`, its position in `Program::consts`, and whether it reported.
    pub(in crate::check) fn check_const_decls(&mut self) -> Vec<EvalSlot> {
        let prog = self.idx.program();
        let Some(graph) = self.const_graph.take() else {
            return Vec::new();
        };
        let mut evals = Vec::with_capacity(prog.consts.len());
        let cyclic: Vec<bool> = prog.consts.iter().map(graph.cyclic()).collect();
        for (k, (c, cyclic)) in prog.consts.iter().zip(cyclic).enumerate() {
            self.scope = UnitScope::default();
            if self.check_ty_wf(&c.ty, c.ty_span)
                && let Some(t) = not_frozen(&self.idx, &c.ty, &mut Vec::new())
            {
                let why = if t == c.ty {
                    String::new()
                } else {
                    format!(", because it holds `{t}`")
                };
                let name = c.name.to_lowercase();
                // The rewrite: a function computing the value at each use, or, for a `fn`
                // value, the function itself.
                let rewrite = match &c.ty {
                    Ty::Fn(_) => format!("declare it as a function (`fn {name}(…) {{ … }}`)"),
                    _ => format!(
                        "build the value where it is used, in a function `fn {name}()` returning `{}`, or in a local",
                        c.ty
                    ),
                };
                let msg = format!(
                    "`{}` has type `{}`, which is not frozen{why}: a `const` is `Unit`, `Bool`, `char`, an integer, a float, `Str`, a `&Slice u8` view of static bytes, or an array, or a `forget` struct or enum without a home, whose elements and fields are frozen; {rewrite}",
                    c.name, c.ty
                );
                self.err(Rule::Const, c.ty_span, msg);
            }
            if cyclic {
                let msg = format!(
                    "the value of `{0}` is needed to check what its initialiser reaches: a cycle (evaluate `{0}` from code that does not use it)",
                    c.name
                );
                self.err(Rule::Const, c.span, msg);
            }
            for cap in c.caps.iter().skip(prelude::COMPTIME.len()) {
                let msg = format!(
                    "the initialiser of `{}` uses `{}`, which the compile-time root does not supply: it supplies only `Alloc` and `Free` over `ct`, and `Panic`",
                    c.name, cap.effect
                );
                self.err(Rule::Bound, c.span, msg);
            }
            let at = self.diags.len();
            self.report_eval(c);
            evals.push(EvalSlot {
                at,
                konst: k,
                reported: self.diags.len() > at,
            });
        }
        // W-Const clause 3: a length names a `usize` `const`, a fact term an integer one. A
        // value read as a `const` names one (W-Name).
        for r in &prog.const_refs {
            let c = graph.const_decl(r.name.as_str());
            let msg = match (r.role, c) {
                (ConstRole::Value, None) => {
                    let msg = format!("`{}` is read as a `const`, and none has that name", r.name);
                    self.err(Rule::Name, r.span, msg);
                    continue;
                }
                (ConstRole::Value, Some(_)) | (ConstRole::Fact, None) => continue,
                (ConstRole::Len | ConstRole::Fact, Some(c)) if fits(r.role, c) => continue,
                (ConstRole::Len, None) => format!(
                    "`{}` is not a `const`: a type's length (`Array[n] T`, `Simd[n] T`) is an integer literal or a `usize` `const`",
                    r.name
                ),
                (ConstRole::Len, Some(c)) => format!(
                    "`{}` has type `{}`: a type's length (`Array[n] T`, `Simd[n] T`) is an integer literal or a `usize` `const`",
                    r.name, c.ty
                ),
                (ConstRole::Fact, Some(c)) => format!(
                    "`{}` has type `{}`: a `const` in a fact is of an integer type",
                    r.name, c.ty
                ),
            };
            self.err(Rule::Const, r.span, msg);
        }
        self.check_crossings(&graph);
        self.scope = UnitScope::default();
        self.const_graph = Some(graph);
        evals
    }

    /// R-Comptime at `const` `c` whose evaluation gave no value: an evaluation's own report,
    /// which stops no evaluation (R-Comptime clause 2).
    pub(in crate::check) fn report_eval(&mut self, c: &ConstDecl) {
        let (msg, notes) = match &c.eval {
            ConstEval::Value(_) | ConstEval::Failed(None) => return,
            ConstEval::Pending => (format!("`{}` was not evaluated", c.name), Vec::new()),
            ConstEval::Failed(Some(s)) => {
                let notes = (s.note.iter())
                    .map(|(span, msg)| Note {
                        span: *span,
                        msg: msg.clone(),
                        surface: None,
                    })
                    .collect();
                (s.msg.clone(), notes)
            }
        };
        if let Some(i) = self.err_blamed(Rule::Comptime, c.span, msg, notes, Blame::new()) {
            self.diags[i].stage = Stage::Evaluation;
        }
    }

    /// R-Comptime clauses 8–9 at each compile-time root outside the library, a `const` or a
    /// `const fn` (marked in its declaration or its committed entry; a row copy is its origin's
    /// and no root): each function of another package it runs is marked `const` in that
    /// package's interface, a row copy by its origin's mark, and a `const fn` runs no `extern`
    /// but through a `canon` declaration. One walk per package and kind of root; each report
    /// once per naming site and function, at the site, with a note at the root that reached it
    /// when the site is another item's.
    fn check_crossings(&mut self, graph: &ConstGraph<'p>) {
        let prog = self.idx.program();
        let packages = &prog.packages;
        let origin = |f: &'p FnDecl| {
            (packages.origin(&f.name)).map_or(f, |o| self.idx.fn_decl(o).unwrap_or(f))
        };
        let entry = |f: &FnDecl| prog.interfaces.entries.get(&f.name);
        let declared = |f: &FnDecl| entry(f).map_or(f.evaluable, |e| e.evaluable);
        let marked = |f: &&FnDecl| {
            [f.evaluable, declared(f)].contains(&Evaluable::Declared)
                && packages.origin(&f.name).is_none()
        };
        // Per package, its `const fn` roots, which no `extern` may reach, and its `const`s.
        let mut roots: BTreeMap<Whose, [Vec<ItemId>; 2]> = BTreeMap::new();
        let fns = prog.fns.iter().filter(marked).map(|f| (0, f.span));
        for (kind, span) in fns.chain(prog.consts.iter().map(|c| (1, c.span))) {
            if !prog.library(span.file) {
                roots.entry(packages.whose(span.file)).or_default()[kind].push(span.item);
            }
        }
        let mut reports = Vec::new();
        let mut seen: FxSet<(Span, &str)> = FxSet::default();
        for (home, kinds) in &roots {
            let inside = |i: ItemRef| packages.whose_item(i) == *home;
            for (kind, from) in kinds.iter().enumerate() {
                for c in graph.crossings(from, inside) {
                    let (name, decl, msg) = match c.to {
                        ItemRef::Fn(f) => {
                            let o = origin(f);
                            if declared(o) == Evaluable::Declared {
                                continue;
                            }
                            (
                                o.name.as_str(),
                                o.span,
                                crossing_message(o, entry(o), packages),
                            )
                        }
                        ItemRef::Extern(x) if kind == 0 && !c.by_canon => (
                            x.name.as_str(),
                            x.span,
                            format!(
                                "extern `{}` runs here, which a `const fn` may not: no `extern` runs at compile time",
                                x.name
                            ),
                        ),
                        _ => continue,
                    };
                    let site = naming_site(c.at, &c.to);
                    if !seen.insert((site, name)) {
                        continue;
                    }
                    let mut notes = vec![Note {
                        span: decl,
                        msg: format!("`{name}` is declared here"),
                        surface: None,
                    }];
                    if c.at.span().item != c.root {
                        let root = graph.item(c.root);
                        let what = match root {
                            Some(ItemRef::Const(k)) => format!("`const` `{}`", k.name),
                            _ => format!(
                                "`const fn` `{}`",
                                root.and_then(|r| r.name()).unwrap_or_default()
                            ),
                        };
                        notes.push(Note {
                            span: root.map_or(site, |r| r.span()),
                            msg: format!("{what} runs it at compile time"),
                            surface: None,
                        });
                    }
                    reports.push((site, msg, notes));
                }
            }
        }
        for (site, msg, notes) in reports {
            self.err_blamed(Rule::Comptime, site, msg, notes, Blame::new());
        }
    }
}

/// What R-Comptime clause 8 says of a function `f` of another package that its interface
/// (`entry`) does not mark, named as the place's file writes it (design decision 91): a
/// provided trait method, which no mark can declare, is overridden instead.
fn crossing_message(f: &FnDecl, entry: Option<&IfaceEntry>, packages: &PackageOf) -> String {
    let whose = match packages.whose(f.span.file) {
        Whose::Package(n) => format!("package `{}`", packages.name(n)),
        Whose::Loose | Whose::Prelude => "its package".to_string(),
    };
    // A provided method is the function over its trait's `Self_` (surface.md §10).
    if f.tparams.iter().any(|t| t.name == "Self_") {
        return format!(
            "`{}`, a provided method of a trait of {whose}, runs at compile time here, but no trait method is `const fn`: implement it in this package's impl, which a `const` may run",
            f.name
        );
    }
    let stale = match (f.evaluable, entry) {
        (Evaluable::Declared, Some(e)) => format!(
            "; its source marks it, but its committed entry does not: bless `{}` again",
            e.iface
        ),
        _ => String::new(),
    };
    format!(
        "`{}` of {whose} runs at compile time here, but its interface does not mark it `const fn`: another package's function runs at compile time only when declared `pub const fn`{stale}",
        f.name
    )
}

/// Where a declarations' check reported a `const`'s evaluation (`check_const_decls`).
#[derive(Clone, Copy)]
pub(in crate::check) struct EvalSlot {
    /// The position in the check's diagnostics.
    pub(in crate::check) at: usize,
    /// The `const`'s position in `Program::consts`.
    pub(in crate::check) konst: usize,
    /// Whether it reported one there.
    pub(in crate::check) reported: bool,
}

/// Where item `at`'s own code first calls `to` (a `fn` value is a closure calling it, as no
/// item is a value in Core W); `at`'s span when none of its bodies does in its own file, as a
/// trait's default body an impl takes is the trait's text.
fn naming_site(at: ItemRef, to: &ItemRef) -> Span {
    let Some(name) = to.name() else {
        return at.span();
    };
    let file = at.span().file;
    let mut site = None;
    let mut look = |b: &Block| {
        walk_block(b, &mut |e| {
            if site.is_none()
                && e.span.file == file
                && matches!(&e.kind, ExprKind::Call { callee, .. } if callee == name)
            {
                site = Some(e.span);
            }
        })
    };
    match at {
        ItemRef::Fn(f) => look(&f.body),
        ItemRef::Const(c) => look(&c.body),
        ItemRef::Extern(x) => x.body.iter().for_each(look),
        ItemRef::Handler(h) => {
            (h.clauses.iter().map(|c| &c.body)).for_each(&mut look);
            h.finally.iter().for_each(look);
        }
        ItemRef::Struct(s) => s.drop.iter().for_each(|d| look(&d.body)),
        ItemRef::Effect(_) | ItemRef::Limit(_) | ItemRef::Enum(_) | ItemRef::Canon(_) => {}
    }
    site.unwrap_or(at.span())
}

#[cfg(test)]
mod tests {
    use crate::check::Rule;

    /// A value read as a `const` that no item declares, which no source text parses to but an
    /// edited tree can hold, is W-Name where it is read: a run would have no value for it.
    #[test]
    fn a_const_use_naming_no_const_is_an_error() {
        let src = "const N: Int = 3;\nfn main() -> Int { N }\n";
        let mut prog = (crate::Analysis::new("t.w", src).into_program()).expect("parses");
        let rules = |p: &crate::syntax::Program| -> Vec<Rule> {
            let r = crate::check::report(p, None, None).expect("uncancellable");
            r.diags.iter().map(|d| d.rule).collect()
        };
        assert_eq!(rules(&prog), []);
        prog.consts.clear();
        assert_eq!(rules(&prog), [Rule::Name]);
    }
}
