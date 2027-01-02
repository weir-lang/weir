//! Unwind shapes (decision 10617): which functions can return an unwind, and, for those that
//! cannot, the plain shape and the unwind checks after their calls folded away. Lowering gives
//! every function, clause and drop glue the fallible shape `{ ptr unw, T }` and checks the
//! unwind after each call of one, with a copy of the enclosing `on_abort` guards on its path;
//! most functions never unwind (drop glue never, R-DropRow clause 4), and that dead code was
//! most of a program's IR. Runs after the frame pass, before LLVM.

use std::collections::HashMap;

use crate::native::mir::{
    Callee, FnRoles, FnShape, LocalId, MirFn, MirTy, Operand, Place, RetShape, Rvalue, Stmt,
    Terminator,
};
use crate::native::visit::{Access, FnUse, Visit, remove_unreached, visit_stmt, visit_term};

/// Narrows the program's shapes: every function's checks of an unwind no call can return are
/// folded, the blocks only they reached are removed, and a fallible function that never
/// unwinds and that no caller outside the program's direct calls reaches becomes plain.
/// `entry` is what C `main` calls, with the fallible shape, if there is one.
pub fn narrow(fns: &mut [MirFn], entry: Option<&str>) {
    let graph = Graph::of(fns, entry);
    let may = graph.may_unwind(fns);
    let plain = graph.plain(fns, &may);
    for (i, f) in fns.iter_mut().enumerate() {
        graph.fold(f, &may, &plain);
        if plain[i] {
            make_plain(f);
        }
    }
}

/// The functions' calls of each other, indirect ones resolved by arity: the number of
/// arguments after the closure's environment, which an indirect call and the closure values'
/// functions it may run surely agree on. Their types need not compare equal in MIR (a `Str`
/// operand for a `Ptr` parameter is one `ptr` in LLVM), so the match over-approximates. An
/// indirect call runs a `fn` value, which only a closure literal makes (W-FnValue); a function
/// named by `Operand::FnAddr` is the runtime's to call, in no closure value.
struct Graph {
    index: HashMap<String, usize>,
    /// Per arity an indirect call has, the closure values' functions with it; an arity none has
    /// is absent.
    targets: HashMap<usize, Vec<usize>>,
    /// Per function, the functions calling it, directly or through an indirect call it may be.
    callers: Vec<Vec<usize>>,
    /// Per function, whether a caller outside the program's direct calls reaches it, with the
    /// shape it was lowered with: C `main` (`entry`), a frame stepping it (a step function), the
    /// runtime (an `Operand::FnAddr`), an indirect call of its arity, a C frame (a foreign entry).
    pinned: Vec<bool>,
}

impl Graph {
    fn of(fns: &[MirFn], entry: Option<&str>) -> Self {
        let index: HashMap<String, usize> = (fns.iter().enumerate())
            .map(|(i, f)| (f.name.clone(), i))
            .collect();
        let Escapes { addr, value, .. } = escapes(fns, &index);
        let mut pinned: Vec<bool> = (fns.iter().zip(&addr))
            .map(|(f, &a)| {
                a || f.step.is_some()
                    || Some(f.name.as_str()) == entry
                    || f.roles.has(FnRoles::FOREIGN)
            })
            .collect();
        // The arity an indirect call reaching a closure value's function would have.
        let mut by_arity: HashMap<usize, Vec<usize>> = HashMap::new();
        for (i, f) in fns.iter().enumerate() {
            if let Some(n) = f.params.len().checked_sub(1)
                && value[i]
            {
                by_arity.entry(n).or_default().push(i);
            }
        }
        let mut targets: HashMap<usize, Vec<usize>> = HashMap::new();
        let mut callers: Vec<Vec<usize>> = vec![Vec::new(); fns.len()];
        for (i, f) in fns.iter().enumerate() {
            for s in f.blocks.iter().flat_map(|b| &b.stmts) {
                match s {
                    Stmt::Call {
                        callee: Callee::Fn(sym),
                        ..
                    } => {
                        if let Some(&j) = index.get(sym.as_str()) {
                            callers[j].push(i);
                        }
                    }
                    Stmt::Call {
                        callee: Callee::Closure(_),
                        args,
                        ..
                    } => {
                        if let Some(ts) = by_arity.get(&args.len()) {
                            for &j in ts {
                                pinned[j] = true;
                                callers[j].push(i);
                            }
                            targets.insert(args.len(), ts.clone());
                        }
                    }
                    _ => {}
                }
            }
        }
        Graph {
            index,
            targets,
            callers,
            pinned,
        }
    }

    /// Whether the call of `callee` with `args` may return an unwind, by `may`: a linked
    /// extern (no function of the program's; a `"C-unwind"` one may) and an indirect call no
    /// escaping function matches (it may run one this pass cannot see) may.
    fn call_may(&self, callee: &Callee, args: &[Operand], may: &[bool]) -> bool {
        match callee {
            Callee::Fn(sym) => self.index.get(sym.as_str()).is_none_or(|&j| may[j]),
            Callee::Closure(_) => {
                (self.targets.get(&args.len())).is_none_or(|ts| ts.iter().any(|&j| may[j]))
            }
        }
    }

    /// Per function, whether a return of it may carry a non-null unwind: the least fixpoint
    /// from the returns of an unwind the function makes (an `abort`, one an unresolved call
    /// passes on), over the call graph. Each function turns once and hands its callers on
    /// then, so the walk pops at most the functions and the call edges.
    fn may_unwind(&self, fns: &[MirFn]) -> Vec<bool> {
        let mut may = vec![false; fns.len()];
        let mut work: Vec<usize> = (0..fns.len()).collect();
        let pops: usize = (self.callers.iter().map(Vec::len)).chain([fns.len()]).sum();
        for _ in 0..pops {
            let Some(i) = work.pop() else { break };
            if may[i] {
                continue;
            }
            let null = null_locals(&fns[i], |c, a| self.call_may(c, a, &may));
            if (fns[i].blocks.iter()).any(|b| match &b.term {
                Terminator::Return { unw: Some(u), .. } => !is_null(u, &null),
                _ => false,
            }) {
                may[i] = true;
                work.extend(&self.callers[i]);
            }
        }
        may
    }

    /// Per function, whether it becomes plain: it is fallible, `may` says it never unwinds and
    /// no caller outside the program's direct calls reaches it.
    fn plain(&self, fns: &[MirFn], may: &[bool]) -> Vec<bool> {
        (fns.iter().enumerate())
            .map(|(i, f)| f.shape == FnShape::Fallible && !may[i] && !self.pinned[i])
            .collect()
    }

    /// `f` with each check of an unwind that is always null folded to its continuation, each
    /// call of a function made plain called as plain, and the blocks no longer reached removed
    /// (among them every return of a non-null unwind behind those checks). A call made plain
    /// writes no unwind, so where something still reads its unwind local a null is written
    /// there instead.
    fn fold(&self, f: &mut MirFn, may: &[bool], plain: &[bool]) {
        let null = null_locals(f, |c, a| self.call_may(c, a, may));
        for b in &mut f.blocks {
            if let Terminator::Branch { cond, else_bb, .. } = &b.term
                && is_null(cond, &null)
            {
                b.term = Terminator::Goto(*else_bb);
            }
        }
        remove_unreached(f);
        let mut read = vec![false; f.locals.len()];
        for b in &f.blocks {
            let mut note = |l: LocalId, a: Access| {
                if a != Access::Def {
                    read[l.0 as usize] = true;
                }
            };
            for s in &b.stmts {
                visit_stmt(s, &mut note);
            }
            visit_term(&b.term, &mut note);
        }
        let made_plain = |sym: &str| self.index.get(sym).is_some_and(|&j| plain[j]);
        for b in &mut f.blocks {
            for mut s in std::mem::take(&mut b.stmts) {
                let nulled = match &mut s {
                    Stmt::Call {
                        callee: Callee::Fn(sym),
                        ret: ret @ RetShape::Fallible { .. },
                        ..
                    } if made_plain(sym) => {
                        let RetShape::Fallible { unw } = std::mem::replace(ret, RetShape::Plain)
                        else {
                            unreachable!("matched as fallible")
                        };
                        read[unw.0 as usize].then_some(unw)
                    }
                    _ => None,
                };
                b.stmts.push(s);
                if let Some(unw) = nulled {
                    let at = Place::local(unw, MirTy::Ptr);
                    b.stmts
                        .push(Stmt::Assign(at, Rvalue::Use(Operand::NullPtr)));
                }
            }
        }
    }
}

/// Per local of `f`, whether every value it can hold is null: it is written only whole, by a
/// null (an installer's exit writes one for its `with` body's unwind) or as the unwind of a
/// call `call_may` says cannot return one, and no pointer to it is taken. A parameter can hold
/// anything, and so can a step's cancel flag, which the step's entry writes outside its
/// statements.
fn null_locals(f: &MirFn, call_may: impl Fn(&Callee, &[Operand]) -> bool) -> Vec<bool> {
    let mut null = vec![true; f.locals.len()];
    for l in f.params.iter().map(|p| p.local).chain(f.cancel) {
        null[l.0 as usize] = false;
    }
    for s in f.blocks.iter().flat_map(|b| &b.stmts) {
        // The local `s` may write whole and keep null; a write through a projection is no `Def`.
        let kept = match s {
            Stmt::Assign(dst, Rvalue::Use(Operand::NullPtr)) => Some(dst.local),
            Stmt::Call {
                callee,
                ret: RetShape::Fallible { unw } | RetShape::WithBody { unw, .. },
                args,
                ..
            } if !call_may(callee, args) => Some(*unw),
            _ => None,
        };
        visit_stmt(s, &mut |l: LocalId, a: Access| match a {
            Access::Use => {}
            Access::Def if Some(l) == kept => {}
            Access::Def | Access::Addr | Access::Lend => null[l.0 as usize] = false,
        });
    }
    null
}

fn is_null(o: &Operand, null: &[bool]) -> bool {
    match o {
        Operand::NullPtr => true,
        Operand::Place(p) => p.proj.is_empty() && null[p.local.0 as usize],
        _ => false,
    }
}

/// Per function, whether its address escapes as an `Operand::FnAddr` (the runtime or a frame's
/// backing may call it) and whether as a closure value's.
struct Escapes<'i> {
    index: &'i HashMap<String, usize>,
    addr: Vec<bool>,
    value: Vec<bool>,
}

impl Visit for Escapes<'_> {
    fn local(&mut self, _: LocalId, _: Access) {}
    fn func(&mut self, name: &str, how: FnUse) {
        if let Some(&j) = self.index.get(name) {
            match how {
                FnUse::Addr => self.addr[j] = true,
                FnUse::Closure => self.value[j] = true,
            }
        }
    }
}

fn escapes<'i>(fns: &[MirFn], index: &'i HashMap<String, usize>) -> Escapes<'i> {
    let mut v = Escapes {
        index,
        addr: vec![false; fns.len()],
        value: vec![false; fns.len()],
    };
    for b in fns.iter().flat_map(|f| &f.blocks) {
        for s in &b.stmts {
            visit_stmt(s, &mut v);
        }
        visit_term(&b.term, &mut v);
    }
    v
}

/// `f`, which never unwinds, with the plain shape: its returns carry the value alone (each
/// unwind it returns is null, `Graph::may_unwind`).
fn make_plain(f: &mut MirFn) {
    f.shape = FnShape::Plain;
    for b in &mut f.blocks {
        if let Terminator::Return { exit_code, unw, .. } = &mut b.term {
            debug_assert!(
                exit_code.is_none(),
                "a fallible function's return has no code"
            );
            *unw = None;
        }
    }
}
