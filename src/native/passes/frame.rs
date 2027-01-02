//! Suspension frames (design §8, §10.2): which functions are step functions, the rewrite of a
//! call to one into start/step/suspend, and each frame's layout from liveness over MIR at its
//! suspension points. Runs after lowering, before LLVM, so every frame size is known here.

use std::collections::{HashMap, HashSet};

use crate::native::mir::{
    BasicBlock, BlockId, Callee, Direct, FnRoles, FnShape, IrFn, LayoutId, Layouts, LocalId, MirFn,
    MirTy, Operand, Pass, Place, RetShape, RtFn, Rvalue, STEP_START, Shape, StepInfo, Stmt,
    Terminator,
};
use crate::native::visit::{Access, successors, visit_stmt, visit_term};
use crate::syntax::{IntTy, Lane, Span};

/// The one field of a blob of at least `size` bytes aligned to `align` (a power of two, at most
/// 4096: a declared `align(N)`'s most, systems.md §19): an array of words, or of vectors of
/// `align` bytes, which LLVM aligns to their size; one array row, however large the frames it
/// holds (an `Array[n] T` local can make them megabytes).
fn aligned_blob(layouts: &mut Layouts, size: usize, align: usize) -> Vec<MirTy> {
    let ty = if align <= 8 {
        MirTy::Int
    } else {
        let lanes = u32::try_from(align / 8).expect("an alignment of at most 4096");
        MirTy::Simd(lanes, Lane::Int(IntTy::U64))
    };
    let n = size.div_ceil(align.max(8)).max(1);
    vec![MirTy::Struct(layouts.array(ty, n as u64))]
}

/// A set of a function's locals, one bit each.
#[derive(Clone)]
struct LocalSet(Vec<u64>);

impl LocalSet {
    fn new(locals: usize) -> Self {
        LocalSet(vec![0; locals.div_ceil(64)])
    }
    fn insert(&mut self, l: LocalId) {
        self.0[l.0 as usize / 64] |= 1 << (l.0 % 64);
    }
    fn remove(&mut self, l: LocalId) {
        self.0[l.0 as usize / 64] &= !(1 << (l.0 % 64));
    }
    fn contains(&self, l: LocalId) -> bool {
        self.0[l.0 as usize / 64] & (1 << (l.0 % 64)) != 0
    }
}

/// Each block's live-in locals, ascending: backward liveness to its fixpoint over a worklist.
/// Sets are sparse, so a function of `n` blocks and `n` locals, most of them temporaries live
/// in one block, costs what its live ranges hold, not `n²` bits per pass.
fn live_in(f: &MirFn) -> Vec<Vec<u32>> {
    let (n, nl) = (f.blocks.len(), f.locals.len());
    // Per block, the locals it reads before writing them whole (`uses`) and those it writes
    // whole (`defs`), each ascending.
    let mut uses: Vec<Vec<u32>> = Vec::with_capacity(n);
    let mut defs: Vec<Vec<u32>> = Vec::with_capacity(n);
    let (mut used, mut defined) = (LocalSet::new(nl), LocalSet::new(nl));
    for b in &f.blocks {
        let (mut u, mut d) = (Vec::new(), Vec::new());
        let mut note = |l: LocalId, a: Access| match a {
            Access::Use | Access::Addr | Access::Lend => {
                if !defined.contains(l) && !used.contains(l) {
                    used.insert(l);
                    u.push(l.0);
                }
            }
            Access::Def => {
                if !defined.contains(l) {
                    defined.insert(l);
                    d.push(l.0);
                }
            }
        };
        for s in &b.stmts {
            visit_stmt(s, &mut note);
        }
        visit_term(&b.term, &mut note);
        for &l in &u {
            used.remove(LocalId(l));
        }
        for &l in &d {
            defined.remove(LocalId(l));
        }
        u.sort_unstable();
        d.sort_unstable();
        uses.push(u);
        defs.push(d);
    }
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    let succs: Vec<Vec<BlockId>> = f.blocks.iter().map(|b| successors(&b.term)).collect();
    for (i, ss) in succs.iter().enumerate() {
        for s in ss {
            preds[s.0 as usize].push(i);
        }
    }
    let mut ins: Vec<Vec<u32>> = vec![Vec::new(); n];
    // Blocks to visit, last first; `queued` marks those on it.
    let mut work: Vec<usize> = (0..n).collect();
    let mut queued = vec![true; n];
    let mut mark = LocalSet::new(nl);
    let mut new_in: Vec<u32> = Vec::new();
    while let Some(i) = work.pop() {
        queued[i] = false;
        new_in.clear();
        for s in &succs[i] {
            for &l in &ins[s.0 as usize] {
                if !mark.contains(LocalId(l)) && defs[i].binary_search(&l).is_err() {
                    mark.insert(LocalId(l));
                    new_in.push(l);
                }
            }
        }
        for &l in &uses[i] {
            if !mark.contains(LocalId(l)) {
                mark.insert(LocalId(l));
                new_in.push(l);
            }
        }
        for &l in &new_in {
            mark.remove(LocalId(l));
        }
        // Live sets only grow from empty, so a block's changed exactly when it grew.
        if new_in.len() != ins[i].len() {
            new_in.sort_unstable();
            std::mem::swap(&mut ins[i], &mut new_in);
            for &p in &preds[i] {
                if !queued[p] {
                    queued[p] = true;
                    work.push(p);
                }
            }
        }
    }
    ins
}

/// The functions `f` names in calls, starts and steps.
fn direct_callees(f: &MirFn) -> impl Iterator<Item = &str> {
    (f.blocks.iter().flat_map(|b| &b.stmts)).filter_map(direct_callee)
}

/// The function statement `s` calls or starts directly.
fn direct_callee(s: &Stmt) -> Option<&str> {
    match s {
        Stmt::Call {
            callee: Callee::Fn(func),
            ..
        }
        | Stmt::StepStart { func, .. } => Some(func.as_str()),
        _ => None,
    }
}

/// The callee of a direct call that may abort: such a call of a step function makes its caller
/// one, and the frame pass rewrites it into start, step and suspend.
pub(crate) fn fallible_callee(s: &Stmt) -> Option<&str> {
    match s {
        Stmt::Call {
            callee: Callee::Fn(func),
            ret: RetShape::Fallible { .. } | RetShape::WithBody { .. },
            ..
        } => Some(func),
        _ => None,
    }
}

/// A frame chunk mark no recursive step call took (`rewrite_calls`) is a plain chunk: the call
/// it precedes keeps its frame where it would (a call area, none), and R-FrameAlloc clause 5's
/// `alloc` runs as the interpreter runs it.
fn plain_chunks(f: &mut MirFn) {
    for s in f.blocks.iter_mut().flat_map(|b| &mut b.stmts) {
        if let Stmt::FrameChunk { dst, backing, env } = s {
            *s = Stmt::RtCall {
                dst: Some(Place::local(*dst, MirTy::Ptr)),
                func: RtFn::FrameChunk,
                args: [backing.clone(), env.clone()]
                    .into_iter()
                    .chain(chunk_layout())
                    .collect(),
            };
        }
    }
}

/// Strongly connected components of the step call graph (Tarjan), as a component id per fn.
fn components(n: usize, edges: &[Vec<usize>]) -> Vec<usize> {
    struct T<'e> {
        edges: &'e [Vec<usize>],
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        on: Vec<bool>,
        stack: Vec<usize>,
        next: usize,
        comp: Vec<usize>,
        ncomp: usize,
    }
    impl T<'_> {
        fn visit(&mut self, v: usize) {
            self.index[v] = Some(self.next);
            self.low[v] = self.next;
            self.next += 1;
            self.stack.push(v);
            self.on[v] = true;
            for &w in &self.edges[v] {
                match self.index[w] {
                    None => {
                        self.visit(w);
                        self.low[v] = self.low[v].min(self.low[w]);
                    }
                    Some(iw) if self.on[w] => self.low[v] = self.low[v].min(iw),
                    Some(_) => {}
                }
            }
            if Some(self.low[v]) == self.index[v] {
                while let Some(w) = self.stack.pop() {
                    self.on[w] = false;
                    self.comp[w] = self.ncomp;
                    if w == v {
                        break;
                    }
                }
                self.ncomp += 1;
            }
        }
    }
    let mut t = T {
        edges,
        index: vec![None; n],
        low: vec![0; n],
        on: vec![false; n],
        stack: Vec::new(),
        next: 0,
        comp: vec![0; n],
        ncomp: 0,
    };
    for v in 0..n {
        if t.index[v].is_none() {
            t.visit(v);
        }
    }
    t.comp
}

fn new_local(f: &mut MirFn, ty: MirTy) -> LocalId {
    let id = LocalId(f.locals.len() as u32);
    f.locals.push(ty);
    id
}

fn new_block(f: &mut MirFn, stmts: Vec<Stmt>, term: Terminator) -> BlockId {
    let id = BlockId(f.blocks.len() as u32);
    f.blocks.push(BasicBlock { stmts, term });
    id
}

/// Where a step function's frame comes from where it is called recursively (R-FrameAlloc): the
/// root `Alloc`'s heap, a frame of its own size; or any other capability's, a frame chunk
/// (`layout::FRAME_CHUNK`) through its backing pair, `backing` with
/// the capability as environment, reached from call argument `arg` through `path`'s hops (a
/// handler frame's capability field). Its `alloc` runs: never the root heap by static identity.
#[derive(Clone, Debug)]
pub enum FrameSrc {
    Heap,
    Chunk {
        arg: usize,
        path: Vec<Hop>,
        backing: Operand,
    },
}

/// The operands of a frame chunk's request, `layout::FRAME_CHUNK`.
pub fn chunk_layout() -> [Operand; 2] {
    let (size, align) = crate::layout::FRAME_CHUNK;
    [Operand::Int(size as i64), Operand::Int(align as i64)]
}

/// Whether `s` is the lowering's frame chunk mark (`Stmt::FrameChunk`).
fn is_chunk_mark(s: &Stmt) -> bool {
    matches!(s, Stmt::FrameChunk { .. })
}

/// One step of the way from a capability pointer to the arena behind it (`backing_path`).
#[derive(Clone, Debug)]
pub enum Hop {
    /// A pointer field of the struct the pointer points to (a `with` frame's capability).
    Field(LayoutId, usize),
    /// The backing environment of the pool the pointer points to (rt.c `weir_rt_pool_env`).
    PoolEnv,
}

/// What `rewrite_calls` returns: the call area and the callees it must fit, and each resume
/// block that only steps a callee, with that callee.
type Rewritten = (Option<LocalId>, Vec<String>, Vec<(BlockId, String)>);

/// A test on a function's name.
type NamePred<'a> = &'a dyn Fn(&str) -> bool;

/// Rewrites each call of a step function in step function `f` into start, step, and suspend
/// while the callee is suspended. A call R-FrameAlloc names (a chunk mark right before it) of a
/// callee in `f`'s own component (`recursive`) gets that chunk as its frame; any other call of
/// a callee `nested` in `f` (its component without those calls) gets a fresh frame from its
/// `FrameSrc`; every other callee's frame is the caller's call area, returned with the callees
/// it must fit, and with each resume block that only steps a callee (`StepInfo::forwards`) and
/// that callee.
fn rewrite_calls(
    f: &mut MirFn,
    is_step: NamePred,
    (recursive, nested): (NamePred, NamePred),
    srcs: &HashMap<String, FrameSrc>,
    cancel: LocalId,
) -> Result<Rewritten, String> {
    let (mut area, mut area_callees, mut forwards) = (None, Vec::new(), Vec::new());
    for bi in 0..f.blocks.len() {
        if !(f.blocks[bi].stmts.iter()).any(|s| fallible_callee(s).is_some_and(is_step)) {
            continue;
        }
        // One pass over the block: each step call ends the block the statements before it are
        // in (`at`), and those after it go to the block it continues in, so a block of `n`
        // calls is rewritten in time linear in its length, not moved `n` times.
        let mut at_block = bi;
        for call in std::mem::take(&mut f.blocks[bi].stmts) {
            if !fallible_callee(&call).is_some_and(is_step) {
                f.blocks[at_block].stmts.push(call);
                continue;
            }
            let bi = at_block;
            let stmts = &mut f.blocks[bi].stmts;
            // R-FrameAlloc clause 5's chunk, taken right before the call: its frame when the call
            // is a recursive one, which the lowering frees after it.
            let chunk = (fallible_callee(&call).is_some_and(recursive)
                && stmts.last().is_some_and(is_chunk_mark))
            .then(|| match stmts.pop() {
                Some(Stmt::FrameChunk { dst, backing, env }) => (dst, backing, env),
                _ => unreachable!("a chunk mark"),
            });
            // The blocks the call becomes run at its position, which its block set last.
            let at = (stmts.iter().rev()).find_map(|s| match s {
                Stmt::Loc(span) => Some(Stmt::Loc(*span)),
                _ => None,
            });
            let Stmt::Call {
                dst,
                callee: Callee::Fn(func),
                ret,
                args,
            } = call
            else {
                unreachable!("`fallible_callee` matched a direct call")
            };
            let (code, unw) = match ret {
                RetShape::Fallible { unw } => (None, unw),
                RetShape::WithBody { code, unw } => (Some(code), unw),
                RetShape::Plain => unreachable!("`fallible_callee` matched a fallible call"),
            };
            let fp = new_local(f, MirTy::Ptr);
            let susp = new_local(f, MirTy::Bool);
            let fp_place = Place::local(fp, MirTy::Ptr);
            let rec = nested(&func);
            let mut pre = Vec::new();
            // How the frame goes back once the call is done: the heap's of its size, or a chunk
            // through its backing pair.
            let mut free = None;
            let alloc = if let Some((dst, backing, env)) = chunk {
                pre.push(Stmt::Assign(
                    Place::local(dst, MirTy::Ptr),
                    Rvalue::ChunkFrame {
                        backing,
                        env,
                        func: func.clone(),
                    },
                ));
                Rvalue::Use(Operand::local(dst, MirTy::Ptr))
            } else if rec {
                match srcs.get(&func) {
                    Some(FrameSrc::Chunk { arg, path, backing }) => {
                        let mut cur = new_local(f, MirTy::Ptr);
                        pre.push(Stmt::Assign(
                            Place::local(cur, MirTy::Ptr),
                            Rvalue::Use(args[*arg].clone()),
                        ));
                        for hop in path {
                            let next = new_local(f, MirTy::Ptr);
                            match hop {
                                Hop::Field(s, idx) => {
                                    let field = Place::field_of_ptr(cur, *s, *idx, MirTy::Ptr);
                                    pre.push(Stmt::Assign(
                                        Place::local(next, MirTy::Ptr),
                                        Rvalue::Use(Operand::Place(field)),
                                    ));
                                }
                                Hop::PoolEnv => pre.push(Stmt::RtCall {
                                    dst: Some(Place::local(next, MirTy::Ptr)),
                                    func: RtFn::PoolEnv,
                                    args: vec![Operand::local(cur, MirTy::Ptr)],
                                }),
                            }
                            cur = next;
                        }
                        let env = Operand::local(cur, MirTy::Ptr);
                        free = Some(Some((backing.clone(), env.clone())));
                        Rvalue::ChunkFrame {
                            backing: backing.clone(),
                            env,
                            func: func.clone(),
                        }
                    }
                    Some(FrameSrc::Heap) => {
                        free = Some(None);
                        Rvalue::HeapAllocFrame(func.clone())
                    }
                    // R-FrameAlloc names an `Alloc` for every recursive suspending callee.
                    None => {
                        return Err(format!(
                            "a recursive suspending call of `{func}` with no `Alloc` for its frame"
                        ));
                    }
                }
            } else {
                let a = *area.get_or_insert_with(|| new_local(f, MirTy::Ptr));
                if !area_callees.contains(&func) {
                    area_callees.push(func.clone());
                }
                Rvalue::AddrOf(Place::local(a, MirTy::Ptr))
            };
            let fpo = Operand::Place(fp_place.clone());
            let step = |c: Operand| Stmt::StepCall {
                susp,
                dst: dst.clone(),
                code,
                unw,
                func: func.clone(),
                frame: fpo.clone(),
                cancel: c,
                via: None,
            };
            let mut tail_stmts: Vec<Stmt> = at.iter().cloned().collect();
            match free {
                Some(None) => {
                    let size = Place::local(new_local(f, MirTy::Int), MirTy::Int);
                    tail_stmts.push(Stmt::Assign(size.clone(), Rvalue::FrameSize(func.clone())));
                    tail_stmts.push(Stmt::RtCall {
                        dst: None,
                        func: RtFn::FrameFree,
                        args: vec![fpo.clone(), Operand::Place(size)],
                    });
                }
                Some(Some((backing, env))) => tail_stmts.push(Stmt::RtCall {
                    dst: None,
                    func: RtFn::FrameChunkFree,
                    args: [backing, env, fpo.clone()]
                        .into_iter()
                        .chain(chunk_layout())
                        .collect(),
                }),
                None => {}
            }
            let old_term = std::mem::replace(&mut f.blocks[bi].term, Terminator::Unreachable);
            let cont = new_block(f, tail_stmts, old_term);
            let resume = new_block(f, Vec::new(), Terminator::Unreachable);
            forwards.push((resume, func.clone()));
            let suspend = new_block(
                f,
                at.iter().cloned().collect(),
                Terminator::Suspend { resume },
            );
            let branch = Terminator::Branch {
                cond: Operand::local(susp, MirTy::Bool),
                then_bb: suspend,
                else_bb: cont,
                hint: crate::native::mir::BranchHint::None,
            };
            // A frame in the call area is at a fixed place in this frame: the resume takes its
            // address again rather than keep it, so no load of it lies on the resume walk.
            let again = matches!(alloc, Rvalue::AddrOf(_))
                .then(|| Stmt::Assign(fp_place.clone(), alloc.clone()));
            f.blocks[resume.0 as usize] = BasicBlock {
                stmts: (at.into_iter())
                    .chain(again)
                    .chain([step(Operand::local(cancel, MirTy::Bool))])
                    .collect(),
                term: branch.clone(),
            };
            let b = &mut f.blocks[bi];
            b.stmts.extend(pre);
            b.stmts.push(Stmt::Assign(fp_place, alloc));
            b.stmts.push(Stmt::StepStart {
                func: func.clone(),
                frame: fpo.clone(),
                args,
                linked: true,
            });
            b.stmts.push(step(Operand::Fixed(IntTy::I8, STEP_START)));
            b.term = branch;
            at_block = cont.0 as usize;
        }
    }
    Ok((area, area_callees, forwards))
}

/// A foreign entry's calls of a step function (`FnRoles::FOREIGN`, decision 7324): its frame is
/// a local of the entry, started and stepped once to its return or unwind, so the entry stays a
/// plain function a C frame calls. A step that suspends would suspend past the foreign frame,
/// which no checked program does (R-FFI-Unwind clause 1): it halts.
fn drive_foreign_calls(f: &mut MirFn, is_step: NamePred, layouts: &mut Layouts) {
    let mut bi = 0;
    while bi < f.blocks.len() {
        let stmts = &mut f.blocks[bi].stmts;
        let Some(k) = stmts
            .iter()
            .position(|s| fallible_callee(s).is_some_and(is_step))
        else {
            bi += 1;
            continue;
        };
        let rest = stmts.split_off(k + 1);
        let Some(Stmt::Call {
            dst,
            callee: Callee::Fn(func),
            ret,
            args,
        }) = stmts.pop()
        else {
            unreachable!("`fallible_callee` matched a direct call")
        };
        let (code, unw) = match ret {
            RetShape::Fallible { unw } => (None, unw),
            RetShape::WithBody { code, unw } => (Some(code), unw),
            RetShape::Plain => unreachable!("`fallible_callee` matched a fallible call"),
        };
        let fty = MirTy::Struct(layouts.frame(&func));
        let frame = new_local(f, fty);
        let fp = new_local(f, MirTy::Ptr);
        let susp = new_local(f, MirTy::Bool);
        let fpo = Operand::local(fp, MirTy::Ptr);
        let old_term = std::mem::replace(&mut f.blocks[bi].term, Terminator::Unreachable);
        let cont = new_block(f, rest, old_term);
        let past = new_block(
            f,
            Vec::new(),
            Terminator::Halt(Operand::Str(
                "a callback suspended past a foreign frame".into(),
            )),
        );
        let b = &mut f.blocks[bi];
        b.stmts.push(Stmt::Assign(
            Place::local(fp, MirTy::Ptr),
            Rvalue::AddrOf(Place::local(frame, fty)),
        ));
        b.stmts.push(Stmt::StepStart {
            func: func.clone(),
            frame: fpo.clone(),
            args,
            linked: false,
        });
        b.stmts.push(Stmt::StepCall {
            susp,
            dst,
            code,
            unw,
            func,
            frame: fpo,
            cancel: Operand::Bool(false),
            via: None,
        });
        b.term = Terminator::Branch {
            cond: Operand::local(susp, MirTy::Bool),
            then_bb: past,
            else_bb: cont,
            hint: crate::native::mir::BranchHint::ThenCold,
        };
        bi = cont.0 as usize;
    }
}

/// One function on the way from the entry to what makes it a step function
/// (`lay_out_frames`): its name, its roles, and the source position its statements record
/// (`Stmt::Loc`) for its call of the next function on the way, or for its own suspension
/// where the way ends (`None`: it records none there, or it is `FORCED`).
pub struct StepLink {
    pub func: String,
    pub roles: FnRoles,
    pub at: Option<Span>,
}

/// Decides the step functions, rewrites their calls of each other and lays out every frame,
/// from each function's `roles` (`FnRoles`) and the cancel-flag local the lowering made
/// (`MirFn::cancel`). Where `entry`, the instance of the function a binary runs, which nothing
/// resumes, would be a step function, it lays out nothing and answers the way to what makes it one.
pub fn lay_out_frames(
    fns: &mut [MirFn],
    srcs: &HashMap<String, FrameSrc>,
    layouts: &mut Layouts,
    entry: Option<&str>,
) -> Result<Option<Vec<StepLink>>, String> {
    // A closure value reaches an indirect call only from a binding that holds it without its
    // literal, and only one of its own signature: types are monomorphic.
    let indirect: HashSet<(Vec<MirTy>, MirTy)> = (fns.iter())
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.stmts)
        .filter_map(|s| match s {
            Stmt::Call {
                dst,
                callee: Callee::Closure(_),
                args,
                ..
            } => Some((args.iter().map(Operand::ty).collect(), dst.ty)),
            _ => None,
        })
        .collect();
    let reaches_indirect = |f: &MirFn| {
        f.roles.has(FnRoles::ESCAPED) && {
            let ps = f.params[1..].iter();
            let ps = ps.map(|p| f.locals[p.local.0 as usize]).collect();
            indirect.contains(&(ps, f.ret))
        }
    };
    if (fns.iter()).any(|f| f.roles.has(FnRoles::STUB) && reaches_indirect(f)) {
        return Err("an indirect call of a closure with capability parameters".into());
    }
    let n = fns.len();
    let index: HashMap<String, usize> = (0..n).map(|i| (fns[i].name.clone(), i)).collect();
    let callees: Vec<Vec<usize>> = fns
        .iter()
        .map(|f| {
            direct_callees(f)
                .filter_map(|c| index.get(c).copied())
                .collect()
        })
        .collect();
    // A call of a step function makes the caller one; a `StepCall` the caller drives does not,
    // nor does a foreign entry's call, which `drive_foreign_calls` drives.
    let mut callers: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, f) in fns.iter().enumerate() {
        if f.roles.has(FnRoles::FOREIGN) {
            continue;
        }
        for s in f.blocks.iter().flat_map(|b| &b.stmts) {
            if let Some(func) = fallible_callee(s)
                && let Some(&j) = index.get(func)
            {
                callers[j].push(i);
            }
        }
    }
    let mut step: Vec<bool> = fns
        .iter()
        .map(|f| {
            f.roles.has(FnRoles::FORCED)
                || f.blocks
                    .iter()
                    .any(|b| matches!(b.term, Terminator::Suspend { .. }))
        })
        .collect();
    let mut work: Vec<usize> = (0..n).filter(|&i| step[i]).collect();
    // Per step function a call made one, the callee that made it: one made one earlier.
    let mut why: Vec<Option<usize>> = vec![None; n];
    while let Some(j) = work.pop() {
        for &i in &callers[j] {
            if !step[i] {
                step[i] = true;
                why[i] = Some(j);
                work.push(i);
            }
        }
    }
    if let Some(&e) = entry.and_then(|e| index.get(e))
        && step[e]
    {
        return Ok(Some(step_path(fns, &why, e)));
    }
    debug_assert!(
        (0..n).all(|i| !step[i]
            || fns[i].roles.has(FnRoles::MAY_STEP)
            || fns[i].roles.has(FnRoles::FORCED)),
        "a step function the lowering took for one that cannot suspend"
    );
    for f in fns.iter_mut().filter(|f| f.roles.has(FnRoles::FOREIGN)) {
        drive_foreign_calls(f, &|c| index.get(c).is_some_and(|&j| step[j]), layouts);
    }
    // The runtime calls glue through a function pointer, so that glue cannot be a step function:
    // a release whose glue may suspend calls it itself (decision 3590).
    for f in fns.iter() {
        for s in f.blocks.iter().flat_map(|b| &b.stmts) {
            let (drop_fn, what) = match s {
                Stmt::RtCall {
                    func: RtFn::TrackedDestroy | RtFn::PoolDestroy,
                    args,
                    ..
                } => (
                    args.iter().find_map(|a| match a {
                        Operand::FnAddr(glue) => Some(glue),
                        _ => None,
                    }),
                    "drop glue that suspends, run by the runtime",
                ),
                Stmt::Call {
                    callee: Callee::Fn(func),
                    ret: RetShape::Plain,
                    ..
                } => (
                    Some(func),
                    "a step function called as one that cannot suspend",
                ),
                _ => (None, ""),
            };
            if let Some(d) = drop_fn
                && index.get(d).is_some_and(|&j| step[j])
            {
                return Err(what.into());
            }
        }
    }
    for (i, f) in fns.iter().enumerate() {
        if step[i] && f.shape == FnShape::Plain {
            return Err(format!("suspension through `{}`", f.name));
        }
    }
    // A closure value whose function suspends may reach no indirect call (decision 355).
    if (0..n).any(|j| step[j] && reaches_indirect(&fns[j])) {
        return Err("an indirect call of a callback that may suspend".into());
    }

    let step_edges: Vec<Vec<usize>> = (0..n)
        .map(|i| {
            if step[i] {
                (callees[i].iter().copied()).filter(|&j| step[j]).collect()
            } else {
                Vec::new()
            }
        })
        .collect();
    let comp = components(n, &step_edges);
    // A call R-FrameAlloc names takes its frame chunk right before it (`Stmt::FrameChunk`), so
    // it cuts every cycle it lies on: the others' frames are fresh only within a component of
    // the step call graph without those calls, and else sit in their caller's call area.
    let unmarked: Vec<HashSet<usize>> = fns
        .iter()
        .map(|f| {
            let mut out = HashSet::new();
            for b in &f.blocks {
                for (k, s) in b.stmts.iter().enumerate() {
                    let Some(func) = direct_callee(s) else {
                        continue;
                    };
                    let before = b.stmts[..k].last();
                    let marked = fallible_callee(s).is_some() && before.is_some_and(is_chunk_mark);
                    if !marked && let Some(&j) = index.get(func) {
                        out.insert(j);
                    }
                }
            }
            out
        })
        .collect();
    let cut_edges: Vec<Vec<usize>> = (0..n)
        .map(|i| {
            (step_edges[i].iter().copied())
                .filter(|j| unmarked[i].contains(j))
                .collect()
        })
        .collect();
    let cut = components(n, &cut_edges);

    let mut areas: Vec<(Option<LocalId>, Vec<String>)> = vec![(None, Vec::new()); n];
    let mut forwarding: Vec<Vec<(BlockId, String)>> = vec![Vec::new(); n];
    let mut cancel_of: Vec<Option<LocalId>> = vec![None; n];
    for i in 0..n {
        if !step[i] {
            continue;
        }
        let cancel = match fns[i].cancel {
            Some(c) => c,
            None => new_local(&mut fns[i], MirTy::Bool),
        };
        cancel_of[i] = Some(cancel);
        let is_step = |c: &str| index.get(c).is_some_and(|&j| step[j]);
        let recursive = |c: &str| index.get(c).is_some_and(|&j| comp[j] == comp[i]);
        let nested = |c: &str| index.get(c).is_some_and(|&j| cut[j] == cut[i]);
        let (area, callees, fwd) =
            rewrite_calls(&mut fns[i], &is_step, (&recursive, &nested), srcs, cancel)?;
        areas[i] = (area, callees);
        forwarding[i] = fwd;
    }
    fns.iter_mut().for_each(plain_chunks);
    // Per function, whether some start links its frame (`StepStart::linked`) and whether some
    // does not: a drive's body, a task's or a foreign entry's callee reads its state at its
    // first step.
    let (mut linked_start, mut unlinked_start) = (HashSet::new(), HashSet::new());
    for s in fns.iter().flat_map(|f| &f.blocks).flat_map(|b| &b.stmts) {
        if let Stmt::StepStart { func, linked, .. } = s {
            let set = if *linked {
                &mut linked_start
            } else {
                &mut unlinked_start
            };
            set.insert(func.clone());
        }
    }

    // Direct resumption (`mir::Direct`): a drive whose body steps a callee it passes suspensions
    // on for (`forwarding`) and may reach a recursion of such calls resumes the frame its body's
    // last suspension noted. Every function such a chain may reach through those calls
    // (`chained`) notes its own suspensions; each it reaches as a callee (`linked`) gets a direct
    // step, unless it is a task's (stepped through its header) or returns in memory (its result
    // has nowhere to be kept). A chain with no recursion has a depth the program fixes, and
    // stepping it costs less than the notes and indirect calls a direct resume takes, which LLVM
    // cannot inline (decision 10980: bench/iter `yield_linear` took twice the cycles).
    let mut chained = vec![false; n];
    let mut linked = vec![false; n];
    let fwd: Vec<Vec<usize>> = (forwarding.iter())
        .map(|w| {
            (w.iter())
                .filter_map(|(_, c)| index.get(c.as_str()).copied())
                .collect()
        })
        .collect();
    let fcomp = components(n, &fwd);
    let mut callers = vec![Vec::new(); n];
    for (i, cs) in fwd.iter().enumerate() {
        for &j in cs {
            callers[j].push(i);
        }
    }
    let mut work: Vec<usize> = (0..n)
        .filter(|&i| fwd[i].iter().any(|&j| fcomp[j] == fcomp[i]))
        .collect();
    for &i in &work {
        chained[i] = true;
    }
    while let Some(j) = work.pop() {
        for &i in &callers[j] {
            if !chained[i] {
                chained[i] = true;
                work.push(i);
            }
        }
    }
    let mut work: Vec<usize> = (0..n).filter(|&i| chained[i]).collect();
    while let Some(i) = work.pop() {
        for &j in &fwd[i] {
            linked[j] = true;
            if !chained[j] {
                chained[j] = true;
                work.push(j);
            }
        }
    }

    // Callee frames (call areas, nested `with` body frames) are laid out before their callers.
    let mut done = vec![false; n];
    let mut order = Vec::new();
    let frame_of: HashMap<LayoutId, usize> = (0..n)
        .filter(|&i| step[i])
        .map(|i| (layouts.frame(&fns[i].name), i))
        .collect();
    let deps = |f: &MirFn, areas: &[String]| -> Vec<usize> {
        let calls = areas.iter().filter_map(|c| index.get(c).copied());
        let frames = f.locals.iter().filter_map(|l| match *l {
            MirTy::Struct(s) => frame_of.get(&s).copied(),
            _ => None,
        });
        calls.chain(frames).collect()
    };
    fn visit(
        i: usize,
        deps: &dyn Fn(usize) -> Vec<usize>,
        done: &mut [bool],
        order: &mut Vec<usize>,
    ) {
        if done[i] {
            return;
        }
        done[i] = true;
        for j in deps(i) {
            visit(j, deps, done, order);
        }
        order.push(i);
    }
    let deps_of = |i: usize| deps(&fns[i], &areas[i].1);
    for (i, _) in step.iter().enumerate().filter(|(_, s)| **s) {
        visit(i, &deps_of, &mut done, &mut order);
    }

    for i in order {
        if !step[i] {
            continue;
        }
        let (area, area_callees) = &areas[i];
        let f = &mut fns[i];
        if let Some(a) = *area {
            // As large and as aligned as its largest and most aligned callee frame.
            let (size, align) = area_callees
                .iter()
                .map(|c| layouts.type_layout(MirTy::Struct(layouts.frame_id(c))))
                .fold((8, 8), |(s, a), (cs, ca)| (s.max(cs), a.max(ca)));
            let blob = aligned_blob(layouts, size, align);
            let area = layouts.add_struct(format!("area.{}", f.name), blob);
            f.locals[a.0 as usize] = MirTy::Struct(area);
        }
        let cancel = cancel_of[i].expect("a step function has a cancel local");
        let ins = live_in(f);
        let resumes: Vec<BlockId> = f
            .blocks
            .iter()
            .filter_map(|b| match b.term {
                Terminator::Suspend { resume } => Some(resume),
                _ => None,
            })
            .collect();
        let mut in_frame = LocalSet::new(f.locals.len());
        for p in &f.params {
            in_frame.insert(p.local);
        }
        for b in &f.blocks {
            for s in &b.stmts {
                visit_stmt(s, &mut |l, a| {
                    if a == Access::Addr {
                        in_frame.insert(l);
                    }
                });
            }
        }
        for r in &resumes {
            for &l in &ins[r.0 as usize] {
                in_frame.insert(LocalId(l));
            }
        }
        in_frame.remove(cancel);
        // The headers `Layouts::new` laid out: a task's with the program's group field.
        let header = match f.roles.has(FnRoles::TASK) {
            true => LayoutId::TASK_HEADER,
            false => LayoutId::FRAME_HEADER,
        };
        let mut fields = layouts[header].fields().to_vec();
        let mut field_of = vec![None; f.locals.len()];
        for (li, l) in f.locals.iter().enumerate() {
            if in_frame.contains(LocalId(li as u32)) {
                field_of[li] = Some(fields.len());
                // A `Bytes` local keeps its `alloca`'s 16-byte alignment in the frame, as the
                // interpreter counts its base (`storage.rs` `bytes_base`): a field of a 16-aligned
                // blob of its size, which its own accesses read as bytes.
                fields.push(match *l {
                    MirTy::Bytes(n) => MirTy::Struct(layouts.bytes_blob(n)),
                    t => t,
                });
            }
        }
        let notes = chained[i];
        let in_registers = layouts.pass(f.ret) != Pass::Mem && !layouts.page_aligned(f.ret);
        let direct = (linked[i] && !f.roles.has(FnRoles::TASK) && in_registers).then(|| {
            let mut push = |t: MirTy| {
                fields.push(t);
                fields.len() - 1
            };
            let (parent, parent_step) = (push(MirTy::Ptr), push(MirTy::Ptr));
            let mut result = Vec::new();
            if f.shape == FnShape::WithBody {
                result.push(push(MirTy::Int));
            }
            result.push(push(MirTy::Ptr));
            result.push(push(f.ret));
            Direct {
                parent,
                parent_step,
                result,
            }
        });
        // A drive's body and a task are started unlinked (`unlinked_start`), and a frame only
        // the runtime starts has no linked start.
        let stateless = resumes.len() == 1
            && direct.is_none()
            && linked_start.contains(&f.name)
            && !unlinked_start.contains(&f.name);
        let fwd: HashSet<BlockId> = forwarding[i].iter().map(|(b, _)| *b).collect();
        let forwards = resumes.iter().map(|r| fwd.contains(r)).collect();
        let frame = layouts.frame(&f.name);
        layouts.define(frame, Shape::Struct(fields), 1);
        f.step = Some(StepInfo {
            frame,
            field_of,
            resumes,
            cancel,
            forwards,
            notes,
            direct,
            stateless,
        });
    }
    // Every frame size is known now: a chunk frame larger than its chunk, or aligned past it,
    // is one request through the backing pair of its own layout rounded up to whole chunks
    // (`weir_rt_frame_chunk_over`; R-FrameAlloc clause 15).
    for f in fns.iter_mut() {
        for s in f.blocks.iter_mut().flat_map(|b| &mut b.stmts) {
            let Stmt::Assign(dst, rv) = s else { continue };
            let resolved = match rv {
                Rvalue::ChunkFrame { backing, env, func } => {
                    let (size, align) = layouts.type_layout(MirTy::Struct(layouts.frame_id(func)));
                    let (cs, ca) = crate::layout::FRAME_CHUNK;
                    if size <= cs && align <= ca {
                        continue;
                    }
                    let call = Stmt::RtCall {
                        dst: Some(dst.clone()),
                        func: RtFn::FrameChunkOver,
                        args: [backing.clone(), env.clone()]
                            .into_iter()
                            .chain(chunk_layout())
                            .chain([Operand::Int(size as i64), Operand::Int(align as i64)])
                            .collect(),
                    };
                    *s = call;
                    continue;
                }
                // A drive reads what its body's chain noted only where that chain notes.
                Rvalue::Noted { step, body } => {
                    if index
                        .get(body.as_str())
                        .is_some_and(|&j| chained[j] && !forwarding[j].is_empty())
                    {
                        *s = Stmt::IrCall {
                            dst: Some(dst.clone()),
                            func: if *step { IrFn::InnerStep } else { IrFn::Inner },
                            args: Vec::new(),
                        };
                        continue;
                    }
                    Rvalue::Use(Operand::NullPtr)
                }
                Rvalue::FrameSize(func) => {
                    let size = layouts.type_layout(MirTy::Struct(layouts.frame_id(func))).0;
                    Rvalue::Use(Operand::Int(size as i64))
                }
                Rvalue::FrameAlign(func) => {
                    let align = layouts.type_layout(MirTy::Struct(layouts.frame_id(func))).1;
                    Rvalue::Use(Operand::Int(align as i64))
                }
                _ => continue,
            };
            *rv = resolved;
        }
    }
    Ok(None)
}

/// The way from step function `i` to what makes it one, `why` naming per function the callee
/// whose call made it one.
fn step_path(fns: &[MirFn], why: &[Option<usize>], mut i: usize) -> Vec<StepLink> {
    let mut path = Vec::new();
    loop {
        let (f, next) = (&fns[i], why[i]);
        let callee = next.map(|j| fns[j].name.as_str());
        path.push(StepLink {
            func: f.name.clone(),
            roles: f.roles,
            at: source_at(f, callee),
        });
        match next {
            Some(j) => i = j,
            None => return path,
        }
    }
}

/// Where `f`'s first fallible call of `callee` is, or without one its first suspension: the
/// source position its block records before it (`Stmt::Loc`), if any. A function a call made
/// a step function has no suspension of its own (it would have been one from the start).
fn source_at(f: &MirFn, callee: Option<&str>) -> Option<Span> {
    for b in &f.blocks {
        let mut at = None;
        for s in &b.stmts {
            match s {
                Stmt::Loc(span) => at = Some(*span),
                _ if callee.is_some() && fallible_callee(s) == callee => return at,
                _ => {}
            }
        }
        if matches!(b.term, Terminator::Suspend { .. }) {
            return at;
        }
    }
    None
}
