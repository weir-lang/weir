//! What a MIR statement or terminator does to its function's locals, which functions it names
//! other than as a direct callee, and where its terminator goes: the walks the frame pass's
//! liveness and the shape and tail passes (`unwind.rs`, `tails.rs`) share.

use crate::native::mir::{
    BlockId, Callee, LocalId, MirFn, Operand, Place, RetShape, Rvalue, Stmt, Terminator,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    Use,
    /// Written whole.
    Def,
    /// Its address taken by `Rvalue::AddrOf`: it may be read or written through that pointer.
    Addr,
    /// Its address lent to one runtime call (`Operand::Addr`), which may write through it.
    Lend,
}

/// How a function is named as a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FnUse {
    /// `Operand::FnAddr`: an address the runtime or a frame's backing calls.
    Addr,
    /// `Rvalue::Closure`: a closure value's function, which an indirect call may run.
    Closure,
}

/// What a walk reports: each access to a local, and each function named as a value, whose
/// address escapes.
pub trait Visit {
    fn local(&mut self, l: LocalId, a: Access);
    fn func(&mut self, _name: &str, _how: FnUse) {}
}

impl<F: FnMut(LocalId, Access)> Visit for F {
    fn local(&mut self, l: LocalId, a: Access) {
        self(l, a)
    }
}

fn place(p: &Place, def: bool, v: &mut impl Visit) {
    v.local(
        p.local,
        if def && p.proj.is_empty() {
            Access::Def
        } else {
            Access::Use
        },
    );
}

fn operand(o: &Operand, v: &mut impl Visit) {
    match o {
        // A place lent to one runtime call may be written through its address there.
        Operand::Place(p) | Operand::Addr(p) => {
            let lent = matches!(o, Operand::Addr(_));
            place(p, false, v);
            if lent {
                v.local(p.local, Access::Lend);
            }
        }
        Operand::FnAddr(name) => v.func(name, FnUse::Addr),
        _ => {}
    }
}

fn operands<'a>(os: impl IntoIterator<Item = &'a Operand>, v: &mut impl Visit) {
    for o in os {
        operand(o, v);
    }
}

/// Every local `s` reads, writes whole, or takes the address of. Writes are reported after
/// reads, so a statement reading and writing one local keeps it live before it.
pub fn visit_stmt(s: &Stmt, v: &mut impl Visit) {
    match s {
        Stmt::Loc(_) | Stmt::SpinHint | Stmt::Fence { .. } => {}
        Stmt::Prefetch { ptr, .. } => operand(ptr, v),
        Stmt::Assign(dst, rv) => {
            match rv {
                Rvalue::Use(o) | Rvalue::Convert(_, _, _, o) => operand(o, v),
                Rvalue::AddrOf(p) => v.local(p.local, Access::Addr),
                Rvalue::Binary(_, a, b)
                | Rvalue::Proved(_, a, b)
                | Rvalue::SaturatingArith(_, _, a, b) => operands([a, b], v),
                Rvalue::SelectUnpredictable(c, a, b) => operands([c, a, b], v),
                Rvalue::Aggregate(os)
                | Rvalue::Float(_, _, os)
                | Rvalue::Simd { args: os, .. }
                | Rvalue::Bits(_, _, os) => operands(os, v),
                Rvalue::Closure { func, env } => {
                    v.func(func, FnUse::Closure);
                    operand(env, v);
                }
                Rvalue::PtrAdd(a, b)
                | Rvalue::PtrAlignOffset(a, b)
                | Rvalue::PtrIndex {
                    ptr: a, index: b, ..
                } => operands([a, b], v),
                Rvalue::PtrTag { ptr, tag, .. } => operands([ptr, tag], v),
                Rvalue::PtrTagOf(o, _)
                | Rvalue::PtrIsNull(o, _)
                | Rvalue::PtrFromAddr(o)
                | Rvalue::PtrAddr(o) => operand(o, v),
                Rvalue::SizeOf { count, .. } => operand(count, v),
                Rvalue::PtrLoad(_, o) => operand(o, v),
                Rvalue::ArenaAlloc { arena: o, .. } | Rvalue::PoolAlloc { pool: o, .. } => {
                    operand(o, v)
                }
                Rvalue::ChunkFrame { backing, env, .. } => operands([backing, env], v),
                Rvalue::ArenaAllocBytes {
                    arena,
                    bytes,
                    align,
                } => operands([arena, bytes, align], v),
                Rvalue::HeapAllocBytes { bytes, align } => operands([bytes, align], v),
                Rvalue::ZeroInit(_)
                | Rvalue::ConstData(_)
                | Rvalue::HeapAlloc { .. }
                | Rvalue::HeapAllocFrame(_)
                | Rvalue::CpuHas(_)
                | Rvalue::IsaLevelIs { .. }
                | Rvalue::FrameSize(_)
                | Rvalue::FrameAlign(_)
                | Rvalue::Noted { .. } => {}
            }
            place(dst, true, v);
        }
        Stmt::OverflowArith {
            lhs,
            rhs,
            val_dst,
            ovf_dst,
            ..
        } => {
            operands([lhs, rhs], v);
            place(val_dst, true, v);
            place(ovf_dst, true, v);
        }
        Stmt::DivRem { lhs, rhs, dst, .. } => {
            operands([lhs, rhs], v);
            place(dst, true, v);
        }
        Stmt::Bitwise { lhs, rhs, dst, .. } => {
            operands([lhs, rhs], v);
            place(dst, true, v);
        }
        Stmt::TryFromCheck {
            arg,
            ok_dst,
            val_dst,
            ..
        } => {
            operand(arg, v);
            place(ok_dst, true, v);
            place(val_dst, true, v);
        }
        Stmt::PtrStore { ptr, val } | Stmt::SimdStore { ptr, val } => operands([ptr, val], v),
        Stmt::MemMove { dst, src, len, .. } => operands([dst, src, len], v),
        Stmt::PoolCheck {
            pool,
            handle,
            ok_dst,
            ptr_dst,
        }
        | Stmt::PoolFree {
            pool,
            handle,
            ok_dst,
            ptr_dst,
        } => {
            operands([pool, handle], v);
            place(ok_dst, true, v);
            place(ptr_dst, true, v);
        }
        Stmt::AtomicMemLoad { ptr, dst, .. } => {
            operand(ptr, v);
            place(dst, true, v);
        }
        Stmt::AtomicMemStore { ptr, val, .. } => operands([ptr, val], v),
        Stmt::AtomicRmw { ptr, val, dst, .. } => {
            operands([ptr, val], v);
            place(dst, true, v);
        }
        Stmt::AtomicCmpXchg {
            ptr,
            expected,
            new,
            val_dst,
            ok_dst,
            ..
        } => {
            operands([ptr, expected, new], v);
            place(val_dst, true, v);
            place(ok_dst, true, v);
        }
        Stmt::Call {
            dst,
            callee,
            ret,
            args,
        } => {
            if let Callee::Closure(c) = callee {
                operand(c, v);
            }
            operands(args, v);
            place(dst, true, v);
            match *ret {
                RetShape::Plain => {}
                RetShape::Fallible { unw } => v.local(unw, Access::Def),
                RetShape::WithBody { code, unw } => {
                    v.local(code, Access::Def);
                    v.local(unw, Access::Def);
                }
            }
        }
        Stmt::StepStart { frame, args, .. } => {
            operand(frame, v);
            operands(args, v);
        }
        Stmt::StepCall {
            susp,
            dst,
            code,
            unw,
            frame,
            cancel,
            via,
            ..
        } => {
            operands([frame, cancel].into_iter().chain(via), v);
            place(dst, true, v);
            v.local(*susp, Access::Def);
            if let Some(c) = code {
                v.local(*c, Access::Def);
            }
            v.local(*unw, Access::Def);
        }
        Stmt::RtCall { dst, args, .. } | Stmt::IrCall { dst, args, .. } => {
            operands(args, v);
            if let Some(d) = dst {
                place(d, true, v);
            }
        }
        Stmt::FrameChunk { dst, backing, env } => {
            operands([backing, env], v);
            v.local(*dst, Access::Def);
        }
    }
}

pub fn visit_term(t: &Terminator, v: &mut impl Visit) {
    match t {
        Terminator::Branch { cond, .. } => operand(cond, v),
        Terminator::Switch { discr, .. } => operand(discr, v),
        Terminator::Return {
            exit_code,
            unw,
            val,
        } => {
            operands(exit_code.iter().chain(unw).chain(val), v);
        }
        Terminator::Halt(o) | Terminator::Unwind(o) => operand(o, v),
        Terminator::Fatal { msg, at } => operands([msg, at], v),
        Terminator::FatalBounds { index, len, at } => operands([index, len, at], v),
        Terminator::FatalDetail { msg, ptr, len, at } => operands([msg, ptr, len, at], v),
        Terminator::Goto(_) | Terminator::Unreachable | Terminator::Suspend { .. } => {}
    }
}

fn operand_mut(o: &mut Operand, f: &mut impl FnMut(&mut LocalId)) {
    if let Operand::Place(p) | Operand::Addr(p) = o {
        f(&mut p.local);
    }
}

fn operands_mut<'a>(
    os: impl IntoIterator<Item = &'a mut Operand>,
    f: &mut impl FnMut(&mut LocalId),
) {
    for o in os {
        operand_mut(o, f);
    }
}

/// Each local field of `s`, the ones `visit_stmt` reports, to be rewritten by `f`.
pub fn stmt_locals_mut(s: &mut Stmt, f: &mut impl FnMut(&mut LocalId)) {
    match s {
        Stmt::Loc(_) | Stmt::SpinHint | Stmt::Fence { .. } => {}
        Stmt::Prefetch { ptr, .. } => operand_mut(ptr, f),
        Stmt::Assign(dst, rv) => {
            match rv {
                Rvalue::Use(o)
                | Rvalue::Convert(_, _, _, o)
                | Rvalue::PtrTagOf(o, _)
                | Rvalue::PtrIsNull(o, _)
                | Rvalue::PtrFromAddr(o)
                | Rvalue::PtrAddr(o)
                | Rvalue::SizeOf { count: o, .. }
                | Rvalue::PtrLoad(_, o)
                | Rvalue::ArenaAlloc { arena: o, .. }
                | Rvalue::PoolAlloc { pool: o, .. }
                | Rvalue::Closure { env: o, .. } => operand_mut(o, f),
                Rvalue::AddrOf(p) => f(&mut p.local),
                Rvalue::Binary(_, a, b)
                | Rvalue::Proved(_, a, b)
                | Rvalue::SaturatingArith(_, _, a, b)
                | Rvalue::PtrAdd(a, b)
                | Rvalue::PtrAlignOffset(a, b)
                | Rvalue::PtrIndex {
                    ptr: a, index: b, ..
                }
                | Rvalue::PtrTag { ptr: a, tag: b, .. }
                | Rvalue::ChunkFrame {
                    backing: a, env: b, ..
                }
                | Rvalue::HeapAllocBytes { bytes: a, align: b } => operands_mut([a, b], f),
                Rvalue::SelectUnpredictable(a, b, c)
                | Rvalue::ArenaAllocBytes {
                    arena: a,
                    bytes: b,
                    align: c,
                } => operands_mut([a, b, c], f),
                Rvalue::Aggregate(os)
                | Rvalue::Float(_, _, os)
                | Rvalue::Simd { args: os, .. }
                | Rvalue::Bits(_, _, os) => operands_mut(os, f),
                Rvalue::ZeroInit(_)
                | Rvalue::ConstData(_)
                | Rvalue::HeapAlloc { .. }
                | Rvalue::HeapAllocFrame(_)
                | Rvalue::CpuHas(_)
                | Rvalue::IsaLevelIs { .. }
                | Rvalue::FrameSize(_)
                | Rvalue::FrameAlign(_)
                | Rvalue::Noted { .. } => {}
            }
            f(&mut dst.local);
        }
        Stmt::OverflowArith {
            lhs,
            rhs,
            val_dst: d,
            ovf_dst: e,
            ..
        } => {
            operands_mut([lhs, rhs], f);
            f(&mut d.local);
            f(&mut e.local);
        }
        Stmt::DivRem { lhs, rhs, dst, .. } | Stmt::Bitwise { lhs, rhs, dst, .. } => {
            operands_mut([lhs, rhs], f);
            f(&mut dst.local);
        }
        Stmt::TryFromCheck {
            arg,
            ok_dst,
            val_dst,
            ..
        } => {
            operand_mut(arg, f);
            f(&mut ok_dst.local);
            f(&mut val_dst.local);
        }
        Stmt::PtrStore { ptr, val }
        | Stmt::SimdStore { ptr, val }
        | Stmt::AtomicMemStore { ptr, val, .. } => operands_mut([ptr, val], f),
        Stmt::MemMove { dst, src, len, .. } => operands_mut([dst, src, len], f),
        Stmt::PoolCheck {
            pool,
            handle,
            ok_dst,
            ptr_dst,
        }
        | Stmt::PoolFree {
            pool,
            handle,
            ok_dst,
            ptr_dst,
        } => {
            operands_mut([pool, handle], f);
            f(&mut ok_dst.local);
            f(&mut ptr_dst.local);
        }
        Stmt::AtomicMemLoad { ptr, dst, .. } => {
            operand_mut(ptr, f);
            f(&mut dst.local);
        }
        Stmt::AtomicRmw { ptr, val, dst, .. } => {
            operands_mut([ptr, val], f);
            f(&mut dst.local);
        }
        Stmt::AtomicCmpXchg {
            ptr,
            expected,
            new,
            val_dst,
            ok_dst,
            ..
        } => {
            operands_mut([ptr, expected, new], f);
            f(&mut val_dst.local);
            f(&mut ok_dst.local);
        }
        Stmt::Call {
            dst,
            callee,
            ret,
            args,
        } => {
            if let Callee::Closure(c) = callee {
                operand_mut(c, f);
            }
            operands_mut(args, f);
            f(&mut dst.local);
            match ret {
                RetShape::Plain => {}
                RetShape::Fallible { unw } => f(unw),
                RetShape::WithBody { code, unw } => {
                    f(code);
                    f(unw);
                }
            }
        }
        Stmt::StepStart { frame, args, .. } => {
            operand_mut(frame, f);
            operands_mut(args, f);
        }
        Stmt::StepCall {
            susp,
            dst,
            code,
            unw,
            frame,
            cancel,
            via,
            ..
        } => {
            operands_mut([frame, cancel].into_iter().chain(via), f);
            f(&mut dst.local);
            f(susp);
            if let Some(c) = code {
                f(c);
            }
            f(unw);
        }
        Stmt::RtCall { dst, args, .. } | Stmt::IrCall { dst, args, .. } => {
            operands_mut(args, f);
            if let Some(d) = dst {
                f(&mut d.local);
            }
        }
        Stmt::FrameChunk { dst, backing, env } => {
            operands_mut([backing, env], f);
            f(dst);
        }
    }
}

/// Each local field of `t`, the ones `visit_term` reports, to be rewritten by `f`.
pub fn term_locals_mut(t: &mut Terminator, f: &mut impl FnMut(&mut LocalId)) {
    match t {
        Terminator::Branch { cond: o, .. }
        | Terminator::Switch { discr: o, .. }
        | Terminator::Halt(o)
        | Terminator::Unwind(o) => operand_mut(o, f),
        Terminator::Return {
            exit_code,
            unw,
            val,
        } => operands_mut(exit_code.iter_mut().chain(unw).chain(val), f),
        Terminator::Fatal { msg, at } => operands_mut([msg, at], f),
        Terminator::FatalBounds { index, len, at } => operands_mut([index, len, at], f),
        Terminator::FatalDetail { msg, ptr, len, at } => operands_mut([msg, ptr, len, at], f),
        Terminator::Goto(_) | Terminator::Unreachable | Terminator::Suspend { .. } => {}
    }
}

/// The blocks `t` continues at; a `Suspend`'s resumed block is entered from the step's entry,
/// not from here.
pub fn successors(t: &Terminator) -> Vec<BlockId> {
    match t {
        Terminator::Goto(b) => vec![*b],
        Terminator::Branch {
            then_bb, else_bb, ..
        } => vec![*then_bb, *else_bb],
        Terminator::Switch {
            targets, otherwise, ..
        } => targets
            .iter()
            .map(|(_, b)| *b)
            .chain([*otherwise])
            .collect(),
        Terminator::Suspend { .. }
        | Terminator::Return { .. }
        | Terminator::Halt(_)
        | Terminator::Fatal { .. }
        | Terminator::FatalBounds { .. }
        | Terminator::FatalDetail { .. }
        | Terminator::Unwind(_)
        | Terminator::Unreachable => Vec::new(),
    }
}

/// Each block `t` continues at, resumes included, to be rewritten by `f`.
pub fn targets_mut(t: &mut Terminator, mut f: impl FnMut(&mut BlockId)) {
    match t {
        Terminator::Goto(b) | Terminator::Suspend { resume: b } => f(b),
        Terminator::Branch {
            then_bb, else_bb, ..
        } => {
            f(then_bb);
            f(else_bb);
        }
        Terminator::Switch {
            targets, otherwise, ..
        } => {
            for (_, b) in targets.iter_mut() {
                f(b);
            }
            f(otherwise);
        }
        Terminator::Return { .. }
        | Terminator::Halt(_)
        | Terminator::Fatal { .. }
        | Terminator::FatalBounds { .. }
        | Terminator::FatalDetail { .. }
        | Terminator::Unwind(_)
        | Terminator::Unreachable => {}
    }
}

/// `f` without the blocks neither its entry nor a resumption of its frame reaches, the rest
/// renumbered in order (the entry stays `bb0`); per block it had, whether it kept it.
pub fn remove_unreached(f: &mut MirFn) -> Vec<bool> {
    let n = f.blocks.len();
    let mut reached = vec![false; n];
    let mut stack = vec![BlockId(0)];
    if let Some(st) = &f.step {
        stack.extend(st.resumes.iter().copied());
    }
    for b in &f.blocks {
        if let Terminator::Suspend { resume } = b.term {
            stack.push(resume);
        }
    }
    while let Some(b) = stack.pop() {
        let i = b.0 as usize;
        if !reached[i] {
            reached[i] = true;
            stack.extend(successors(&f.blocks[i].term));
        }
    }
    if reached.iter().all(|&r| r) {
        return reached;
    }
    let mut new_id = vec![u32::MAX; n];
    let mut next = 0;
    for (i, &r) in reached.iter().enumerate() {
        if r {
            new_id[i] = next;
            next += 1;
        }
    }
    let map = |b: &mut BlockId| b.0 = new_id[b.0 as usize];
    let blocks = std::mem::take(&mut f.blocks);
    for (mut b, &r) in blocks.into_iter().zip(&reached) {
        if r {
            targets_mut(&mut b.term, map);
            f.blocks.push(b);
        }
    }
    if let Some(st) = &mut f.step {
        for r in &mut st.resumes {
            map(r);
        }
    }
    reached
}

/// Per local of `f`, the block it is a temporary of: every access to it is in that block, the
/// first a whole write, and no pointer to it is taken or lent; never a parameter or the step
/// cancel flag. Its value lives inside that block alone.
pub fn block_temps(f: &MirFn) -> Vec<Option<u32>> {
    // `None`: unseen; `Some(Some(b))`: a temporary of `b` so far; `Some(None)`: none.
    let mut seen: Vec<Option<Option<u32>>> = vec![None; f.locals.len()];
    for (bi, b) in f.blocks.iter().enumerate() {
        let bi = bi as u32;
        let mut note = |l: LocalId, a: Access| {
            let s = &mut seen[l.0 as usize];
            let lent = matches!(a, Access::Addr | Access::Lend);
            *s = Some(match *s {
                None => (a == Access::Def).then_some(bi),
                Some(Some(x)) => (x == bi && !lent).then_some(x),
                Some(None) => None,
            });
        };
        for s in &b.stmts {
            visit_stmt(s, &mut note);
        }
        visit_term(&b.term, &mut note);
    }
    let mut out: Vec<Option<u32>> = seen.into_iter().map(Option::flatten).collect();
    for p in &f.params {
        out[p.local.0 as usize] = None;
    }
    if let Some(c) = f.cancel {
        out[c.0 as usize] = None;
    }
    out
}
