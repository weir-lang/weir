//! The fields of a handler instance's `with` frame, by role (`LowerCtx::handler_frame`).

use std::collections::HashMap;

use super::*;
use crate::native::mir::{LayoutId, MirTy};
use crate::syntax::{HandlerDecl, Kind};

/// A field of a handler's `with` frame. Places address fields by the index its layout fixed
/// (`HFrameLayout`), and only these roles produce or read them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum HField<'a> {
    /// A handler state field, by its declared name.
    State(&'a str),
    /// The instance of a Δ_inst capability, by its parameter name.
    Cap(&'a str),
    /// The pool of region `i` of the handler's `state_pools`.
    Pool(usize),
    /// Argument `i` of op `op`, which a `raise` clause's catch at the `with` reads.
    Raise(&'a str, usize),
    /// Which unwind reached the `with` (`tags_unwinds`): the `raise` op's index in the effect
    /// plus one, as `Req` numbers ops, or 0 for a `fallible` clause's `abort`.
    Raised,
    /// The op the suspended body requested.
    Req,
    /// A tail `resume` or `cancel` asked the drive to continue the body.
    Tail,
    /// The tail drive is a `cancel`.
    TCancel,
    /// The body is resumed cancelled.
    Cancel,
    /// The suspension just made was inside `shield`, for an executor that would cancel it.
    Shield,
    /// How many shielded drives this thread was in when it last stepped the body, in a program
    /// that has one (`LowerCtx::shielded_drives`): a suspension made in more is shielded.
    Depth,
    /// The step frame of the body this installation drives: its own body's, which a
    /// task-making handler's drive tells apart from a task's continuation.
    Body,
    /// The task of the table this thread steps innermost, null where it steps none, in a program
    /// that reads it (`slot_group_cancelled`, `tasks::Groups`).
    Running,
    /// The value a resume writes for an op whose result is represented as this type.
    Res(MirTy),
    /// The exit code carried out of a resumed body (the `.exits` layout only).
    Exit,
    /// The `with`'s answer.
    Ans,
}

impl HField<'_> {
    /// Whether the field is the scratch of one drive rather than set once at the `with`: a
    /// frame driven from several threads keeps these per thread (`weir_rt_comm`).
    pub(super) fn per_drive(self) -> bool {
        match self {
            HField::State(_) | HField::Cap(_) | HField::Pool(_) | HField::Body => false,
            HField::Raise(..)
            | HField::Raised
            | HField::Req
            | HField::Tail
            | HField::Running
            | HField::TCancel
            | HField::Cancel
            | HField::Shield
            | HField::Depth
            | HField::Res(_)
            | HField::Exit
            | HField::Ans => true,
        }
    }
}

/// Where each role's field sits in one `with` frame layout, fixed as the layout is built.
#[derive(Clone)]
pub(super) struct HFrameLayout<'p> {
    /// The layout whose comm area this one shares: its own, or the one an `.exits` layout
    /// extends (`LowerCtx::exit_frame_struct`).
    pub(super) base: LayoutId,
    index: HashMap<HField<'p>, usize>,
    /// The resume slots, by result representation (no program name outlives one).
    res: Vec<(MirTy, usize)>,
}

impl HFrameLayout<'_> {
    pub(super) fn index(&self, f: HField<'_>) -> Option<usize> {
        match f {
            HField::Res(t) => self.res.iter().find(|(r, _)| *r == t).map(|&(_, i)| i),
            f => self.index.get(&f).copied(),
        }
    }
}

/// A `with` frame layout under construction: its struct fields and their roles.
pub(super) struct HFrameFields<'p> {
    pub(super) fields: Vec<MirTy>,
    pub(super) layout: HFrameLayout<'p>,
}

impl<'p> HFrameFields<'p> {
    pub(super) fn new(base: LayoutId) -> Self {
        HFrameFields {
            fields: Vec::new(),
            layout: HFrameLayout {
                base,
                index: HashMap::new(),
                res: Vec::new(),
            },
        }
    }

    /// Extends a finished layout, keeping its fields' indices.
    pub(super) fn extend(fields: Vec<MirTy>, layout: HFrameLayout<'p>) -> Self {
        HFrameFields { fields, layout }
    }

    /// Appends field `f`; a resume slot goes through `push_res`.
    pub(super) fn push(&mut self, f: HField<'p>, ty: MirTy) {
        debug_assert!(
            !matches!(f, HField::Res(_)),
            "resume slots are `push_res`'s"
        );
        self.layout.index.insert(f, self.fields.len());
        self.fields.push(ty);
    }

    /// The resume slot of results represented as `ty`, shared by the ops and tables with it.
    pub(super) fn push_res(&mut self, ty: MirTy) {
        if self.layout.res.iter().all(|&(t, _)| t != ty) {
            self.layout.res.push((ty, self.fields.len()));
            self.fields.push(ty);
        }
    }
}

/// Whether unwinds of more than one kind reach `decl`'s `with`, so its frame records which in
/// `HField::Raised`: two `raise` clauses, or one beside a `fallible` clause that may `abort`.
pub(super) fn tags_unwinds(decl: &HandlerDecl) -> bool {
    let count = |k: Kind| decl.clauses.iter().filter(|c| c.kind == k).count();
    let raises = count(Kind::Raise);
    raises > 0 && raises + count(Kind::Fallible) > 1
}

impl<'a, 'p> LowerCtx<'a, 'p> {
    /// The regions, as handler `decl` names them, whose pools its clauses may reach through a
    /// `Gen` handle in its state: the frame holds each pool's address, a clause having only its
    /// frame. A `_` a region owner field owns is that field.
    pub(super) fn state_pools(&self, decl: &HandlerDecl) -> Vec<String> {
        let mut named = Vec::new();
        for f in &decl.fields {
            if self.reaches_gen(&f.ty, &mut HashSet::new()) {
                f.ty.regions(&mut named);
            }
        }
        let owned = decl.fields.iter().any(|f| matches!(f.ty, Ty::Owner(..)));
        let mut seen = HashSet::new();
        named.retain(|r| r != HEAP_REG && !(owned && r == AMBIENT) && seen.insert(r.clone()));
        named
    }

    /// Whether a value of type `ty` reaches a `Gen` handle.
    fn reaches_gen<'t>(&'t self, ty: &'t Ty, seen: &mut HashSet<&'t str>) -> bool {
        if matches!(ty, Ty::Gen(..)) || ty.children().any(|t| self.reaches_gen(t, seen)) {
            return true;
        }
        let Ty::Named(n, ..) = ty else { return false };
        if !seen.insert(n) {
            return false;
        }
        let idx = self.idx;
        let fields = (idx.struct_decl(n).into_iter()).flat_map(|s| s.fields.iter().map(|f| &f.ty));
        let payloads = (idx.enum_decl(n).into_iter()).flat_map(|e| {
            e.variants
                .iter()
                .flat_map(|v| v.fields.iter().map(|(t, _)| t))
        });
        fields.chain(payloads).any(|t| self.reaches_gen(t, seen))
    }

    /// The `with` frame of handler `decl` at `targs` whose answer is `ans`.
    pub(super) fn handler_frame(
        &mut self,
        decl: &'p HandlerDecl,
        targs: &[Ty],
        ans: Option<MirTy>,
    ) -> Res<LayoutId> {
        let key_args: Vec<Ty> = targs.iter().map(Ty::erase_regions).collect();
        let base_name = mangle_inst(&decl.name, &key_args);
        let key = LayoutKey::Handler(base_name.clone(), ans);
        if let Some(id) = self.layouts.get(&key) {
            return Ok(id);
        }
        // A row number cannot start a handler's name, so the answer's frames stay distinct.
        let name = match ans {
            Some(_) => format!("frame.{}.{base_name}", self.layouts.ids().len()),
            None => format!("frame.{base_name}"),
        };
        let id = self.layouts.reserve(Some(key), name);
        let h_sub = subst_for(&decl.tparams, &key_args);
        let mut hf = HFrameFields::new(id);
        for p in &decl.fields {
            let ft = p.ty.subst_ty(&h_sub);
            // A `Bytes` state field is 16-aligned as a `Bytes` local is (`Layouts::bytes_blob`),
            // which the interpreter's address model counts (decision 3871).
            let mty = match self.mir_ty(&ft, p.ty_span)? {
                MirTy::Bytes(n) => MirTy::Struct(self.layouts.bytes_blob(n)),
                t => t,
            };
            hf.push(HField::State(&p.name), mty);
        }
        for cp in &decl.caps {
            hf.push(HField::Cap(&cp.name), MirTy::Ptr);
        }
        for i in 0..self.state_pools(decl).len() {
            hf.push(HField::Pool(i), MirTy::Ptr);
        }
        if let Some(effect) = self.idx.effect_decl(&decl.effect) {
            let mut eff_args: Vec<Ty> = decl
                .effect_args
                .iter()
                .map(|(t, _)| t.subst_ty(&h_sub))
                .collect();
            crate::syntax::fill_type_defaults(&effect.tparams, &mut eff_args);
            let eff_sub = subst_for(&effect.tparams, &eff_args);
            let mut op_rets = Vec::new();
            for op in &effect.ops {
                for (i, p) in op.params.iter().enumerate() {
                    let pt = p.ty.subst_ty(&eff_sub);
                    hf.push(HField::Raise(&op.name, i), self.mir_ty(&pt, p.ty_span)?);
                }
                op_rets.push((op.name.clone(), op.ret.subst_ty(&eff_sub), op.ret_span));
            }
            if self.handler_drives(decl) {
                self.suspend_fields(decl, &op_rets, &mut hf)?;
            }
        }
        if tags_unwinds(decl) {
            hf.push(HField::Raised, MirTy::Int);
        }
        if let Some(aty) = ans {
            hf.push(HField::Ans, aty);
        }
        self.layouts.define(id, Shape::Struct(hf.fields), 1);
        self.hframes.insert(id, hf.layout);
        Ok(id)
    }

    /// `base`'s frame layout with the field an exit carried out of a resumed body uses
    /// (`suspend::DriveCtx::exits`), last: code written against `base` reads the same places.
    pub(super) fn exit_frame_struct(&mut self, base: LayoutId) -> Res<LayoutId> {
        let key = LayoutKey::Exits(base);
        if let Some(id) = self.layouts.get(&key) {
            return Ok(id);
        }
        let Some(layout) = self.hframes.get(&base) else {
            return Err(format!("unknown frame struct `{}`", self.layouts[base].name).into());
        };
        let mut hf = HFrameFields::extend(self.layouts[base].fields().to_vec(), layout.clone());
        hf.push(HField::Exit, MirTy::Int);
        let name = format!("{}.exits", self.layouts[base].name);
        let id = self.layouts.reserve(Some(key), name);
        self.layouts.define(id, Shape::Struct(hf.fields), 1);
        self.hframes.insert(id, hf.layout);
        Ok(id)
    }
    /// The way from capability `cid` to the storage an arena-backed user `Alloc` handler or pool
    /// takes its blocks from, by static identity (its clause is not run): per handler on the
    /// way, its `with` frame layout and that frame's field holding the next capability, and per
    /// pool its backing's environment; then the capability the way ends at.
    pub(super) fn backing_path(&mut self, cid: &CapId) -> Res<(Vec<Hop>, CapId)> {
        let mut path = Vec::new();
        let mut cur = cid.clone();
        loop {
            let next = match &cur {
                CapId::User(inst) => {
                    let decl = (self.idx.handler(&inst.handler))
                        .ok_or_else(|| format!("unknown handler `{}`", inst.handler))?;
                    let Some(j) = inst.caps.iter().position(|c| self.arena_backed(c)) else {
                        break;
                    };
                    let frame = self.handler_frame(decl, &inst.targs, inst.ans)?;
                    let fi = self.hframe_index(frame, HField::Cap(&decl.caps[j].name))?;
                    path.push(Hop::Field(frame, fi));
                    inst.caps[j].clone()
                }
                CapId::PoolAlloc(r) => {
                    let Some(b) = self.pool_backings.get(r).filter(|b| self.arena_backed(b)) else {
                        break;
                    };
                    path.push(Hop::PoolEnv);
                    b.clone()
                }
                _ => break,
            };
            cur = next;
        }
        Ok((path, cur))
    }

    /// Field `f`'s index in `with` frame layout `frame`.
    pub(super) fn hframe_index(&self, frame: LayoutId, f: HField<'_>) -> Res<usize> {
        let name = &self.layouts[frame].name;
        (self.hframes.get(&frame).and_then(|l| l.index(f)))
            .ok_or_else(|| format!("struct `{name}` has no field `{f:?}`").into())
    }

    /// The fields a suspending handler's `with` frame adds: the pending request, the tail-drive
    /// flags (a tail `cancel` sets both), the cancel flag, whether the suspension is shielded,
    /// the shielded drives around the body and one resume slot per op result.
    pub(super) fn suspend_fields(
        &mut self,
        decl: &HandlerDecl,
        eff_ops: &[(String, Ty, Span)],
        hf: &mut HFrameFields<'p>,
    ) -> Res<()> {
        hf.push(HField::Req, MirTy::Int);
        hf.push(HField::Tail, MirTy::Bool);
        hf.push(HField::TCancel, MirTy::Bool);
        hf.push(HField::Cancel, MirTy::Bool);
        hf.push(HField::Shield, MirTy::Bool);
        if !self.shielded_drives.is_empty() {
            hf.push(HField::Depth, MirTy::Int);
        }
        // A task-making handler resumes its table's continuations, of `Slots[T, _]`'s `T`.
        let tables: Vec<(&Ty, Span)> = (decl.fields.iter())
            .filter_map(|f| match &f.ty {
                Ty::Slots(t, _) => Some((&**t, f.ty_span)),
                _ => None,
            })
            .collect();
        if !tables.is_empty() {
            hf.push(HField::Body, MirTy::Ptr);
        }
        if !tables.is_empty() && self.groups.running {
            hf.push(HField::Running, MirTy::Ptr);
        }
        for (t, span) in tables {
            let m = self.mir_ty(t, span)?;
            hf.push_res(m);
        }
        for (op, ret, span) in eff_ops {
            if !decl
                .clauses
                .iter()
                .any(|c| c.op == *op && self.kinds.kind(c).suspends())
            {
                continue;
            }
            let m = self.mir_ty(ret, *span)?;
            hf.push_res(m);
        }
        Ok(())
    }

    /// A `with` of handler `h` is a drive loop: its clauses or `finally` may resume a body.
    pub(super) fn handler_drives(&self, h: &HandlerDecl) -> bool {
        self.kinds.suspends(h) || makes_tasks(h)
    }
}

/// A handler that makes tasks: its state has a `Slots` field (the checker allows one).
pub(super) fn makes_tasks(h: &HandlerDecl) -> bool {
    h.fields.iter().any(|f| matches!(f.ty, Ty::Slots(..)))
}

/// Whether clause `cl` submits a device op, whose completion comes back through `slot_take`: its
/// perform site asks the runtime whether the op was cancelled, and reads its value there unless
/// it is `Unit`'s, from the completion or from what a `resume` in `cl` handed over.
pub(super) fn submits_device_op(cl: &Clause) -> bool {
    crate::check::any_expr(&cl.body, |e| {
        matches!(&e.kind, ExprKind::Call { callee, .. }
            if matches!(Builtin::from_name(callee), Some(Builtin::SlotSubmit)))
    })
}
