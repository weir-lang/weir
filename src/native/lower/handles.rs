//! What an export's C entry does for the values C has by a handle (R-ExportHandle clause 5): it
//! claims each it is given in the runtime's table (`weir_rt_handle_claim`), takes out those the
//! export takes by value, gives back the others once the body has run, and has the table keep
//! what the export answers.

use super::*;
use crate::check::HandleUse;

/// How C has a handle: its slot's number and generation, 0 of none.
pub(super) const HANDLE: MirTy = MirTy::Fixed(IntTy::U64);

/// A handle claimed until the call returns.
pub(super) struct Lent {
    id: Operand,
    alone: bool,
}

impl LowerCtx<'_, '_> {
    /// Which kind of value the table has `t` as, its declaration's place: a handle of another is
    /// refused.
    fn handle_kind(&self, t: &Ty) -> Operand {
        let Ty::Named(n, ..) = t else {
            unreachable!("a handle is of a struct or an enum")
        };
        let prog = self.idx.program();
        let of = (prog.structs.iter().map(|s| &s.name)).chain(prog.enums.iter().map(|e| &e.name));
        let kind = of.into_iter().position(|m| **m == **n);
        Operand::Int(kind.expect("a declared type") as i64)
    }

    /// What C gives an export for a parameter `t`.
    pub(super) fn c_param(&mut self, t: &Ty, span: Span) -> Res<MirTy> {
        match self.idx.handle(t) {
            Some(_) => Ok(HANDLE),
            None => self.mir_ty(t, span),
        }
    }
}

impl FnBuilder<'_, '_, '_> {
    /// The arguments of export `f`, which C calls `sym`, from what C gives, `given`, and what is
    /// lent of them. All are claimed before any is taken out, so that one value given twice is
    /// met here.
    pub(super) fn taken_from_c(
        &mut self,
        f: &FnDecl,
        sym: &str,
        given: Vec<Operand>,
    ) -> Res<(Vec<Operand>, Vec<Lent>)> {
        let mut args = Vec::with_capacity(given.len());
        let (mut lent, mut taken) = (Vec::new(), Vec::new());
        for (i, (p, id)) in f.params.iter().zip(given).enumerate() {
            let Some((of, how)) = self.cx.idx.handle(&p.ty) else {
                args.push(id);
                continue;
            };
            let alone = how != HandleUse::Shared;
            let kind = self.cx.handle_kind(of);
            let who = Operand::Str(format!("{sym}: `{}`", p.name));
            let claim = vec![id.clone(), kind, Operand::Bool(alone), who];
            let at = self.rt_value(MirTy::Ptr, RtFn::HandleClaim, claim);
            args.push(at.clone());
            match how {
                HandleUse::Owned => taken.push((i, id, at, of)),
                _ => lent.push(Lent { id, alone }),
            }
        }
        for (i, id, at, of) in taken {
            let ty = self.cx.mir_ty(of, f.span)?;
            let block = self.temp_local(MirTy::Ptr, Rvalue::Use(at.clone()));
            let value = Rvalue::Use(Operand::Place(Place::deref(block, ty)));
            args[i] = Operand::local(self.temp_local(ty, value), ty);
            self.rt(None, RtFn::HeapFree, vec![at]);
            self.rt(None, RtFn::HandleEnd, vec![id]);
        }
        Ok((args, lent))
    }

    pub(super) fn give_back(&mut self, lent: Vec<Lent>) {
        for Lent { id, alone } in lent {
            self.rt(None, RtFn::HandleRelease, vec![id, Operand::Bool(alone)]);
        }
    }

    /// The handle by which C has the export's answer `ret`, of the type `t`.
    pub(super) fn given_to_c(&mut self, ret: LocalId, t: &Ty, span: Span) -> Res<Operand> {
        let whole = Place::local(ret, self.cx.mir_ty(t, span)?);
        let (of, maybe) = self.cx.idx.handed(t).expect("an answer by a handle");
        let id = self.new_local(HANDLE);
        let mut value = whole.clone();
        let mut done = None;
        if maybe {
            let MirTy::Struct(e) = whole.ty else {
                unreachable!("an `Option` is a laid-out row")
            };
            let some = (self.cx.variant_layout(e, "Some"))
                .expect("`Option` has `Some`")
                .clone();
            let tag = self.read_tag(whole.clone(), e);
            let want = self.cx.layouts[e].tag_operand(&some);
            let is = self.temp(MirTy::Bool, Rvalue::Binary(BinOp::Eq, tag, want));
            let (has, join) = (self.new_block(), self.new_block());
            let none = Rvalue::Use(Operand::Fixed(IntTy::U64, 0));
            self.assign(Place::local(id, HANDLE), none);
            self.branch(is, has, join);
            self.cur = Some(has);
            let (off, ty) = some.fields[0];
            value = whole.project(PlaceElem::EnumPayload(off, ty));
            done = Some(join);
        }
        let (size, align) = self.cx.idx.layout(of);
        let ty = value.ty;
        let block = self.temp_local(MirTy::Ptr, Rvalue::HeapAlloc { size, align });
        self.assign(Place::deref(block, ty), Rvalue::Use(Operand::Place(value)));
        let kind = self.cx.handle_kind(of);
        let made = vec![Operand::local(block, MirTy::Ptr), kind];
        self.rt(Some(Place::local(id, HANDLE)), RtFn::HandleNew, made);
        if let Some(join) = done {
            self.terminate(Terminator::Goto(join));
            self.cur = Some(join);
        }
        Ok(Operand::local(id, HANDLE))
    }
}
