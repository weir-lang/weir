//! `note_literal` and `note_let`: what every check records of the nodes a run or native lowering
//! reads (`Literals`): each unsuffixed literal's fixed width, each `with` and `loop` type, each
//! array literal's and `array_repeat`'s element type, and each `let`'s type and owner region.

use super::*;

/// Records the type `ty` an instance check gave `e`. An unsuffixed literal: a fixed width is its
/// width (R-IntLit, decision 392), any other type forgets an earlier one. A `with`, `canon`
/// installation or `loop`: its type, which lowering reads before it lowers the body. An array
/// literal or `array_repeat` call: its element type, whose layout a run gives the elements. Each
/// check keeps these in its memo entry (`Checker::literals`), so a reused check still gives them
/// (`Report::literals`, which the accepted program's `Index` reads).
pub(super) fn note_literal(lits: &mut Literals, e: &Expr, ty: &Ty) {
    match e.kind {
        ExprKind::Int(_) | ExprKind::IntLit(_, None) => match ty {
            Ty::Fixed(it) => lits.widths.insert(e.id, *it),
            _ => lits.widths.remove(&e.id),
        },
        ExprKind::FloatLit(_, None) => {
            if *ty == Ty::Float(FloatTy::F32) {
                lits.f32s.insert(e.id);
            } else {
                lits.f32s.remove(&e.id);
            }
            None
        }
        ExprKind::With { .. } | ExprKind::WithCanon { .. } | ExprKind::Loop(..) => {
            lits.exprs.insert(e.id, ty.clone());
            None
        }
        // A path that never makes the array (`!`) or an error records none.
        ExprKind::ArrayLit(_) | ExprKind::Call { .. } if makes_array(e) => {
            if let Ty::Array(_, t) = ty {
                lits.elems.insert(e.id, (**t).clone());
            }
            None
        }
        // A `ptr_offset` or `ptr_tag` call: its pointee, whose slots a run steps a pointer with
        // no provenance by, and whose alignment frees a foreign pointer's mark bits, as native
        // code does (decision 15355).
        ExprKind::Call { ref callee, .. }
            if matches!(
                Builtin::from_name(callee),
                Some(Builtin::Raw(RawOp::PtrOffset | RawOp::PtrTag))
            ) =>
        {
            if let Ty::Ptr(_, t) = ty {
                lits.elems.insert(e.id, (**t).clone());
            }
            None
        }
        _ => None,
    };
}

/// Whether `e` makes an array of its own elements: a literal or an `array_repeat` call.
fn makes_array(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::ArrayLit(_) => true,
        ExprKind::Call { callee, .. } => {
            Builtin::from_name(callee) == Some(Builtin::Array(ArrayOp::Repeat))
        }
        _ => false,
    }
}

impl Checker<'_> {
    /// Records the type of the local `id` the `let` initialised by `init` binds, and the region
    /// of the owner it binds, outside a ghost check.
    pub(super) fn note_let(&mut self, ctx: &Ctx, id: usize, init: &Expr) {
        if self.mute > 0 {
            return;
        }
        let lits = &mut self.literals;
        if let Some(r) = &ctx.locals[id].region {
            lits.lets.insert(init.id, r.name().to_string());
        }
        // An owner binder's brand is the region it binds, which its own annotation cannot
        // name: written, the type is unbranded and the binder keeps the init's (R-Owner).
        let ty = match ctx.locals[id].ty() {
            Ty::Owner(c, Some(_), ts) => Cow::Owned(Ty::Owner(*c, None, ts.clone())),
            t => Cow::Borrowed(t),
        };
        lits.let_ty(init.id, Some(&ty));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn expr(kind: ExprKind, local: u32) -> Expr {
        Expr {
            kind,
            span: Span::default(),
            id: ExprId {
                item: ItemId::FILE,
                local,
            },
        }
    }

    fn block() -> Block {
        Block {
            stmts: Vec::new(),
            tail: None,
            span: Span::default(),
            end: Span::default(),
            id: BlockId::default(),
        }
    }

    /// A `with` and a `loop` type is recorded (the native lowering reads both), not other
    /// nodes'. The native-only consumer has no corpus form.
    #[test]
    fn a_with_or_loop_type_is_recorded_and_other_nodes_are_not() {
        let mut lits = Literals::default();
        let lp = expr(ExprKind::Loop(None, block()), 1);
        note_literal(&mut lits, &lp, &Ty::Int);
        assert_eq!(lits.exprs.get(&lp.id), Some(&Ty::Int));
        let w = expr(
            ExprKind::With {
                cap: "c".into(),
                handler: "H".into(),
                handler_span: Span::default(),
                targs: Vec::new(),
                caps: Vec::new(),
                args: Vec::new(),
                body: block(),
            },
            2,
        );
        note_literal(&mut lits, &w, &Ty::Bool);
        assert_eq!(lits.exprs.get(&w.id), Some(&Ty::Bool));
        let other = expr(ExprKind::Int(1), 3);
        note_literal(&mut lits, &other, &Ty::Int);
        assert_eq!(lits.exprs.len(), 2);
    }

    /// The check records the region a `let` owner binds, by its initialiser, which the `with`
    /// and `loop` types lowering reads name it by. The native-only consumer has no corpus form.
    #[test]
    fn a_let_owner_region_is_recorded_for_lowering() {
        let src = "fn main[al: Alloc]() -> Int { let a = arena[al](); with a { 1 } }";
        let an = crate::Analysis::new("t.w", src);
        let idx = an.accepted().expect("accepted");
        let main = (idx.program().fns.iter())
            .find(|f| f.name == "main")
            .expect("main");
        let Some(Stmt::Let { init, .. }) = main.body.stmts.first() else {
            panic!("a `let` first")
        };
        assert_eq!(idx.binder_region(init), Some("a"));
    }

    /// An unsuffixed literal at a fixed width is recorded for `Index::literal`, a later note at
    /// another type forgets it, and other nodes are not recorded.
    #[test]
    fn a_fixed_width_literal_is_recorded_until_retyped() {
        let mut lits = Literals::default();
        let lit = expr(ExprKind::Int(1), 4);
        note_literal(&mut lits, &lit, &Ty::Fixed(IntTy::U8));
        assert_eq!(lits.widths.get(&lit.id), Some(&IntTy::U8));
        note_literal(&mut lits, &lit, &Ty::Int);
        assert_eq!(lits.widths.get(&lit.id), None);
        let lp = expr(ExprKind::Loop(None, block()), 5);
        note_literal(&mut lits, &lp, &Ty::Fixed(IntTy::U8));
        assert!(lits.widths.is_empty());
    }
}
