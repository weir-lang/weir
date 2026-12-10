/-
The muted probe on a suspending clause whose body borrows (S3, decision 3521): its body is a tail
of its `cont` binder (`tailS`) holding a `match &*o` through a borrow parameter `o`, whose arms
bind borrows of `o`'s referent's payloads and end in `resume k(v)` (`v` a literal or a name other
than a payload binder) or `cancel k`. From the clause's entry to its restore the body runs in the
mode `sus` (`bfreeS` code: no `on_abort`, so no guard), each arm of a `match &*o` in the mode `arm`
(`armC` code), where a payload binder may be bound to `&err` (a pattern naming no variant of the
scrutinee, or more binders than payloads) but no name the arm reads is one. `mut_chk`
(MutedClause.lean) reads it beside `mut_chkClause_bf` (a body that borrows nothing) and
`mut_chkClause_cl` (a non-suspending clause's body that borrows).
-/
module

public import KW.Refine.MutedChk

@[expose] public section

namespace KW.Refine
open KW.Check KW.W2

/-! ## A suspending clause's body is `bfreeS` code -/

mutual
/-- W₂ code without `on_abort` is a suspending body's code. -/
theorem bfreeS_w2 : ∀ e : Expr, exprInW2 e = true → hasGuard e = false → bfreeS e = true
  | .let_ _ _ _ a b, h, g => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [hasGuard, Bool.or_eq_false_iff] at g
    simp only [bfreeS, bfreeS_w2 a h.1.2 g.1, bfreeS_w2 b h.2 g.2, Bool.and_self]
  | .seq _ a b, h, g | .bin _ _ a b, h, g => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [hasGuard, Bool.or_eq_false_iff] at g
    simp only [bfreeS, bfreeS_w2 a h.1 g.1, bfreeS_w2 b h.2 g.2, Bool.and_self]
  | .onAbort .., _, g => by simp [hasGuard] at g
  | .if_ _ c t e, h, g => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [hasGuard, Bool.or_eq_false_iff] at g
    simp only [bfreeS, bfreeS_w2 c h.1.1 g.1.1, bfreeS_w2 t h.1.2 g.1.2, bfreeS_w2 e h.2 g.2,
      Bool.and_self]
  | .event _ e, h, g | .abort _ e, h, g => by
    simp only [exprInW2] at h; simp only [hasGuard] at g; simp only [bfreeS, bfreeS_w2 e h g]
  | .call _ _ _ _ args, h, g => by
    simp only [exprInW2, Bool.and_eq_true] at h; simp only [hasGuard] at g
    simp only [bfreeS, bfreeSL_w2 args h.2 g]
  | .perform _ _ _ args, h, g | .variant _ _ _ args, h, g => by
    simp only [exprInW2] at h; simp only [hasGuard] at g; simp only [bfreeS, bfreeSL_w2 args h g]
  | .with_ _ _ _ _ args body, h, g => by
    simp only [exprInW2, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, hb⟩ := h
    simp only [hasGuard, hasGuardL, Bool.false_or] at g
    simp only [bfreeS, bfreeSL, bfreeS_w2 body hb g, Bool.and_self]
  | .match_ _ none x pats bodies, h, g => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [hasGuard, Bool.or_eq_false_iff] at g
    simp only [bfreeS, bfreeS_w2 x h.1.2 g.1, bfreeSL_w2 bodies h.2 g.2, Bool.and_self]
  | .match_ _ (some _) .., h, _ | .resume .., h, _ | .cancel .., h, _ | .assign .., h, _
  | .borrow .., h, _ | .borrowMut .., h, _ | .project .., h, _ | .fieldLit .., h, _
  | .destroyCaps .., h, _ | .queue _, h, _ | .push .., h, _ | .pop .., h, _ | .dropEmpty .., h, _
  | .new .., h, _ => by simp [exprInW2] at h
  | .read .., _, _ | .unit _, _, _ | .int .., _, _ | .bool .., _, _ | .str .., _, _ | .coin _, _, _
  | .structLit .., _, _ | .destroy .., _, _ | .discard .., _, _ | .forget .., _, _ => by
    simp [bfreeS]
theorem bfreeSL_w2 : ∀ es : List Expr, exprsInW2 es = true → hasGuardL es = false → bfreeSL es = true
  | [], _, _ => rfl
  | e :: es, h, g => by
    simp only [exprsInW2, Bool.and_eq_true] at h
    simp only [hasGuardL, Bool.or_eq_false_iff] at g
    simp only [bfreeSL, bfreeS_w2 e h.1 g.1, bfreeSL_w2 es h.2 g.2, Bool.and_self]
end

theorem bfreeS_tailNT {e : Expr} (h : tailNT e = true) (g : hasGuard e = false) : bfreeS e = true := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact bfreeS_w2 e h g
  · obtain ⟨l, q, rfl, -⟩ := derefRead_inv h; simp [bfreeS]

/-- An arm of `match &*o` in tail position is an arm's code, its `cont` binder no binder. -/
theorem armC_of_armS (k : String) (bs : List String) (hk : bs.contains k = false) :
    ∀ e : Expr, armS k bs e = true → armC bs e = true
  | .resume _ k' v, h => by
    simp only [armS, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hv⟩ := h
    cases v with
    | read l q => cases q <;> simp_all [valS, valC, armC]
    | _ => simp_all [valS, valC, armC]
  | .cancel _ k', h => by
    simp only [armS, beq_iff_eq] at h
    subst h; simp only [armC, hk, Bool.not_false]
  | .let_ _ x ann a b, h => by
    simp only [armS, Bool.and_eq_true] at h
    obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := h
    obtain ⟨l', q, rfl, hq⟩ := derefRead_inv h2
    simp only [armC, h1, derefRead, hq, armC_of_armS k bs hk b h3, Bool.and_self]
  | .seq _ a b, h => by
    simp only [armS, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have ha : armC bs a = true := by
      cases a with
      | unit _ => rfl
      | read l q =>
        cases q <;> simp_all [armNT, derefRead, armC]
      | _ => simp [armNT, derefRead] at h1
    simp only [armC, h1, ha, armC_of_armS k bs hk b h2, Bool.and_self]
  | .unit _, h | .int .., h | .bool .., h | .str .., h | .read .., h | .bin .., h
  | .structLit .., h | .destroy .., h | .destroyCaps .., h | .discard .., h | .forget .., h
  | .borrow .., h | .borrowMut .., h | .assign .., h | .call .., h | .perform .., h | .with_ .., h
  | .variant .., h | .onAbort .., h | .abort .., h | .coin _, h | .event .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h | .project .., h | .fieldLit .., h
  | .new .., h | .if_ .., h | .match_ .., h => by simp [armS] at h

theorem armCs_of_armsS (k : String) : ∀ (pats : List Pat) (bodies : List Expr),
    pats.all (fun pat => !pat.binders.any (·.1 == k)) = true → armsS k pats bodies = true →
      armCs pats bodies = true
  | pat :: pats, b :: bodies, hk, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    simp only [armsS, Bool.and_eq_true] at h
    have hk' : (pat.binders.map (·.1)).contains k = false := by
      have := hk.1
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at this
      simp only [List.contains_iff_mem, List.mem_map, Bool.eq_false_iff, ne_eq, not_exists, not_and]
      intro y hy e
      exact this y hy e
    simp only [armCs, armC_of_armS k _ hk' b h.1, armCs_of_armsS k pats bodies hk.2 h.2,
      Bool.and_self]
  | [], _, _, _ | _ :: _, [], _, _ => rfl

mutual
/-- A suspending clause's body without `on_abort` (S3) is `bfreeS` code. -/
theorem bfreeS_tailS (k : String) : ∀ e : Expr, tailS k e = true → hasGuard e = false → bfreeS e = true
  | .resume _ _ v, h, g => by
    simp only [tailS, Bool.and_eq_true] at h; simp only [hasGuard] at g
    simp only [bfreeS, bfreeS_w2 v h.2 g]
  | .cancel .., _, _ => by simp [bfreeS]
  | .let_ _ _ _ a b, h, g => by
    simp only [tailS, Bool.and_eq_true] at h
    simp only [hasGuard, Bool.or_eq_false_iff] at g
    simp only [bfreeS, bfreeS_tailNT h.1.2 g.1, bfreeS_tailS k b h.2 g.2, Bool.and_self]
  | .seq _ a b, h, g => by
    simp only [tailS, Bool.and_eq_true] at h
    simp only [hasGuard, Bool.or_eq_false_iff] at g
    simp only [bfreeS, bfreeS_tailNT h.1 g.1, bfreeS_tailS k b h.2 g.2, Bool.and_self]
  | .if_ _ c t e, h, g => by
    simp only [tailS, Bool.and_eq_true] at h
    simp only [hasGuard, Bool.or_eq_false_iff] at g
    simp only [bfreeS, bfreeS_w2 c h.1.1 g.1.1, bfreeS_tailS k t h.1.2 g.1.2, bfreeS_tailS k e h.2 g.2,
      Bool.and_self]
  | .match_ _ none x pats bodies, h, g => by
    simp only [tailS, Bool.and_eq_true] at h
    simp only [hasGuard, Bool.or_eq_false_iff] at g
    simp only [bfreeS, bfreeS_w2 x h.1.1.2 g.1, bfreeSL_tailsS k bodies h.2 g.2, Bool.and_self]
  | .match_ l (some b) x pats bodies, h, _ => by
    cases b with
    | true => simp [tailS, tailNT, exprInW2, derefRead] at h
    | false =>
      cases x with
      | read lx q =>
        cases q with
        | deref q =>
          cases q with
          | var o =>
            simp only [tailS, Bool.and_eq_true] at h
            obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
            simp only [bfreeS, h1, h2, armCs_of_armsS k pats bodies h3 h4, Bool.and_self]
          | _ => simp [tailS, tailNT, exprInW2, derefRead] at h
        | _ => simp [tailS, tailNT, exprInW2, derefRead] at h
      | _ => simp [tailS, tailNT, exprInW2, derefRead] at h
  | .unit _, h, g | .int .., h, g | .bool .., h, g | .str .., h, g | .read .., h, g | .bin .., h, g
  | .structLit .., h, g | .destroy .., h, g | .destroyCaps .., h, g | .discard .., h, g
  | .forget .., h, g | .borrow .., h, g | .borrowMut .., h, g | .assign .., h, g | .call .., h, g
  | .perform .., h, g | .with_ .., h, g | .variant .., h, g | .onAbort .., h, g | .abort .., h, g
  | .coin _, h, g | .event .., h, g | .queue _, h, g | .push .., h, g | .pop .., h, g
  | .dropEmpty .., h, g | .project .., h, g | .fieldLit .., h, g | .new .., h, g => by
    simp only [tailS] at h; exact bfreeS_tailNT h g
theorem bfreeSL_tailsS (k : String) : ∀ es : List Expr, tailsS k es = true → hasGuardL es = false →
    bfreeSL es = true
  | [], _, _ => rfl
  | e :: es, h, g => by
    simp only [tailsS, Bool.and_eq_true] at h
    simp only [hasGuardL, Bool.or_eq_false_iff] at g
    simp only [bfreeSL, bfreeS_tailS k e h.1 g.1, bfreeSL_tailsS k es h.2 g.2, Bool.and_self]
end

/-! ## The clause -/

section
variable {p : Program} {n : Nat} (ih : MutChk p n)
include ih

set_option maxHeartbeats 16000000 in
/-- A suspending clause whose body borrows (a `match &*o`, S3), in the strict mode it is entered
from: from its entry to its restore it runs in mode `sus`, where what a name is bound to is a type
the mode keeps (`ScpOK`), so its value is (`mut_ok`). -/
theorem mut_chkClause_susp (hw : FragW4R p) (hd : DeclW3 p) (md h cl op i w r o)
    (_hmd : md.strict = true) (hh : mut_hd h) (hcl : cl ∈ h.clauses) (hop : mut_op op)
    (hw' : mut_ok w = true) (hbc : ¬bfree cl.body = true) (hk : W2.kindS cl.kind = true) :
    PS p md (chkClause (n + 1) h cl op i w r o) fun c =>
      (isTailLike cl.kind = false → mut_ok c.ty = true) ∧ ∀ t, c.abortTy = some t → mut_ok t = true := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := ih
  have hum := usesMut_false hw hd
  obtain ⟨-, -, hcb, -, hks2⟩ := hh.2.1 cl hcl
  obtain ⟨kn, -, ht⟩ := hks2 hk
  have hng : hasGuard cl.body = false :=
    Bool.eq_false_iff.mpr fun hg => hbc (clauseB_bfree hcb (.inl hg))
  have hmc : MC (.sus md.hinted) cl.body :=
    ⟨fun e => by simp [Md.strict] at e, fun e => by simp [Md.isCl] at e,
      fun _ => bfreeS_tailS kn _ ht hng, fun _ e => by simp [Md.armBs] at e⟩
  have hhx : md.hinted = false → (Md.sus md.hinted).hinted = false := id
  rw [chkClause]
  refine PSX.ps ?_
  refine psx_bind (PS.x mut_saveUnit) fun saved hsv => ?_
  repeat mutx_have
  refine psx_bind (PS.x mut_get) fun st0 hst0 => ?_
  repeat mutx_have
  refine psx_bind (mut_enterHandlerLocal_x (md' := .sus md.hinted) _ _ _ _ (fun e => by cases e) rfl
    id hw') fun _ _ => ?_
  mutx_tac
  all_goals first
    | exact ⟨fun _ => ‹okm (Md.sus _) _ = true›, fun _ h => mut_abortTy h ‹_›⟩
    | (obtain hb | ⟨hb, -⟩ | ⟨_, _, ⟨h1, -⟩ | ⟨h1, -⟩⟩ :=
        ‹_ = _ ∨ (okm (Md.sus _) _ = true ∧ mut_rk _ = true) ∨ ∃ a ts, _›
       · subst hb; mutx_tac
       · exact Or.inl hb
       -- a W₄ parameter's type is no tracked or pool owner's
       all_goals
         exfalso
         have hw := (hh.2.1 cl hcl).1 _ (List.of_mem_zip ‹_ ∈ cl.params.zip op.params›).1
         generalize (‹Param × Param›).fst.ty = t at h1 hw
         cases t <;> simp_all [CTy.of, W4.tyW4, W2.tyW2])
    | skip

end

end KW.Refine
