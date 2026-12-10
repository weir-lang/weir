/-
A clause body that borrows (decision 3520) is checked in a mode `cl` of its own: `chkClause`
enters it with the clause's fresh context and leaves it at the clause's restore (`PSX`); with the
other cases (`MutedChk`), `mut_chk` by fuel.
-/
module

public import KW.Refine.S3MutedSusp

@[expose] public section

namespace KW.Refine
open KW.Check

section
variable {p : Program} {n : Nat} (ih : MutChk p n)
include ih

set_option maxHeartbeats 16000000 in
/-- A clause whose body borrows (decision 3520): it holds no `on_abort` and is not a `raise` or
suspending clause's (`hks`; a suspending one's is `mut_chkClause_susp`); a `fallible` one's may
hold an `abort` (decision 3750); from its entry to its restore it runs in mode `cl`, where its
locals may carry the error type behind a borrow, and its value reaches no answer (`isTailLike`). -/
theorem mut_chkClause_cl (md h cl op i w r o) (_hmd : md.strict = true) (hh : mut_hd h)
    (hcl : cl ∈ h.clauses) (hop : mut_op op) (hw' : mut_ok w = true) (hbc : ¬bfree cl.body = true)
    (hks : W2.kindS cl.kind = false) (hum : Check.usesMut p = false) :
    PS p md (chkClause (n + 1) h cl op i w r o) fun c =>
      (isTailLike cl.kind = false → mut_ok c.ty = true) ∧ ∀ t, c.abortTy = some t → mut_ok t = true := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := ih
  obtain ⟨-, -, hcb, hks1, -⟩ := hh.2.1 cl hcl
  have hng : hasGuard cl.body = false :=
    Bool.eq_false_iff.mpr fun hg => hbc (clauseB_bfree hcb (.inl hg))
  have hnr : cl.kind ≠ .raise := fun hr => hbc (clauseB_bfree hcb (.inr hr))
  have htl : isTailLike cl.kind = true := by
    revert hks hnr; cases cl.kind <;> simp [isTailLike, W2.kindS]
  have hmc : MC (.cl md.hinted) cl.body :=
    ⟨fun e => by simp [Md.strict] at e, fun _ => ⟨hks1 hks, hng⟩, fun e => by simp [Md.isSus] at e,
      fun _ e => by simp [Md.armBs] at e⟩
  have hhx : md.hinted = false → (Md.cl md.hinted).hinted = false := id
  rw [chkClause]
  refine PSX.ps ?_
  refine psx_bind (PS.x mut_saveUnit) fun saved hsv => ?_
  repeat mutx_have
  refine psx_bind (PS.x mut_get) fun st0 hst0 => ?_
  repeat mutx_have
  refine psx_bind (mut_enterHandlerLocal_x (md' := .cl md.hinted) _ _ _ _
    (fun e => by cases e) rfl id hw') fun _ _ => ?_
  mutx_tac
  all_goals first
    | (obtain hb | ⟨hb, -⟩ | ⟨_, _, ⟨h1, -⟩ | ⟨h1, -⟩⟩ :=
        ‹_ = _ ∨ (okm (Md.cl _) _ = true ∧ mut_rk _ = true) ∨ ∃ a ts, _›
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

/-- The expression checker's mutual block by fuel, in each mode on its code (`MutChk`). -/
theorem mut_chk {p : Program} (hw : FragW4R p) (hd : DeclW3 p) : ∀ n, MutChk p n
  | 0 => mut_chk_zero
  | n + 1 =>
    have ih := mut_chk hw hd n
    ⟨mut_chkExpr_succ ih, mut_chkChain_succ ih, mut_chkBlock_succ ih, mut_chkArgs_succ ih,
      mut_chkKind_succ ih hw hd, mut_chkWith_succ ih hw hd, mut_chkClauses_succ ih,
      fun md h cl op i w r o hmd hh hcl hop hw' => by
        by_cases hbc : bfree cl.body = true
        · exact mut_chkClause_bf ih md h cl op i w r o hmd hh hcl hop hw' hbc (usesMut_false hw hd)
        · cases hk : W2.kindS cl.kind
          · exact mut_chkClause_cl ih md h cl op i w r o hmd hh hcl hop hw' hbc hk
              (usesMut_false hw hd)
          · exact mut_chkClause_susp ih hw hd md h cl op i w r o hmd hh hcl hop hw' hbc hk,
      fun md h fb info i w r hmd hh hfb hw' =>
        mut_chkFinally_succ ih md h fb info i w r hmd hh hfb hw' (usesMut_false hw hd),
      mut_precheck_succ ih hd⟩

end KW.Refine
