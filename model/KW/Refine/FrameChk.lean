/-
`Fr` of the expression checker's mutual block, by fuel.
-/
module

public import KW.Refine.Frame

@[expose] public section

namespace KW.Refine
open KW.Check

set_option hygiene false in
/-- The fuel induction's hypotheses, by the names `fr_chk` gives them. -/
macro "fr_ih" : tactic => `(tactic| first | apply i1 | apply i2 | apply i3 | apply i4 | apply i5 | apply i6 | apply i7 | apply i8 | apply i9 | apply i10)
macro_rules | `(tactic| fr_atom) => `(tactic| fr_ih)
-- `split` exceeds simp's step limit on `chkWith`'s large `if`s.
fr_register fr_ite

set_option hygiene false in
set_option maxHeartbeats 4000000 in
theorem fr_chkVariant (chk : Expr → M Info) (i1 : ∀ e, Fr (chk e)) (l v b as) :
    Fr (chkVariant chk l v b as) := by
  unfold chkVariant; fr_tac

set_option hygiene false in
set_option maxHeartbeats 4000000 in
theorem fr_chkFieldLit (chk : Expr → M Info) (i1 : ∀ e, Fr (chk e)) (l s fs as) :
    Fr (chkFieldLit chk l s fs as) := by
  unfold chkFieldLit; fr_tac

set_option hygiene false in
theorem fr_matchScrut (chk : Expr → M Info) (i1 : ∀ e, Fr (chk e)) (b x) :
    Fr (matchScrut chk b x) := by
  unfold matchScrut; fr_tac

set_option hygiene false in
set_option maxHeartbeats 4000000 in
theorem fr_chkMatch (chk blk : Expr → M Info) (i1 : ∀ e, Fr (chk e)) (i2 : ∀ e, Fr (blk e))
    (l b x ps bs) : Fr (chkMatch chk blk l b x ps bs) := by
  unfold chkMatch
  have i3 := fr_matchScrut chk i1
  fr_tac

macro_rules | `(tactic| fr_atom) => `(tactic| (apply fr_chkVariant; intro; fr_ih))
macro_rules | `(tactic| fr_atom) => `(tactic| (apply fr_chkFieldLit; intro; fr_ih))
macro_rules | `(tactic| fr_atom) => `(tactic| (apply fr_chkMatch <;> (intro; fr_ih)))

open Lean Elab Tactic in
/-- `t` recording no info trees, which keep every step's goals for the editor: `fr_tac`'s steps
over `chkWith`'s `do` block kept 25 GB of them, past the 16 GB of CI's runner; the case peaks at
5 GB without. -/
elab "fr_no_info " t:tactic : tactic => withEnableInfoTree false (evalTactic t)

set_option maxHeartbeats 40000000 in
/-- `Fr` of the expression checker, by fuel. -/
theorem fr_chk (n : Nat) :
    (∀ e, Fr (chkExpr n e)) ∧ (∀ b e, Fr (chkChain n b e)) ∧ (∀ e, Fr (chkBlock n e)) ∧
    (∀ a b c d, Fr (chkArgs n a b c d)) ∧ (∀ e, Fr (chkKind n e)) ∧
    (∀ l c h cs as b, Fr (chkWith n l c h cs as b)) ∧
    (∀ h ed i w r effs, Fr (chkClauses n h ed i w r effs)) ∧
    (∀ h cl op i w r o, Fr (chkClause n h cl op i w r o)) ∧
    (∀ h fb info i w r, Fr (chkFinally n h fb info i w r)) ∧
    (∀ h i sg, Fr (precheck n h i sg)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      first
      | (rw [chkExpr]; fr_tac) | (rw [chkChain]; fr_tac) | (rw [chkBlock]; fr_tac)
      | (rw [chkArgs]; fr_tac) | (rw [chkKind]; fr_tac) | (rw [chkWith]; fr_tac)
      | (rw [chkClauses]; fr_tac) | (rw [chkClause]; fr_tac) | (rw [chkFinally]; fr_tac)
      | (rw [precheck]; fr_tac)
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros
    · rw [chkExpr]; fr_tac
    · rw [chkChain]; fr_tac
    · rw [chkBlock]; fr_tac
    · rw [chkArgs]; fr_tac
    · rename_i e; cases e <;> (rw [chkKind]; dsimp only; fr_tac)
    · rw [chkWith]; fr_no_info fr_tac
    · rw [chkClauses]; fr_tac
    · rw [chkClause]; fr_tac
    · rw [chkFinally]; fr_tac
    · rw [precheck]; fr_tac

end KW.Refine
