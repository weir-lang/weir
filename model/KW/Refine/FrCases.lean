/-
The frame-ownership statement's cases (`FrAt`, decision 2482) other than calls, performs,
variants, matches (`FrCall.lean`) and `with` (`FrWith.lean`): a leaf unowns only the bound local
it names, never the frame node (`WInv0.frame`); the compound forms chain their operands' runs
(their `Ctl` keeping the frame node), a `let` declares and ends a fresh local, an `if` joins both
branches' flows (`SeqMerge` ANDs them), `x on_abort { g }` checks `x` on the flow and abort paths
from before `g`, and `abort(v)`'s point records what `qs_pointCheck_fr` says.
-/
module

public import KW.Refine.FrLive
public import KW.Refine.SimSeqIf
public import KW.Refine.SimSeqLit
public import KW.Refine.SimGuardCtl
public import KW.Refine.SimConsume
public import KW.Refine.Deref
public import KW.Refine.BorrowSpec

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo Eff Cause Summary CTy Flow)

/-! ## The steps' states -/

/-- A `let`'s scope end unowns its local, not the frame node (decision 2482). -/
theorem FrLive.seqEnd {p : Program} {s3 s8 : St} (hw : WInv p s3)
    (hfr : s8.ctx.frame = s3.ctx.frame) (h8 : FrLive s8) :
    FrLive (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size) := fun fr e => by
  have e8 : s8.ctx.frame = some fr := e
  have hlt := frame_lt hw (hfr.symm.trans e8)
  refine ⟨?_, (h8 fr e8).2⟩
  show (s8.flow.set s3.ctx.locals.size false).get fr = true
  rw [Flow.get_set, ite_eq_right (by omega)]; exact (h8 fr e8).1

/-- `chkBlock`'s and `a; b`'s dead flow keeps its ownership (decision 2482). -/
theorem FrLive.deadOr {c : Prop} {s s' : St} (h : (c ∧ s' = seqDead s) ∨ (¬ c ∧ s' = s))
    (hs : FrLive s) : FrLive s' := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact FrLive.dead hs
  · exact hs

section
variable {p : Program} {n : Nat}

/-! ## The leaves -/

/-- A form that changes nothing (decision 2482). -/
theorem fr_lit {e : Expr} {i : Check.Info}
    (hrun : ∀ s, Check.chkKind (n + 1) e s = (i, s)) : FrAt p (Check.chkKind (n + 1)) e := by
  intro s _ _ _ _
  change FrLive s → FrLive (Check.chkKind (n + 1) e s).2
  rw [hrun s]; exact id

/-- `Name {}` changes nothing (decision 2482). -/
theorem frK_structLit (l : Nat) (x : String) : FrAt p (Check.chkKind (n + 1)) (.structLit l x) := by
  intro s _ hw _
  have hm := hw.mute
  simp only [Check.chkKind]
  qs_tac
  assumption

/-- A read unowns only the local it names (decision 2482). -/
theorem frK_read (l : Nat) (x : String) : FrAt p (Check.chkKind (n + 1)) (.read l (.var x)) := by
  intro s _ hw _
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc
  refine qs_checkVar hw.mute ?_ ?_
  · intro id hb _ _ _ _ _
    refine qs_footTail (p := p) ?_ (fun _ => by fr_tac) (fun _ => by fr_tac) ?_
    · exact hw.mutFree
    simp only [Check.useEndsReborrows_free (hw.prog ▸ hw.mutFree.prog),
      Check.copyReborrow_free (hw.prog ▸ hw.mutFree.prog), pure_bind]
    split
    · refine qs_noteHanded_pure (p := p) ?_ ?_
      · exact hw.mutFree
      · exact FrLive.setBound hw (find_loc_mem hb)
    · exact qs_pure (FrLive.setBound hw (find_loc_mem hb))
  · intro _ _ _ _ _ _
    refine qs_footTail (p := p) ?_ (fun _ => by fr_tac) (fun _ => by fr_tac) ?_
    · exact hw.mutFree
    simp only [Check.useEndsReborrows_free (hw.prog ▸ hw.mutFree.prog),
      Check.copyReborrow_free (hw.prog ▸ hw.mutFree.prog), pure_bind]
    split
    · refine qs_noteHanded_pure (p := p) ?_ ?_
      · exact hw.mutFree
      · exact fun h => h
    · exact qs_pure fun h => h

/-- The read `*…*x` changes nothing when quiet (decision 3400). -/
theorem frK_deref (l : Nat) (q : Place) : FrAt p (Check.chkKind (n + 1)) (.read l (.deref q)) := by
  intro s hc hw _
  have hd : derefVar q = true := by simpa [codeS1] using hc
  exact qs_mono (qs_derefRead (R := fun _ => True) hw.mute (hw.prog ▸ hw.mutFree.prog) hd
    (fun _ _ => trivial)
    fun _ _ => ⟨fun _ _ => trivial, fun _ => trivial, fun _ => trivial⟩)
    fun _ _ ⟨hs, _⟩ => by subst hs; exact id

/-- `&x` changes no frame ownership: `loanSt` touches only a fresh local (S1b). -/
theorem frK_borrow (l : Nat) (x : String) : FrAt p (Check.chkKind (n + 1)) (.borrow l (.var x)) := by
  intro s hc hw _
  have hx : x ≠ "self" := by simpa [codeS1] using hc
  exact qs_borrowVar hw (hw.prog ▸ hw.mutFree.prog) hw.mute hx hw.mutFree.shared fun _ _ _ _ _ s' hs' h =>
    hs'.frLive (pushLoan_winv _ _ hw) (pushLoan_frLive _ _ hw h)

set_option maxHeartbeats 4000000 in
/-- `destroy x` unowns only `x`'s local (decision 2482). -/
theorem frK_destroy (l : Nat) (x : String) : FrAt p (Check.chkKind (n + 1)) (.destroy l x) := by
  intro s _ hw _
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine cons_qs_chkDestroy (fr_chkBlock n) hw.mute hw.ownW (hw.prog ▸ hw.mutFree.prog) ?_ ?_
  · intro id hb _ _ _ i s' hs _; exact FrLive.cons hw hb hs
  · intro id hb _ _ _ i s' hs _; exact FrLive.sameJ hs

set_option maxHeartbeats 4000000 in
/-- `discard x` unowns only `x`'s local (decision 2482). -/
theorem frK_discard (l : Nat) (x : String) : FrAt p (Check.chkKind (n + 1)) (.discard l x) := by
  intro s _ hw _
  have hm0 := hw.mute
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc
  refine cons_qs_ownedValue hw.mute ?_
  intro id hb ho _ _
  dsimp only
  qs_tac
  all_goals first
    | exact FrLive.setBound hw (find_loc_mem hb)
    | exact fun h => h
    | assumption
    | exact FrLive.setBound hw (find_loc_mem hb) ‹FrLive s›

set_option maxHeartbeats 4000000 in
/-- `forget x` unowns only `x`'s local (decision 2482). -/
theorem frK_forget (l : Nat) (x : String) : FrAt p (Check.chkKind (n + 1)) (.forget l x) := by
  intro s _ hw _
  have hm0 := hw.mute
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_lookup; intro _ _
  split
  · qs_tac
    all_goals first | exact fun h => h | assumption
  · qs_bindc
    refine cons_qs_ownedValue hw.mute ?_
    intro id hb ho _ _
    dsimp only
    qs_tac
    all_goals first
      | exact FrLive.setBound hw (find_loc_mem hb)
      | exact fun h => h
      | assumption
      | exact FrLive.setBound hw (find_loc_mem hb) ‹FrLive s›

/-! ## `event(x)`, `a ⊕ b`, `a; b` -/

/-- `event(x)` (decision 2482). -/
theorem frK_event (hE : FrE p n) (l : Nat) (x : Expr) :
    FrAt p (Check.chkKind (n + 1)) (.event l x) := by
  intro s hw hwi hgs
  have hm := hwi.mute
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine qs_bind' (fr_chkExpr' _ _) (fun _ => by fr_tac)
    (qs_mono (hE x s (by simpa [codeS1] using hw) hwi (hgs.sub rfl (by gpart) (by gpart)))
      fun i s1 hf1 hm1 _ => ?_)
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => fr_pure _)
    (qs_mono (qs_expectTy (hm1.trans hm)) fun _ s2 ⟨hs2, _⟩ _ _ => ?_)
  subst hs2
  exact qs_pure hf1

/-- `a ⊕ b` (decision 2482). -/
theorem frK_bin (hCE : CtlE p n) (hE : FrE p n) (l : Nat) (op : BinOp) (a b : Expr) :
    FrAt p (Check.chkKind (n + 1)) (.bin l op a b) := by
  intro s hw hwi hgs
  have hm := hwi.mute
  simp only [codeS1, Bool.and_eq_true] at hw
  replace hw := hw.1
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => ?_)
  have hga : GSyn s1 a := hgs.sub h1.guards (by gpart) (by gpart)
  refine qs_mono (qs_and (hCE a s1 (w2T hw.1) (h1.winv hwi) hga) (hE a s1 hw.1 (h1.winv hwi) hga))
    fun ia s2 ⟨⟨hc2, hw2, _⟩, hf2⟩ s3 h3 hm3 _ => ?_
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  have hf3 : FrLive s → FrLive s3 := fun h => FrLive.seqEq h3 (hf2 (FrLive.seqEq h1 h))
  refine qs_bind' (fr_chkExpr' _ _) (fun _ => by fr_tac)
    (qs_mono (hE b s3 hw.2 (h3.winv hw2) (hgs.sub hc3.guards (by gpart) (by gpart)))
      fun ib s4 hf4 hm4 _ => ?_)
  have hm4' : s4.mute = 0 := hm4.trans (hm3.trans hm)
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_expectTy hm4') fun _ s5 ⟨hs5, _⟩ _ _ => ?_)
  subst hs5
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_expectTy hm4') fun _ s6 ⟨hs6, _⟩ _ _ => ?_)
  subst hs6
  exact qs_pure fun h => hf4 (hf3 h)

/-- `a; b` (decision 2482). -/
theorem frK_seq (hCE : CtlE p n) (hE : FrE p n) (hC : FrC p n) (l : Nat) (a b : Expr) :
    FrAt p (Check.chkKind (n + 1)) (.seq l a b) := by
  intro s hw hwi hgs
  have hm := hwi.mute
  simp only [codeS1, Bool.and_eq_true] at hw
  replace hw := hw.1
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  simp only [Check.stmtRelease_free (hwi.prog ▸ hwi.mutFree.prog)]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => ?_)
  have hga : GSyn s1 a := hgs.sub h1.guards (by gpart) (by gpart)
  refine qs_mono (qs_and (hCE a s1 (w2T hw.1) (h1.winv hwi) hga) (hE a s1 hw.1 (h1.winv hwi) hga))
    fun ia s2 ⟨⟨hc2, hw2, _⟩, hf2⟩ s3 h3 hm3 _ => ?_
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  have hf3 : FrLive s → FrLive s3 := fun h => FrLive.seqEq h3 (hf2 (FrLive.seqEq h1 h))
  refine seq_qs_mid (hm3.trans hm) (by fr_tac) fun s3' hs3' => seq_qs_tail ?_
  obtain ⟨hc3', hw3', -⟩ := seq_mid_ctl (N := []) hs3' (h3.winv hw2)
  have hf3' : FrLive s → FrLive s3' := fun h => by
    rcases hs3' with ⟨_, rfl⟩ | ⟨_, rfl, _⟩
    · exact FrLive.dead (hf3 h)
    · exact hf3 h
  have hcc := hc3.trans hc3'
  exact qs_mono (hC b _ s3' hw.2 hw3' (hgs.sub hcc.guards (by gpart) (by gpart)))
    fun ib s4 hf4 s5 i ht h => by
      have h4 := hf4 (hf3' h)
      rcases ht.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact FrLive.dead h4
      · exact h4

/-! ## `if` -/

set_option maxHeartbeats 4000000 in
/-- `if c { t } else { f }`: both branches from the condition's flow, joined (decision 2482). -/
theorem frK_if (hCE : CtlE p n) (hE : FrE p n) (hCB : CtlB p n) (hB : FrB p n) (l : Nat)
    (c t f : Expr) : FrAt p (Check.chkKind (n + 1)) (.if_ l c t f) := by
  intro s hw hwi hgs
  have hm := hwi.mute
  simp only [codeS1, Bool.and_eq_true] at hw
  replace hw := hw.1
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => ?_)
  have hgc : GSyn s1 c := hgs.sub h1.guards (by gpart) (by gpart)
  refine qs_mono (qs_and (hCE c s1 (w2T hw.1.1) (h1.winv hwi) hgc)
    (hE c s1 hw.1.1 (h1.winv hwi) hgc)) fun ic s2 ⟨⟨hc2, hw2, _⟩, hf2⟩ s3 h3 hm3 _ => ?_
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  have hf3 : FrLive s → FrLive s3 := fun h => FrLive.seqEq h3 (hf2 (FrLive.seqEq h1 h))
  have hw3 : WInv p s3 := h3.winv hw2
  have hm3' : s3.mute = 0 := hm3.trans hm
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_expectTy hm3') fun _ s3' ⟨hs4, _⟩ _ _ => ?_)
  subst s3'
  qs_bindc; apply qs_getFlow; intro _ _
  have hgt : GSyn s3 t := hgs.sub hc3.guards (by gpart) (by gpart)
  refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
    (qs_mono (qs_and (hCB t s3 (w2T hw.1.2) hw3 hgt) (hB t s3 hw.1.2 hw3 hgt))
      fun ti s4 ⟨⟨hc4, hw4, _⟩, hf4⟩ hm4 _ => ?_)
  qs_bindc; apply qs_getFlow; intro _ _
  qs_bindc; apply qs_modifyFlow; intro _ _
  have hwr := seq_reset_winv hw3 hc4 hw4
  have hgf : GSyn (seqReset s4 s3.flow) f :=
    hgs.sub (hc3.trans (seq_reset_ctl hc4)).guards (by gpart) (by gpart)
  refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
    (qs_mono (qs_and (hCB f (seqReset s4 s3.flow) (w2T hw.2) hwr hgf) (hB f _ hw.2 hwr hgf))
      fun fi s5 ⟨⟨hc5, _, _⟩, hf5⟩ hm5 _ => ?_)
  have hm5' : s5.mute = 0 := hm5.trans (hm4.trans hm3')
  qs_bindc; apply qs_getFlow; intro _ _
  refine qs_bind' (fr_mergePaths _ _ _) (fun _ => by fr_tac)
    (qs_mono (seq_qs_merge hm5') fun j s6 ⟨hs6, hj⟩ _ _ => ?_)
  subst s6
  have hfj : FrLive s → FrLive (seqReset s5 j) := fun h => by
    have h3' := hf3 h
    have h4' := hf4 h3'
    exact FrLive.merge hj hc5.frame h4' (hf5 (FrLive.reset hc4.frame h3' h4'))
  qs_bindc; apply qs_modifyFlow; intro _ _
  split
  · exact qs_pure hfj
  · exact qs_bind' (fr_answerMeets _ _) (fun _ => by fr_tac)
      (qs_of fun hm1 _ => qs_err_bind (hm1.trans hm5') fun _ => by fr_tac)

/-! ## `let` -/

set_option maxHeartbeats 4000000 in
/-- `let x = a; b`: `b` past a fresh local, which its scope end unowns (decision 2482). -/
theorem frK_let (hCE : CtlE p n) (hCC : CtlC p n) (hE : FrE p n) (hC : FrC p n) (l : Nat)
    (x : String) (ann : Option Ty) (a b : Expr) :
    FrAt p (Check.chkKind (n + 1)) (.let_ l x ann a b) := by
  intro s hw hwi hgs
  have hm := hwi.mute
  simp only [codeS1, Bool.and_eq_true] at hw
  replace hw := hw.1
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  simp -zeta only [Check.letAnn_free (hwi.prog ▸ hwi.mutFree.prog),
    Check.brandOwner_free (hwi.prog ▸ hwi.mutFree.prog),
    Check.letRegionEnd_free (hwi.prog ▸ hwi.mutFree.prog), pure_bind, bind_assoc]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => ?_)
  have hga : GSyn s1 a := hgs.sub h1.guards (by gpart) (by gpart)
  refine qs_mono (qs_and (hCE a s1 (w2T hw.1.2) (h1.winv hwi) hga)
    (hE a s1 hw.1.2 (h1.winv hwi) hga)) fun ia s2 ⟨⟨hc2, hw2, _⟩, hf2⟩ s3 h3 hm3 _ => ?_
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  have hf3 : FrLive s → FrLive s3 := fun h => FrLive.seqEq h3 (hf2 (FrLive.seqEq h1 h))
  have hw3 : WInv p s3 := h3.winv hw2
  have hm3' : s3.mute = 0 := hm3.trans hm
  have hgs3 : GSyn s3 b := hgs.sub hc3.guards (by gpart) (by gpart)
  have hrest : ∀ (t : CTy) s3', (t = .never ∧ s3' = seqDead s3) ∨ (t ≠ .never ∧ s3' = s3) →
      QS (Check.chkChain n (s3'.ctx.block ++ [s3'.ctx.locals.size]) b)
        (seqDecl s3' x t l ia.origins ia.owner) fun bi s7 =>
          s7.ctx.scopes = (seqDecl s3' x t l ia.origins ia.owner).ctx.scopes ∧
          ∀ s8, (bi.ty = .never ∧ s8 = seqDead s7) ∨ (bi.ty ≠ .never ∧ s8 = s7) →
            (s8.flow.dead = false → s8.flow.get s3'.ctx.locals.size = true →
              Check.mustDestroy s8.prog (s8.ctx.locals.getD s3'.ctx.locals.size default).ty = false) →
            FrLive s → FrLive (seqEnd s8 s3'.ctx.scopes s3'.ctx.locals.size) := by
    intro t s3' hs3'
    obtain ⟨-, hw3', -⟩ := seq_dead_ctl (N := []) hs3' hw3
    have hgd : GSyn (seqDecl s3' x t l ia.origins ia.owner) b :=
      hgs3.mv (by rcases hs3' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    refine qs_mono (qs_and (hCC b _ _ (w2T hw.2) (seqDecl_winv hw3') hgd)
      (hC b _ _ hw.2 (seqDecl_winv hw3') hgd)) fun bi s7 ⟨⟨hc7, _, _⟩, hf7⟩ =>
        ⟨hc7.scopes, fun s8 hs8 _ h => ?_⟩
    have h7 := hf7 (FrLive.seqDecl hw3' (FrLive.deadOr hs3' (hf3 h)))
    have hfr8 : s8.ctx.frame = s3'.ctx.frame := by
      rcases hs8 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hc7.frame
    exact FrLive.seqEnd hw3' hfr8 (FrLive.deadOr hs8 h7)
  cases ann with
  | none =>
    dsimp only
    refine seq_qs_ifErr hm3' (by fr_tac) fun _ => ?_
    exact seq_qs_letRest hm3' hw3.mutFree.muts fun s3' hs3' => hrest _ s3' hs3'
  | some want =>
    dsimp only
    refine seq_qs_ifErr hm3' (by fr_tac) fun _ => ?_
    refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
      (qs_mono (qs_expectTy hm3') fun _ s4 ⟨hs4, _⟩ _ _ => ?_)
    subst hs4
    exact seq_qs_letRest hm3' hw3.mutFree.muts fun s3' hs3' => hrest _ s3' hs3'

/-! ## `x on_abort { g }` and `abort(v)` -/

set_option maxHeartbeats 4000000 in
/-- `x on_abort { g }`: `x` is checked on the flow and abort paths from before `g`, the guard
pushed and then popped (decision 2482). -/
theorem frK_onAbort (hCB : CtlB p n) (hE : FrE p n) (l : Nat) (x g : Expr) :
    FrAt p (Check.chkKind (n + 1)) (.onAbort l x g) := by
  intro s hw2 hw hgs
  have hm0 := hw.mute
  simp only [codeS1, guardSide, Bool.and_eq_true] at hw2
  have hw2' := hw2
  replace hw2 := And.intro hw2.1.1 hw2.1.2
  simp only [Check.chkKind, guard_apart hgs.syn hw2.1 hw2.2, Check.heldStart_apart, bind_assoc, pure_bind]
  qs_bindc; apply qs_prog; intro _ _
  rw [guard_shapeNodesFor (by simpa using hw2'.2.1.1.2), pure_bind]
  qs_bindc; apply qs_getFlow; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_get; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_modifyCtx; intro _ _
  show QS _ (inGSt s true) _
  refine qs_bind' (fr_chkBlock n g) (fun _ => by fr_tac) (qs_mono (hCB g _ (w2T hw2.2)
    (winv_inGSt true hw) (hgs.sub rfl (by gpart) (by gpart))) fun gi s1 ⟨hc1, hw1, _⟩ hm1 _ => ?_)
  qs_bindc; apply qs_modifyCtx; intro _ _
  show QS _ (inGSt s1 s.ctx.inGuard) _
  replace hc1 := ((ctl_inGSt s true).trans hc1).trans (ctl_inGSt s1 s.ctx.inGuard)
  replace hw1 := winv_inGSt s.ctx.inGuard hw1
  replace hm1 : (inGSt s1 s.ctx.inGuard).mute = s.mute := hm1
  generalize inGSt s1 s.ctx.inGuard = s1 at hc1 hw1 hm1 ⊢
  have hm0' : (guardRes s s1).mute = 0 := by rw [← hm0, ← hm1]; rfl
  qs_bindc; apply qs_getFlow; intro _ _
  qs_bindc; apply qs_modifyFlow; intro _ _
  qs_bindc; apply qs_modify; intro _ _
  change QS _ (guardRes s s1) _
  qs_bindc
  refine qs_mono (qs_guardBlockCheck hm0') fun _ s' ⟨hs', _, _⟩ _ _ => ?_
  subst hs'
  qs_bindc; qs_noopc; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; qs_noopc; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_modifyCtx; intro _ _
  change QS _ (guardSt s s1 _ g) _
  refine qs_bind' (fr_withLater _ (fr_chkExpr' n x)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' n x) fun s2 h2 => ?_)
  refine qs_mono (hE x s2 hw2.1 (h2.winv (guard_winv_st _ hw hc1 hw1 hgs.oa.1 hgs.oa.2 hw2.2))
    ((guard_gsyn_x hgs).mv h2.guards)) fun i s3 hf3 s4 h4 _ _ => ?_
  qs_bindc; apply qs_modifyCtx; intro _ _
  qs_bindc; qs_noopc; intro _ _
  exact qs_pure fun h => FrLive.ctx (s := s4) rfl rfl rfl
    (FrLive.seqEq h4 (hf3 (FrLive.seqEq h2 (FrLive.ctx hc1.frame rfl rfl h))))

set_option maxHeartbeats 4000000 in
/-- `abort(v)`: `v`, then the abort point (`qs_pointCheck_fr`, decision 2482). -/
theorem frK_abort (hCE : CtlE p n) (hE : FrE p n) (hCB : CtlB p n) (hB : FrB p n) (l : Nat)
    (v : Expr) : FrAt p (Check.chkKind (n + 1)) (.abort l v) := by
  intro s hw2 hw hgs
  have hm0 := hw.mute
  simp only [codeS1] at hw2
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  split
  rotate_left
  · qs_bindc; exact qs_err hm0
  rename_i cl _
  split
  · qs_bindc; exact qs_err hm0
  have hgv : GSyn s v := hgs.sub rfl (by gpart) (by gpart)
  refine qs_bind' (fr_chkExpr' n v) (fun _ => by fr_tac)
    (qs_mono (qs_and (hCE v s (w2T hw2) hw hgv) (hE v s hw2 hw hgv))
    fun i s1 ⟨⟨hc1, hw1, _⟩, hf1⟩ hm1 _ => ?_)
  have hm1' : s1.mute = 0 := hm1.trans hm0
  -- the regions the abort's scopes own: S6 R5 only (`handedRegions_free`)
  have hprog : Check.usesMut s1.prog = false := hw1.prog ▸ hw1.mutFree.prog
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; qs_noopc; intro _ _
  simp only [Check.handedRegions_free hprog, pure_bind, Bool.false_eq_true, ↓reduceIte]
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac) (qs_mono (qs_expectTy_eq hm1')
    fun _ s2 hs2 _ _ => ?_)
  subst s2
  split
  · qs_bindc; apply qs_modify; intro _ _
    qs_bindc; qs_noopc; intro _ _
    qs_bindc; qs_noopc; intro _ _
    qs_bindc; apply qs_modify; intro _ _
    refine guard_with_same (s1 := s1) (same_triv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) fun hs => ?_
    refine qs_bind' (fr_pointCheck _ (fr_chkBlock n) _ _ _) (fun _ => by fr_tac)
      (qs_mono (qs_pointCheck_fr hCB hB (WInv.of_same hw1 hs)) fun _ s3 hf3 _ _ => ?_)
    exact qs_pure fun h => hf3 (FrLive.same hs (hf1 h))
  · exact qs_pure hf1

end

end KW.Refine
