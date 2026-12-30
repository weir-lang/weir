/-
The S covering lemma's cases other than calls, performs, variants, matches (`ConsSCall.lean`) and
`with` (`ConsSWith.lean`): the wrappers, the leaves (which use no capability), and the compound
forms, whose effect joins their operands' S edges (dead code included: weir checks it and joins
its effect too; `on_abort`'s guard included: only its A edges are cleared). The tails of
`linear`/`once` clauses: `resume k(v)` joins `v`'s effect into its own, `cancel k` uses nothing.
-/
module

public import KW.Refine.ConsSDefs
public import KW.Refine.SimSeqWrap
public import KW.Refine.SimGuardOn
public import KW.Refine.SimMatch
public import KW.Refine.SimCallCase2
public import KW.Refine.SimVariant
public import KW.Refine.AsgSpec

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo Eff Cause Summary CTy)

section
variable {p : Program} {K : List (Check.Inst × Summary)} {n : Nat}

/-- An expression that uses no capability. -/
theorem scov_nil {run : Expr → Check.M Check.Info} {e : Expr} (h : suses e = []) :
    SCovAt p K run e := fun _ _ _ _ _ _ _ => by rw [h]; exact SCov.nil _ _ _

/-- `&x` uses no capability (its effect is `{}`, S1b). -/
theorem scovK_borrow (l : Nat) (x : String) :
    SCovAt p K (Check.chkKind (n + 1)) (.borrow l (.var x)) :=
  scov_nil (by simp [suses])

/-- An operand checked under `withLater`. -/
theorem scov_later {run : Expr → Check.M Check.Info} {e : Expr} (hfr : Fr (run e))
    (h : SCovAt p K run e) {names : List String} {s : St} (h1 : codeT e = true)
    (h2 : WInv p s) (hg : GSyn s e) (hk : s.known = K) (hl : CapsLt (binds s.ctx) s.ctx.level) :
    QS (Check.withLater names (run e)) s fun i _ => SCov p K (binds s.ctx) (suses e) i.eff :=
  call_qs_withLater hfr (h _ h1 (call_winv_rl h2) (hg.mv rfl) hk hl)

/-! ## The wrappers -/

/-- `chkExpr (n+1)` is `chkKind n` from `seqPre`, then a `SeqEq` step, with the same S levels (it
marks the sites only), then the flow dead after a value of type `!`. -/
theorem sseq_qs_chkExprPre {e : Expr} {s : St} {P : Check.Info → St → Prop}
    (h : QS (Check.chkKind n e) (seqPre s) fun i s2 => ∀ s3, SeqEq s2 s3 →
      ∀ i' : Check.Info, SLe i.eff i'.eff → P i' s3 ∧ (i.ty = .never → P i' (seqDead s3))) :
    QS (Check.chkExpr (n + 1) e) s P := by
  simp only [Check.chkExpr]
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_modifyCtx; intro _ _
  refine qs_bind' (fr_chkKind' _ _) (fun _ => by fr_tac) (qs_mono h fun i s2 hp _ _ => ?_)
  qs_bindc; apply qs_modifyCtx; intro _ _
  qs_bindc; apply qs_prog; intro _ _
  split
  · rename_i hn
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_noop (noop_pathDiesOwed _ _) fun _ _ => ?_)
    refine qs_bind' (fr_modifyFlow _) (fun _ => by fr_tac) (qs_modifyFlow fun _ _ => ?_)
    apply qs_pure
    refine (hp _ ?_ _ ?_).2 (by simpa using hn)
    · exact seq_eq_ctx _ _ rfl rfl rfl rfl rfl rfl rfl
    · split <;> exact sle_mark _ _
  · apply qs_pure
    refine (hp _ ?_ _ ?_).1
    · exact seq_eq_ctx _ _ rfl rfl rfl rfl rfl rfl rfl
    · split <;> exact sle_mark _ _

/-- `chkExpr (n+1)` from a state outside a chain (`WInv0.kb`): `chkKind n` from a `SeqEq` step. -/
theorem sseq_qs_chkExpr {e : Expr} {s : St} {P : Check.Info → St → Prop}
    (hkb : s.ctx.keepBlock = false)
    (h : ∀ s1, SeqEq s s1 → QS (Check.chkKind n e) s1 fun i s2 => ∀ s3, SeqEq s2 s3 →
      ∀ i' : Check.Info, SLe i.eff i'.eff → P i' s3 ∧ (i.ty = .never → P i' (seqDead s3))) :
    QS (Check.chkExpr (n + 1) e) s P :=
  sseq_qs_chkExprPre (h _ (seq_eq_ctx s _ rfl rfl rfl rfl rfl rfl rfl (h15 := hkb.symm)))

/-- `chkChain (n+2)` is `chkKind n` from a `SeqEq` step (through `chkExpr`'s prelude: the chain's
`keepBlock` lives only between the two, `WInv0.kb`). -/
theorem sseq_qs_chkChain {e : Expr} {blk : List Nat} {s : St} {P : Check.Info → St → Prop}
    (hkb : s.ctx.keepBlock = false)
    (h : ∀ s1, SeqEq s s1 → QS (Check.chkKind n e) s1 fun i s2 => ∀ s3, SeqEq s2 s3 →
      ∀ i' : Check.Info, SLe i.eff i'.eff → P i' s3 ∧ (i.ty = .never → P i' (seqDead s3))) :
    QS (Check.chkChain (n + 2) blk e) s P := by
  simp only [Check.chkChain]
  qs_bindc; apply qs_modifyCtx; intro _ _
  exact sseq_qs_chkExprPre (h _ (seq_eq_ctx s _ rfl rfl rfl rfl rfl rfl rfl (h15 := hkb.symm)))

theorem scovE_succ (hK : SCovK p K n) : SCovE p K (n + 1) := by
  intro e hk s hw hwi hgs hkn hlt
  refine sseq_qs_chkExpr hwi.kb fun s1 h1 => ?_
  obtain ⟨hk1, hl1⟩ := cov_seqEq h1 hkn hlt
  refine qs_mono (hK e hk s1 hw (h1.winv hwi) (hgs.mv h1.guards) hk1 hl1) ?_
  intro i s2 hc s3 _ i' hab
  rw [h1.binds] at hc
  exact ⟨hc.mono hab, fun _ => hc.mono hab⟩

theorem scovB_succ (hE : SCovE p K n) : SCovB p K (n + 1) := by
  intro e hk s hw hwi hgs hkn hlt
  exact seq_qs_chkBlock (qs_mono (hE e (by omega) s hw hwi hgs hkn hlt) fun _ _ h => ⟨h, fun _ => h⟩)

/-- Through `chkKind`: `chkChain`'s state between its `modifyCtx` and `chkExpr`'s prelude keeps
the block (`keepBlock`), where no invariant holds (`WInv0.kb`). -/
theorem scovC_succ (hK : SCovK p K n) : SCovCh p K (n + 2) := by
  intro e blk hk s hw hwi hgs hkn hlt
  refine sseq_qs_chkChain hwi.kb fun s1 h1 => ?_
  obtain ⟨hk1, hl1⟩ := cov_seqEq h1 hkn hlt
  refine qs_mono (hK e (by omega) s1 hw (h1.winv hwi) (hgs.mv h1.guards) hk1 hl1) ?_
  intro i s2 hc s3 _ i' hab
  rw [h1.binds] at hc
  exact ⟨hc.mono hab, fun _ => hc.mono hab⟩

/-- `chkChain 1` meets no expression small enough. -/
theorem scovC_one : SCovCh p K 1 := by
  intro e blk hk; omega

/-! ## `event(x)`, `a ⊕ b`, `a; b` -/

theorem scovK_event (hE : SCovE p K n) : ∀ (l : Nat) (x : Expr), 3 * wd (.event l x) < n + 2 →
    SCovAt p K (Check.chkKind (n + 1)) (.event l x) := by
  intro l x hk s hw hwi hgs hkn hlt
  have hm := hwi.mute
  have hkx : 3 * wd x < n := by simp only [wd] at hk; omega
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine qs_bind' (fr_chkExpr' _ _) (fun _ => by fr_tac)
    (qs_mono (hE x hkx s (w2T (by simpa [codeT, codeS1] using hw)) hwi
      (hgs.sub rfl (by gpart) (by gpart)) hkn hlt)
      fun i s1 hc hm1 _ => ?_)
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => fr_pure _)
    (qs_mono (qs_expectTy (hm1.trans hm)) fun _ s2 _ _ _ => ?_)
  exact qs_pure (by simpa [suses] using hc)

/-- `x = v` to a local: `v`'s run (`scov_later`'s shape, with the frame statement for the state
`asgTail` starts from), then the write, which keeps the effect (`suses` is `v`'s). -/
theorem scovK_assign (hCE : CtlE p n) (hE : SCovE p K n) :
    ∀ (l : Nat) (x : String) (rhs : Expr), 3 * wd (.assign l (.var x) rhs) < n + 2 →
      SCovAt p K (Check.chkKind (n + 1)) (.assign l (.var x) rhs) := by
  intro l x rhs hk s hw hwi hgs hkn hlt
  have hkx : 3 * wd rhs < n := by simp only [wd] at hk; omega
  simp only [codeT, codeS1, Bool.and_eq_true] at hw
  have hr : codeT rhs = true := w2T hw.1.1.2
  have hfa : ∀ q i, Fr (asgTail q l x rhs i) := fun _ _ => by unfold asgTail; fr_tac
  rw [chkKind_assign_var]
  refine qs_bind' fr_prog (fun q => fr_bind (fr_withLater _ (fr_chkExpr' _ _)) (hfa q))
    (qs_prog fun _ _ => ?_)
  rw [hwi.prog]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (hfa _)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => ?_)
  obtain ⟨hk1, hl1⟩ := cov_seqEq h1 hkn hlt
  have hg1 : GSyn s1 rhs := hgs.sub h1.guards (by gpart) (by gpart)
  refine qs_mono (qs_and (hCE rhs s1 hr (h1.winv hwi) hg1)
    (hE rhs hkx s1 hr (h1.winv hwi) hg1 hk1 hl1)) fun i s2 ⟨⟨_, hw2, _⟩, hci⟩ s3 h3 _ _ => ?_
  rw [h1.binds] at hci
  exact qs_assignTail (h3.winv hw2) fun _ _ _ _ _ _ _ _ _ _ => by simpa [suses] using hci

theorem scovK_bin (hCE : CtlE p n) (hE : SCovE p K n) :
    ∀ (l : Nat) (op : BinOp) (a b : Expr), 3 * wd (.bin l op a b) < n + 2 →
      SCovAt p K (Check.chkKind (n + 1)) (.bin l op a b) := by
  intro l op a b hk s hw hwi hgs hkn hlt
  have hm := hwi.mute
  have hka : 3 * wd a < n := by simp only [wd] at hk; omega
  have hkb : 3 * wd b < n := by simp only [wd] at hk; omega
  simp only [codeT, codeS1, Bool.and_eq_true] at hw
  replace hw := hw.1
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => ?_)
  obtain ⟨hk1, hl1⟩ := cov_seqEq h1 hkn hlt
  have hga : GSyn s1 a := hgs.sub h1.guards (by gpart) (by gpart)
  refine qs_mono (qs_and (hCE a s1 (w2T hw.1) (h1.winv hwi) hga)
    (hE a hka s1 (w2T hw.1) (h1.winv hwi) hga hk1 hl1))
    fun ia s2 ⟨⟨hc2, hw2, _⟩, hca⟩ s3 h3 hm3 _ => ?_
  rw [h1.binds] at hca
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  obtain ⟨hk3, hl3, hb3⟩ := cov_pre hc3 hkn hlt
  refine qs_bind' (fr_chkExpr' _ _) (fun _ => by fr_tac)
    (qs_mono (hE b hkb s3 (w2T hw.2) (h3.winv hw2) (hgs.sub hc3.guards (by gpart) (by gpart))
      hk3 hl3) fun ib s4 hcb hm4 _ => ?_)
  rw [hb3] at hcb
  have hm4' : s4.mute = 0 := hm4.trans (hm3.trans hm)
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_expectTy hm4') fun _ s5 ⟨hs5, _⟩ _ _ => ?_)
  subst hs5
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_expectTy hm4') fun _ s6 ⟨hs6, _⟩ _ _ => ?_)
  subst hs6
  exact qs_pure (by simpa [suses] using hca.join hcb)

theorem scovK_seq (hCE : CtlE p n) (hE : SCovE p K n) (hC : SCovCh p K n) :
    ∀ (l : Nat) (a b : Expr), 3 * wd (.seq l a b) < n + 2 →
      SCovAt p K (Check.chkKind (n + 1)) (.seq l a b) := by
  intro l a b hk s hw hwi hgs hkn hlt
  have hm := hwi.mute
  have hka : 3 * wd a < n := by simp only [wd] at hk; omega
  have hkb : 3 * wd b + 1 < n := by simp only [wd] at hk; omega
  simp only [codeT, Bool.and_eq_true] at hw
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  simp only [Check.stmtRelease_free (hwi.prog ▸ hwi.mutFree.prog)]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => ?_)
  obtain ⟨hk1, hl1⟩ := cov_seqEq h1 hkn hlt
  have hga : GSyn s1 a := hgs.sub h1.guards (by gpart) (by gpart)
  refine qs_mono (qs_and (hCE a s1 (w2T hw.1) (h1.winv hwi) hga)
    (hE a hka s1 (w2T hw.1) (h1.winv hwi) hga hk1 hl1))
    fun ia s2 ⟨⟨hc2, hw2, _⟩, hca⟩ s3 h3 hm3 _ => ?_
  rw [h1.binds] at hca
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  refine seq_qs_mid (hm3.trans hm) (by fr_tac) fun s3' hs3' => seq_qs_tail ?_
  obtain ⟨hc3', hw3', -⟩ := seq_mid_ctl (N := []) hs3' (h3.winv hw2)
  obtain ⟨hk3, hl3, hb3⟩ := cov_pre (hc3.trans hc3') hkn hlt
  have hcc := hc3.trans hc3'
  refine qs_mono (hC b _ hkb s3' hw.2 hw3' (hgs.sub hcc.guards (by gpart) (by gpart)) hk3 hl3)
    fun ib s4 hcb s5 i ht => ?_
  rw [hb3] at hcb
  rw [ht.1]
  simpa [suses] using hca.join hcb

/-! ## `if` -/

theorem scovK_if (hCE : CtlE p n) (hE : SCovE p K n) (hCB : CtlB p n) (hB : SCovB p K n) :
    ∀ (l : Nat) (c t f : Expr), 3 * wd (.if_ l c t f) < n + 2 →
      SCovAt p K (Check.chkKind (n + 1)) (.if_ l c t f) := by
  intro l c t f hk s hw hwi hgs hkn hlt
  have hm := hwi.mute
  have hkc : 3 * wd c < n := by simp only [wd] at hk; omega
  have hkt : 3 * wd t + 1 < n := by simp only [wd] at hk; omega
  have hkf : 3 * wd f + 1 < n := by simp only [wd] at hk; omega
  simp only [codeT, Bool.and_eq_true] at hw
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => ?_)
  obtain ⟨hk1, hl1⟩ := cov_seqEq h1 hkn hlt
  have hgc : GSyn s1 c := hgs.sub h1.guards (by gpart) (by gpart)
  refine qs_mono (qs_and (hCE c s1 (w2T hw.1.1) (h1.winv hwi) hgc)
    (hE c hkc s1 (w2T hw.1.1) (h1.winv hwi) hgc hk1 hl1))
    fun ic s2 ⟨⟨hc2, hw2, _⟩, hcc⟩ s3 h3 hm3 _ => ?_
  rw [h1.binds] at hcc
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  have hw3 : WInv p s3 := h3.winv hw2
  have hm3' : s3.mute = 0 := hm3.trans hm
  obtain ⟨hk3, hl3, hb3⟩ := cov_pre hc3 hkn hlt
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_expectTy hm3') fun _ s3' ⟨hs4, _⟩ _ _ => ?_)
  subst s3'
  qs_bindc; apply qs_getFlow; intro _ _
  have hgt : GSyn s3 t := hgs.sub hc3.guards (by gpart) (by gpart)
  refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
    (qs_mono (qs_and (hCB t s3 hw.1.2 hw3 hgt) (hB t hkt s3 hw.1.2 hw3 hgt hk3 hl3))
      fun ti s4 ⟨⟨hc4, hw4, _⟩, hct⟩ hm4 _ => ?_)
  rw [hb3] at hct
  qs_bindc; apply qs_getFlow; intro _ _
  qs_bindc; apply qs_modifyFlow; intro _ _
  have hc4' := hc3.trans (seq_reset_ctl hc4)
  obtain ⟨hk4, hl4, hb4⟩ := cov_pre hc4' hkn hlt
  refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
    (qs_mono (hB f hkf (seqReset s4 s3.flow) hw.2 (seq_reset_winv hw3 hc4 hw4)
      (hgs.sub hc4'.guards (by gpart) (by gpart)) hk4 hl4)
      fun fi s5 hcf hm5 _ => ?_)
  rw [hb4] at hcf
  have hm5' : s5.mute = 0 := hm5.trans (hm4.trans hm3')
  qs_bindc; apply qs_getFlow; intro _ _
  refine qs_bind' (fr_mergePaths _ _ _) (fun _ => by fr_tac)
    (qs_mono (seq_qs_merge hm5') fun j s6 ⟨hs6, _⟩ _ _ => ?_)
  subst hs6
  qs_bindc; apply qs_modifyFlow; intro _ _
  have hall : SCov p K (binds s.ctx) (suses (.if_ l c t f)) ((ic.eff.join ti.eff).join fi.eff) := by
    simpa [suses, List.append_assoc] using (hcc.join hct).join hcf
  split
  · exact qs_pure hall
  · exact qs_bind' (fr_answerMeets _ _) (fun _ => by fr_tac)
      (qs_of fun hm1 _ => qs_err_bind (hm1.trans hm5') fun _ => by fr_tac)

/-! ## `let` -/

theorem scov_let_rest (hCC : CtlC p n) (hC : SCovCh p K n) {x : String} {l : Nat} {b : Expr}
    {ia : Check.Info} {t : CTy} {s s3 : St} {L : List SUse} (hkb : 3 * wd b + 1 < n)
    (hb : codeT b = true) (hw3 : WInv p s3) (hgs3 : GSyn s3 b) (hc3 : Ctl p s s3) (hkn : s.known = K)
    (hlt : CapsLt (binds s.ctx) s.ctx.level) (hca : SCov p K (binds s.ctx) L ia.eff) :
    ∀ s3', (t = .never ∧ s3' = seqDead s3) ∨ (t ≠ .never ∧ s3' = s3) →
      QS (Check.chkChain n (s3'.ctx.block ++ [s3'.ctx.locals.size]) b) (seqDecl s3' x t l ia.origins ia.owner)
        fun bi s7 => s7.ctx.scopes = (seqDecl s3' x t l ia.origins ia.owner).ctx.scopes ∧
          ∀ s8, (bi.ty = .never ∧ s8 = seqDead s7) ∨ (bi.ty ≠ .never ∧ s8 = s7) →
            (s8.flow.dead = false → s8.flow.get s3'.ctx.locals.size = true →
              Check.mustDestroy s8.prog (s8.ctx.locals.getD s3'.ctx.locals.size default).ty = false) →
            SCov p K (binds s.ctx) (L ++ (suses b).filter (·.1 != x))
              (ia.eff.join bi.eff) := by
  intro s3' hs3'
  obtain ⟨hc3', hw3', -⟩ := seq_dead_ctl (N := []) hs3' hw3
  obtain ⟨hk3, hl3, hb3⟩ := cov_pre (hc3.trans hc3') hkn hlt
  have hl3' : CapsLt (binds (seqDecl s3' x t l ia.origins ia.owner).ctx)
      (seqDecl s3' x t l ia.origins ia.owner).ctx.level := by
    rw [seqDecl_binds]; exact hl3.cons_loc x _
  have hgd : GSyn (seqDecl s3' x t l ia.origins ia.owner) b :=
    hgs3.mv (by rcases hs3' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
  refine qs_mono (qs_and (hCC b _ _ hb (seqDecl_winv hw3') hgd)
    (hC b _ hkb _ hb (seqDecl_winv hw3') hgd hk3 hl3'))
    fun bi s7 ⟨⟨hc7, _, _⟩, hcb⟩ => ⟨hc7.scopes, fun _ _ _ => ?_⟩
  rw [seqDecl_binds, hb3] at hcb
  exact hca.join hcb.cons_filter

set_option maxHeartbeats 4000000 in
theorem scovK_let (hCE : CtlE p n) (hCC : CtlC p n) (hE : SCovE p K n) (hC : SCovCh p K n) :
    ∀ (l : Nat) (x : String) (ann : Option Ty) (a b : Expr),
      3 * wd (.let_ l x ann a b) < n + 2 → SCovAt p K (Check.chkKind (n + 1)) (.let_ l x ann a b) := by
  intro l x ann a b hk s hw hwi hgs hkn hlt
  have hm := hwi.mute
  have hka : 3 * wd a < n := by simp only [wd] at hk; omega
  have hkb : 3 * wd b + 1 < n := by simp only [wd] at hk; omega
  simp only [codeT, Bool.and_eq_true] at hw
  have hu : suses (.let_ l x ann a b) = suses a ++ (suses b).filter (·.1 != x) := by simp [suses]
  rw [hu]
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  have hprog : Check.usesMut s.prog = false := hwi.prog ▸ hwi.mutFree.prog
  simp -zeta only [Check.letAnn_free hprog, Check.brandOwner_free hprog,
    Check.letRegionEnd_free hprog, pure_bind, bind_assoc]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => ?_)
  obtain ⟨hk1, hl1⟩ := cov_seqEq h1 hkn hlt
  have hga : GSyn s1 a := hgs.sub h1.guards (by gpart) (by gpart)
  refine qs_mono (qs_and (hCE a s1 (w2T hw.1.2) (h1.winv hwi) hga)
    (hE a hka s1 (w2T hw.1.2) (h1.winv hwi) hga hk1 hl1))
    fun ia s2 ⟨⟨hc2, hw2, _⟩, hca⟩ s3 h3 hm3 _ => ?_
  rw [h1.binds] at hca
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  have hw3 : WInv p s3 := h3.winv hw2
  have hm3' : s3.mute = 0 := hm3.trans hm
  have hgb : GSyn s3 b := hgs.sub hc3.guards (by gpart) (by gpart)
  cases ann with
  | none =>
    dsimp only
    refine seq_qs_ifErr hm3' (by fr_tac) fun _ => ?_
    exact seq_qs_letRest hm3' hw3.mutFree.muts fun s3' hs3' => qs_mono
      (scov_let_rest hCC hC hkb hw.2 hw3 hgb hc3 hkn hlt hca s3' hs3')
      fun bi s7 ⟨hsc, hk⟩ => ⟨hsc, fun s8 hs8 hmd => hk s8 hs8 hmd⟩
  | some want =>
    dsimp only
    refine seq_qs_ifErr hm3' (by fr_tac) fun _ => ?_
    refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
      (qs_mono (qs_expectTy hm3') fun _ s4 ⟨hs4, _⟩ _ _ => ?_)
    subst hs4
    exact seq_qs_letRest hm3' hw3.mutFree.muts fun s3' hs3' => qs_mono
      (scov_let_rest hCC hC hkb hw.2 hw3 hgb hc3 hkn hlt hca s3' hs3')
      fun bi s7 ⟨hsc, hk⟩ => ⟨hsc, fun s8 hs8 hmd => hk s8 hs8 hmd⟩

/-! ## `x on_abort { g }` and `abort(v)` -/

set_option maxHeartbeats 4000000 in
theorem scovK_onAbort (hCB : CtlB p n) (hB : SCovB p K n) (hE : SCovE p K n) :
    ∀ l x g, 3 * wd (.onAbort l x g) < n + 2 → SCovAt p K (Check.chkKind (n + 1)) (.onAbort l x g) := by
  intro l x g hd s hw2 hw hgs hkn hlt
  obtain ⟨hdx, hdg⟩ := guard_wd_onAbort hd
  have hm0 := hw.mute
  simp only [codeT, codeS1, guardSide, Bool.and_eq_true] at hw2
  have hgsg : GSyn (inGSt s true) g := hgs.sub rfl (by gpart) (by gpart)
  simp only [Check.chkKind, guard_apart hgs.syn hw2.1.1 hw2.1.2, Check.heldStart_apart, bind_assoc, pure_bind]
  qs_bindc; apply qs_prog; intro _ _
  rw [guard_shapeNodesFor (by simpa using hw2.2.1.1.2), pure_bind]
  qs_bindc; apply qs_getFlow; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_get; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_modifyCtx; intro _ _
  show QS _ (inGSt s true) _
  refine qs_bind' (fr_chkBlock n g) (fun _ => by fr_tac)
    (qs_mono (qs_and (hCB g _ (codeT_of_code _ hw2.1.2) (winv_inGSt true hw) hgsg)
      (hB g hdg _ (codeT_of_code _ hw2.1.2) (winv_inGSt true hw) hgsg hkn hlt))
      fun gi s1 ⟨⟨hc1, hw1, _⟩, hcg⟩ hm1 hk1 => ?_)
  replace hcg : SCov p K (binds s.ctx) (suses g) gi.eff := hcg
  qs_bindc; apply qs_modifyCtx; intro _ _
  show QS _ (inGSt s1 s.ctx.inGuard) _
  replace hc1 := ((ctl_inGSt s true).trans hc1).trans (ctl_inGSt s1 s.ctx.inGuard)
  replace hw1 := winv_inGSt s.ctx.inGuard hw1
  have hkn1 : (inGSt s1 s.ctx.inGuard).known = s.known := hk1.known
  replace hm1 : (inGSt s1 s.ctx.inGuard).mute = s.mute := hm1
  generalize inGSt s1 s.ctx.inGuard = s1 at hc1 hw1 hkn1 hm1 ⊢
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
  have hb1 : binds s1.ctx = binds s.ctx := guard_binds_ctl hc1
  refine qs_bind' (fr_withLater _ (fr_chkExpr' n x)) (fun _ => by fr_tac)
    (call_qs_withLater (fr_chkExpr' n x) (qs_mono (hE x hdx _ (codeT_of_code _ hw2.1.1)
      (call_winv_rl (guard_winv_st _ hw hc1 hw1 hgs.oa.1 hgs.oa.2 hw2.1.2))
      ((guard_gsyn_x hgs).mv rfl) (hkn1.trans hkn)
      (by show CapsLt (binds s1.ctx) s1.ctx.level; rw [hb1, hc1.level]; exact hlt))
      fun i s3 hcx => ?_))
  · intro _ _
    qs_bindc; apply qs_modifyCtx; intro _ _
    qs_bindc; qs_noopc; intro _ _
    refine qs_pure ?_
    have hcx' : SCov p K (binds s.ctx) (suses x) i.eff := by
      change SCov p K (binds s1.ctx) _ _ at hcx
      rw [hb1] at hcx; exact hcx
    -- The guard runs on `x`'s abort paths: its S edges join `x`'s (its A edges are cleared).
    have h : SCov p K (binds s.ctx) (suses x ++ suses g)
        (i.eff.join { gi.eff with aborts := [], whyA := [] }) :=
      hcx'.join (SCov.mono (e := gi.eff) ⟨fun _ _ hh => hh, fun _ hh => hh⟩ hcg)
    simp only [suses]
    refine SCov.mono ?_ h
    exact ⟨fun _ _ hh => hh, fun _ hh => hh⟩

set_option maxHeartbeats 4000000 in
theorem scovK_abort (hE : SCovE p K n) :
    ∀ l v, 3 * wd (.abort l v) < n + 2 → SCovAt p K (Check.chkKind (n + 1)) (.abort l v) := by
  intro l v hd s hw2 hw hgs hkn hlt
  have hdv := guard_wd_abort hd
  have hm0 := hw.mute
  simp only [codeT, codeS1] at hw2
  have hu : suses (.abort l v) = suses v := by simp [suses]
  rw [hu]
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  split
  rotate_left
  · qs_bindc; exact qs_err hm0
  split
  · qs_bindc; exact qs_err hm0
  refine qs_bind' (fr_chkExpr' n v) (fun _ => by fr_tac)
    (qs_mono (hE v hdv s (w2T hw2) hw (hgs.sub rfl (by gpart) (by gpart)) hkn hlt)
      fun i s1 hcv hm1 hks => ?_)
  -- the regions the abort's scopes own: S6 R5 only (`handedRegions_free`)
  have hprog : Check.usesMut s1.prog = false := by
    rw [hks.prog]; exact hw.prog ▸ hw.mutFree.prog
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; qs_noopc; intro _ _
  simp only [Check.handedRegions_free hprog, pure_bind, Bool.false_eq_true, ↓reduceIte]
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac) (qs_mono (qs_expectTy_eq (hm1.trans hm0))
    fun _ s2 hs2 _ _ => ?_)
  subst s2
  split
  · qs_bindc; apply qs_modify; intro _ _
    qs_bindc; qs_noopc; intro _ _
    qs_bindc; qs_noopc; intro _ _
    qs_bindc; apply qs_modify; intro _ _
    exact qs_bind' (fr_pointCheck _ (fr_chkBlock n) _ _ _) (fun _ => by fr_tac)
      (qs_of fun _ _ => qs_pure (hcv.mono (sle_join_left _ _)))
  · exact qs_pure hcv

/-! ## The clause tails `resume k(v)` and `cancel k` -/

/-- `resume k(v)`: its effect joins `v`'s. -/
theorem scovK_resume (hE : SCovE p K n) :
    ∀ l k v, 3 * wd (.resume l k v) < n + 2 → SCovAt p K (Check.chkKind (n + 1)) (.resume l k v) := by
  intro l k v hd s hw hwi hgs hkn hlt
  have hkv : 3 * wd v < n := by simp only [wd] at hd; omega
  simp only [codeT] at hw
  have hu : suses (.resume l k v) = suses v := by simp [suses]
  rw [hu]
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (qs_mono (scov_later (fr_chkExpr' n v) (hE v hkv) (codeT_of_w2 hw) hwi (hgs.sub rfl (by gpart) (by gpart))
      hkn hlt) fun i s1 hc _ _ => ?_)
  refine cov_ret (P := fun r : Check.Info => SLe i.eff r.eff) ?_ fun _ h => hc.mono h
  repeat' first
    | refine ret_bind fun _ => ?_
    | refine ret_pure ?_
    | split
    | dsimp only
  all_goals exact (sle_join_left _ _).trans (sle_join_left _ _)

/-- `cancel k` uses nothing. -/
theorem scovK_cancel : ∀ l k, SCovAt p K (Check.chkKind (n + 1)) (.cancel l k) :=
  fun _ _ => scov_nil (by simp [suses])

end

end KW.Refine
