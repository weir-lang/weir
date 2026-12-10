/-
The expression simulation at every fuel: the simulation (`Sim*`), frame (`Ctl*`), site (`Good*`)
and no-stale-name (`NSt*`) statements, by induction on fuel, dispatching `chkKind`'s cases to the
case lemmas.
-/
module

public import KW.Refine.SimAllDefs
public import KW.Refine.SimRead
public import KW.Refine.SimConsumeCases
public import KW.Refine.SimConsumeFrame
public import KW.Refine.SimSeqLit
public import KW.Refine.SimSeqOps
public import KW.Refine.SimSeqWrap
public import KW.Refine.SimSeqIf
public import KW.Refine.SimGuardOn
public import KW.Refine.SimCallSim
public import KW.Refine.SimCallCase2
public import KW.Refine.SimWithCtl
public import KW.Refine.SimWithGood
public import KW.Refine.SimWithMain
public import KW.Refine.SimMatch
public import KW.Refine.SimVariant
public import KW.Refine.SimResume
public import KW.Refine.NStWith
public import KW.Refine.FrWith
public import KW.Refine.SimAssign
public import KW.Refine.SimBorrow
public import KW.Refine.SimMatchRefSim
public import KW.Refine.SimS2bMatch
public import KW.Refine.SimS2bAsg
public import KW.Refine.SimS2bSim
public import KW.Refine.SimS2bSimMatch
public import KW.Refine.SimS2bGood
public import KW.Refine.BTopSelfField

@[expose] public section

namespace KW.Refine
open KW.Check (St)

theorem wd_pos (e : Expr) : 1 ≤ wd e := by
  cases e <;> simp only [wd] <;> omega

/-! ## Fuel 0 -/

theorem ctl_fuel_err {α} {p : Program} {s : St} {r : String} {l : Nat} {a : α}
    {P : α → St → Prop} (hw : WInv p s) : QS (Check.err r l >>= fun _ => pure a : Check.M α) s P :=
  qs_bind (fr_err _ _) (fun _ => fr_pure _) (qs_err hw.mute)

theorem all_zero (p : Program) (C : W2.Cert) : All p C 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    (fr_zero p).1, (fr_zero p).2.1, (fr_zero p).2.2.1, (fr_zero p).2.2.2.1, (fr_zero p).2.2.2.2⟩
  · intro e h; have := wd_pos e; omega
  · intro e h; have := wd_pos e; omega
  · intro e h; omega
  · intro e blk h; omega
  · intro ts args extra line s Γ cm mk h; omega
  · intro e s _ hw _; simp only [Check.chkExpr]; exact ctl_fuel_err hw
  · intro e s _ hw _; simp only [Check.chkKind]
    exact qs_pure ⟨Ctl.refl p s, hw, cons_keep_refl rfl rfl, fun _ _ => StaleK.refl s⟩
  · intro e s _ hw _; simp only [Check.chkBlock]; exact ctl_fuel_err hw
  · intro e blk s _ hw _; simp only [Check.chkChain]; exact ctl_fuel_err hw
  · intro ts args extra line s _ hw _; simp only [Check.chkArgs]
    exact qs_pure ⟨Ctl.refl p s, hw, cons_keep_refl rfl rfl, fun _ _ => StaleK.refl s⟩
  · intro e h; omega
  · intro e h; have := wd_pos e; omega
  · intro e h; omega
  · intro e blk h; omega
  · intro ts args extra line s sc h; omega
  · intro e h; have := wd_pos e; omega
  · intro e h; have := wd_pos e; omega
  · intro e h; omega
  · intro e blk h; omega
  · intro ts args extra line s _ h; omega

/-! ## `chkKind` at `n + 1` -/

section
variable {p : Program} {C : W2.Cert} {n : Nat}

/-- A case with no block exemption meets any (`Ex []` is no exemption, S1b). -/
theorem SimAt.toE {run : Expr → Check.M Check.Info} {e : Expr} {gf : Nat} {E : St → List Nat}
    (h : SimAt p C run e gf) : SimAtE p C run e gf E := by
  intro s Γ cm mk h1 h2 h3 h4 h5 h6 h8 h9
  refine qs_mono (h s Γ cm mk h1 h2 h3 h4 h5 h6 h8 h9) fun i s' ⟨o, hc, hp, hr⟩ => ⟨o, hc, ?_, hr⟩
  exact { hp with
    ok := fun hn => let ⟨hcorr, rest⟩ := hp.ok hn
      ⟨CorrN.X_mono (fun _ hx => hx.imp (fun h => (h : False).elim) id) hcorr, rest⟩ }

theorem simK_succ (hf : n < Check.fuel) (h : AllLe p C n) : SimK p C (n + 1) := by
  have hn := h n (Nat.le_refl n)
  intro e hd
  cases e with
  | unit l => exact (simK_unit l hd).toE
  | int l v => exact (simK_int l v hd).toE
  | bool l v => exact (simK_bool l v hd).toE
  | str l v => exact (simK_str l v hd).toE
  | coin l => exact (simK_coin l hd).toE
  | structLit l x => exact (simK_structLit l x hd).toE
  | read l q =>
    cases q with
    | var x => exact (simK_read l x hd).toE
    | deref q => exact (simK_deref l q hd).toE
    | selfField f => exact (simK_selfField l f _).toE
    | _ => intro s Γ cm mk h1; simp [codeS1] at h1
  | borrow l q =>
    cases q with
    | var x => exact (simK_borrow l x).toE
    | _ => intro s Γ cm mk h1; simp [codeS1] at h1
  | destroy l x => exact (simK_destroy l x hd).toE
  | discard l x => exact (simK_discard l x hd).toE
  | forget l x => exact (simK_forget l x hd).toE
  | event l x => exact (simK_event hn.simE l x hd).toE
  | bin l op a b => exact (simK_bin hn.simE hn.ctlE hn.goodE hn.frE l op a b hd).toE
  | seq l a b => exact simK_seq hn.simE hn.simC hn.ctlC hn.goodC hn.frE l a b hd
  | onAbort l x g => exact (simK_onAbort hn.simB hn.simE hn.ctlB hn.ctlE l x g hd).toE
  | abort l v =>
    exact (simK_abort hn.simE hn.ctlE hn.ctlB (cutB_of hn.simB) hn.frE hn.frB l v hd).toE
  | let_ l x ann a b =>
    exact simK_let hn.simE hn.simC hn.ctlC hn.goodE hn.goodC hn.frE l x ann a b hd
  | if_ l c t e => exact (simK_if hn.simE hn.simB hn.ctlB hn.goodB hn.frE hn.frB l c t e hd).toE
  | call l f ts cs args =>
    exact (simK_call hn.simA hn.ctlA hn.ctlB (cutB_of hn.simB) hn.frA hn.frB l f ts cs args hd).toE
  | perform l c op args =>
    exact (simK_perform hn.simA hn.ctlA hn.ctlB (cutB_of hn.simB) hn.frA hn.frB l c op args hd).toE
  | with_ l c hn' cs args body => exact (simK_with n hf h l c hn' cs args body hd).toE
  | variant l v bare args => exact (simK_variant hn.simE hn.goodE hn.ctlE hn.frE l v bare args hd).toE
  | assign l q rhs =>
    cases q with
    | var x => exact (simK_assign hn.simE l x rhs hd).toE
    | deref q =>
      cases q with
      | var b => exact (simK_asgDeref hn l b rhs hd).toE
      | _ => intro s Γ cm mk h1; simp [codeS1] at h1
    | _ => intro s Γ cm mk h1; simp [codeS1] at h1
  | match_ l b x pats bodies =>
    match b with
    | none => exact (simK_match hn.simE hn.simB hn.ctlB hn.goodB hn.frE hn.frB l x pats bodies hd).toE
    | some false => exact (simK_matchRef hn.simB hn.ctlB hn.goodB hn.frB l x pats bodies hd).toE
    | some true => exact (simK_matchMut hn l x pats bodies hd).toE
  | _ => intro s Γ cm mk h1; simp [codeS1] at h1

theorem ctlK_succ (h : AllLe p C n) : CtlK p (n + 1) := by
  have hn := h n (Nat.le_refl n)
  intro e
  cases e with
  | unit l => exact ctlK_unit l
  | int l v => exact ctlK_int l v
  | bool l v => exact ctlK_bool l v
  | str l v => exact ctlK_str l v
  | coin l => exact ctlK_coin l
  | structLit l x => exact ctlK_structLit l x
  | read l q =>
    cases q with
    | var x => exact ctlK_read l x
    | deref q => exact ctlK_deref l q
    | selfField f => exact ctlK_selfField l f
    | _ => intro s h1; simp [codeT, codeS1] at h1
  | borrow l q =>
    cases q with
    | var x => exact ctlK_borrow l x
    | _ => intro s h1; simp [codeT, codeS1] at h1
  | destroy l x => exact ctlK_destroy l x
  | discard l x => exact ctlK_discard l x
  | forget l x => exact ctlK_forget l x
  | event l x => exact ctlK_event hn.ctlE l x
  | bin l op a b => exact ctlK_bin hn.ctlE l op a b
  | seq l a b => exact ctlK_seq hn.ctlE hn.ctlC l a b
  | onAbort l x g => exact ctlK_onAbort hn.ctlB hn.ctlE l x g
  | abort l v => exact ctlK_abort hn.ctlE hn.ctlB l v
  | call l f ts cs args => exact ctlK_call hn.ctlA hn.ctlB l f ts cs args
  | let_ l x ann a b => exact ctlK_let hn.ctlE hn.ctlC l x ann a b
  | if_ l c t e => exact ctlK_if hn.ctlE hn.ctlB l c t e
  | perform l c op args => exact ctlK_perform hn.ctlA hn.ctlB l c op args
  | with_ l c hn' cs args body =>
    exact ctlK_with (fun m hm => (h m hm).ctlA) (fun m hm => (h m hm).ctlB) l c hn' cs args body
  | variant l v bare args => exact ctlK_variant hn.ctlE l v bare args
  | resume l k v => exact ctlK_resume hn.ctlE hn.ctlB l k v
  | cancel l k => exact ctlK_cancel hn.ctlB l k
  | assign l q rhs =>
    cases q with
    | var x => exact ctlK_assign hn.ctlE l x rhs
    | deref q =>
      cases q with
      | var b => exact ctlK_asgDeref hn l b rhs
      | _ => intro s h1; simp [codeT, codeS1] at h1
    | _ => intro s h1; simp [codeT, codeS1] at h1
  | match_ l b x pats bodies =>
    match b with
    | none => exact ctlK_match hn.ctlE hn.ctlB l x pats bodies
    | some false => exact ctlK_matchRef hn.ctlB l x pats bodies
    | some true => exact ctlK_matchMut hn l x pats bodies
  | _ => intro s h1; simp [codeT, codeS1] at h1

theorem goodK_succ (_hf : n < Check.fuel) (h : AllLe p C n) : GoodK p C (n + 1) := by
  have hn := h n (Nat.le_refl n)
  intro e hd
  cases e with
  | unit l => exact goodK_unit l hd
  | int l v => exact goodK_int l v hd
  | bool l v => exact goodK_bool l v hd
  | str l v => exact goodK_str l v hd
  | coin l => exact goodK_coin l hd
  | structLit l x => exact goodK_structLit l x hd
  | read l q =>
    cases q with
    | var x => exact goodK_read l x hd
    | deref q => exact goodK_deref l q hd
    | selfField f => exact goodK_selfField l f
    | _ => intro s sc h1; simp [codeS1] at h1
  | borrow l q =>
    cases q with
    | var x => exact goodK_borrow l x hd
    | _ => intro s sc h1; simp [codeS1] at h1
  | destroy l x => exact goodK_destroy l x hd
  | discard l x => exact goodK_discard l x hd
  | forget l x => exact goodK_forget l x hd
  | event l x => exact goodK_event hn.goodE l x hd
  | bin l op a b => exact goodK_bin hn.ctlE hn.goodE l op a b hd
  | seq l a b => exact goodK_seq hn.ctlE hn.goodE hn.goodC l a b hd
  | onAbort l x g => exact goodK_onAbort hn.goodB hn.goodE hn.ctlB l x g hd
  | abort l v => exact goodK_abort hn.goodE l v hd
  | let_ l x ann a b => exact goodK_let hn.ctlE hn.goodE hn.ctlC hn.goodC l x ann a b hd
  | if_ l c t e => exact goodK_if hn.ctlE hn.goodE hn.ctlB hn.goodB l c t e hd
  | call l f ts cs args => exact goodK_call hn.goodA l f ts cs args hd
  | perform l c op args => exact goodK_perform hn.goodA l c op args hd
  | with_ l c hn' cs args body => exact goodK_with n h l c hn' cs args body hd
  | variant l v bare args => exact goodK_variant (C := C) hn.ctlE l v bare args hd
  | assign l q rhs =>
    cases q with
    | var x => exact goodK_assign hn.ctlE l x rhs hd
    | deref q =>
      cases q with
      | var b => exact goodK_asgDeref hn l b rhs hd
      | _ => intro s sc h1; simp [codeS1] at h1
    | _ => intro s sc h1; simp [codeS1] at h1
  | match_ l b x pats bodies =>
    match b with
    | none => exact goodK_match hn.ctlE hn.goodE hn.ctlB hn.goodB l x pats bodies hd
    | some false => exact goodK_matchRef hn.ctlB hn.goodB l x pats bodies hd
    | some true => exact goodK_matchMut hn l x pats bodies hd
  | _ => intro s sc h1; simp [codeS1] at h1

theorem nstK_succ (h : AllLe p C n) : NStK p (n + 1) := by
  have hn := h n (Nat.le_refl n)
  intro e hd
  cases e with
  | unit l => exact nst_nil (by simp [W2.fv])
  | int l v => exact nst_nil (by simp [W2.fv])
  | bool l v => exact nst_nil (by simp [W2.fv])
  | str l v => exact nst_nil (by simp [W2.fv])
  | coin l => exact nst_nil (by simp [W2.fv])
  | structLit l x => exact nst_nil (by simp [W2.fv])
  | read l q =>
    cases q with
    | var x => exact nstK_read l x
    | deref q => exact nstK_deref l q
    | selfField f => exact nstK_selfField l f
    | _ => intro s _ h1; simp [codeS1] at h1
  | borrow l q =>
    cases q with
    | var x => exact nstK_borrow l x
    | _ => intro s _ h1; simp [codeS1] at h1
  | destroy l x => exact nstK_destroy l x
  | discard l x => exact nstK_discard l x
  | forget l x => exact nstK_forget l x
  | event l x => exact nstK_event hn.nstE l x hd
  | bin l op a b => exact nstK_bin hn.ctlE hn.nstE l op a b hd
  | seq l a b => exact nstK_seq hn.ctlE hn.nstE hn.nstC l a b hd
  | onAbort l x g => exact nstK_onAbort hn.ctlB hn.nstB hn.nstE l x g hd
  | abort l v => exact nstK_abort hn.nstE l v hd
  | let_ l x ann a b => exact nstK_let hn.ctlE hn.ctlC hn.nstE hn.nstC l x ann a b hd
  | if_ l c t e => exact nstK_if hn.ctlE hn.nstE hn.ctlB hn.nstB l c t e hd
  | call l f ts cs args => exact nstK_call hn.nstA l f ts cs args hd
  | perform l c op args => exact nstK_perform hn.nstA l c op args hd
  | with_ l c hn' cs args body =>
    exact nstK_with n (fun m hm => (h m hm).ctlA) (fun m hm => (h m hm).nstA)
      (fun m hm => (h m hm).nstB) l c hn' cs args body hd
  | variant l v bare args => exact nstK_variant hn.ctlE hn.nstE l v bare args hd
  | assign l q rhs =>
    cases q with
    | var x => exact nstK_assign l x rhs
    | deref q =>
      cases q with
      | var b => exact nstK_asgDeref hn l b rhs hd
      | _ => intro s _ h1; simp [codeS1] at h1
    | _ => intro s _ h1; simp [codeS1] at h1
  | match_ l b x pats bodies =>
    match b with
    | none => exact nstK_match_arms hn.ctlE hn.nstE hn.ctlB hn.nstB l x pats bodies hd
    | some false => exact nstK_matchRef hn.ctlB hn.nstB l x pats bodies hd
    | some true => exact nstK_matchMut hn l x pats bodies hd
  | _ => intro s _ h1; simp [codeS1] at h1

/-- Frame ownership of `chkKind` at `n + 1`, by cases (decision 2482). -/
theorem frK_succ (h : AllLe p C n) : FrK p (n + 1) := by
  have hn := h n (Nat.le_refl n)
  intro e
  cases e with
  | unit l => exact fr_lit (fun _ => rfl)
  | int l v => exact fr_lit (fun _ => rfl)
  | bool l v => exact fr_lit (fun _ => rfl)
  | str l v => exact fr_lit (fun _ => rfl)
  | coin l => exact fr_lit (fun _ => rfl)
  | structLit l x => exact frK_structLit l x
  | read l q =>
    cases q with
    | var x => exact frK_read l x
    | deref q => exact frK_deref l q
    | selfField f => exact frK_selfField l f
    | _ => intro s h1; simp [codeS1] at h1
  | borrow l q =>
    cases q with
    | var x => exact frK_borrow l x
    | _ => intro s h1; simp [codeS1] at h1
  | destroy l x => exact frK_destroy l x
  | discard l x => exact frK_discard l x
  | forget l x => exact frK_forget l x
  | event l x => exact frK_event hn.frE l x
  | bin l op a b => exact frK_bin hn.ctlE hn.frE l op a b
  | seq l a b => exact frK_seq hn.ctlE hn.frE hn.frC l a b
  | onAbort l x g => exact frK_onAbort hn.ctlB hn.frE l x g
  | abort l v => exact frK_abort hn.ctlE hn.frE hn.ctlB hn.frB l v
  | let_ l x ann a b => exact frK_let hn.ctlE hn.ctlC hn.frE hn.frC l x ann a b
  | if_ l c t e => exact frK_if hn.ctlE hn.frE hn.ctlB hn.frB l c t e
  | call l f ts cs args => exact frK_call hn.ctlA hn.frA hn.ctlB hn.frB l f ts cs args
  | perform l c op args => exact frK_perform hn.ctlA hn.frA hn.ctlB hn.frB l c op args
  | with_ l c hn' cs args body =>
    exact frK_with (fun m hm => (h m hm).ctlA) (fun m hm => (h m hm).frA) (fun m hm => (h m hm).ctlB)
      (fun m hm => (h m hm).frB) l c hn' cs args body
  | variant l v bare args => exact frK_variant hn.ctlE hn.frE l v bare args
  | assign l q rhs =>
    cases q with
    | var x => exact frK_assign hn.ctlE hn.frE l x rhs
    | deref q =>
      cases q with
      | var b => exact frK_asgDeref hn l b rhs
      | _ => intro s h1; simp [codeS1] at h1
    | _ => intro s h1; simp [codeS1] at h1
  | match_ l b x pats bodies =>
    match b with
    | none => exact frK_match hn.ctlE hn.frE hn.ctlB hn.frB l x pats bodies
    | some false => exact frK_matchRef hn.ctlB hn.frB l x pats bodies
    | some true => exact frK_matchMut hn l x pats bodies
  | _ => intro s h1; simp [codeS1] at h1

/-- `chkChain 1`: a bookkeeping step, then `chkExpr 0` reports. -/
theorem ctlC_one : CtlC p 1 := by
  intro e blk s _ hw _
  simp only [Check.chkChain, Check.chkExpr]
  qs_bindc; apply qs_modifyCtx; intro _ _
  exact qs_bind (fr_err _ _) (fun _ => fr_pure _) (qs_err hw.mute)

/-- `chkChain (n+1)` through `chkKind (n-1)` (`simC_succ`, …); at fuel 1 it reports at once. -/
theorem all_succ (hf : n < Check.fuel) (h : AllLe p C n) : All p C (n + 1) := by
  have hn := h n (Nat.le_refl n)
  have hC : SimC p C (n + 1) ∧ CtlC p (n + 1) ∧ GoodC p C (n + 1) ∧ NStC p (n + 1) ∧
      FrC p (n + 1) := by
    cases n with
    | zero =>
      exact ⟨fun _ _ hk => by omega, ctlC_one, fun _ _ hk => by omega, nstC_one, frC_one⟩
    | succ m =>
      have hm := h m (by omega)
      exact ⟨simC_succ hm.simK, ctlC_succ hm.ctlK, goodC_succ hm.goodK, nstC_succ hm.nstK,
        frC_succ hm.frK⟩
  obtain ⟨hsC, hcC, hgC, hnC, hfC⟩ := hC
  exact ⟨simE_succ hn.simK, simK_succ hf h, simB_succ hn.simE, hsC,
    simA_succ hn.simE hn.goodE hn.ctlE hn.frE, ctlE_succ hn.ctlK, ctlK_succ h, ctlB_succ hn.ctlE,
    hcC, ctlA_succ hn.ctlE, goodE_succ hn.goodK, goodK_succ hf h, goodB_succ hn.goodE,
    hgC, goodA_succ hn.goodE hn.ctlE, nstE_succ hn.nstK, nstK_succ h,
    nstB_succ hn.nstE, hnC, nstA_succ hn.ctlE hn.nstE, frE_succ hn.frK, frK_succ h,
    frB_succ hn.frE, hfC, frA_succ hn.ctlE hn.frE⟩

end

/-- The simulation, frame, site and no-stale-name statements at every fuel up to weir's. -/
theorem all_fuel {p : Program} {C : W2.Cert} : ∀ n ≤ Check.fuel, All p C n := by
  have : ∀ n ≤ Check.fuel, AllLe p C n := by
    intro n
    induction n with
    | zero => intro _ m hm; rw [Nat.le_zero.mp hm]; exact all_zero p C
    | succ n ih =>
      intro hn m hm
      rcases Nat.lt_or_ge m (n + 1) with h | h
      · exact ih (by omega) m (Nat.lt_succ_iff.mp h)
      · rw [Nat.le_antisymm hm h]; exact all_succ (by omega) (ih (by omega))
  exact fun n hn => this n hn n (Nat.le_refl n)

end KW.Refine
