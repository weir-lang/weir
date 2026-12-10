/-
The literal cases of the expression simulation (`()`, integers, booleans, strings, `coin`,
`Name {}`): weir's check changes nothing and `chk` types them alike.
-/
module

public import KW.Refine.SimSeqBase

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

section
variable {p : Program} {C : W2.Cert} {n : Nat}

/-- A literal's simulation, its type given. -/
theorem seq_sim_lit {e : Expr} {t : Ty} (hw : W2.tyW2 t = true)
    (hc : ∀ Γ, W2.chk p C Γ e = some ⟨t, Γ, [], []⟩)
    (hrun : ∀ s, Check.chkKind (n + 1) e s = (Check.Info.of (CTy.of t), s)) :
    SimAt p C (Check.chkKind (n + 1)) e (n + 1 + 1 - 3 * wd e) := by
  intro s Γ cm mk _ _ _ _ _ _ hi hgh _
  change ∃ o, _ = some o ∧ Post p C s Γ cm mk o (Check.chkKind (n + 1) e s).1
    (Check.chkKind (n + 1) e s).2 ∧ _
  rw [hrun s]
  exact ⟨_, hc Γ, seq_post_lit hi t _ rfl hw, fun _ r hr => (nomatch hr)⟩

theorem seq_ctl_lit {e : Expr} {i : Check.Info}
    (hrun : ∀ s, Check.chkKind (n + 1) e s = (i, s)) : CtlAt p (Check.chkKind (n + 1)) e := by
  intro s _ hw _ _
  change Ctl p s (Check.chkKind (n + 1) e s).2 ∧ WInv p (Check.chkKind (n + 1) e s).2 ∧
    Keep (W2.fv e) s (Check.chkKind (n + 1) e s).2 ∧ (asgs e = [] → GuardsQ s → StaleK s (Check.chkKind (n + 1) e s).2)
  rw [hrun s]
  exact ⟨Ctl.refl p s, hw, Keep.refl _ s, fun _ _ => StaleK.refl s⟩

theorem seq_good_lit {e : Expr} {i : Check.Info} (hi : i.ty.hasErr = false)
    (hrun : ∀ s, Check.chkKind (n + 1) e s = (i, s)) : GoodAt p C (Check.chkKind (n + 1)) e := by
  intro s sc _ _ _ _ _ _ _ _
  change (Check.chkKind (n + 1) e s).1.ty.hasErr = false
  rw [hrun s]
  exact hi

theorem simK_unit : ∀ (l : Nat), 3 * wd (.unit l) < n + 2 →
    SimAt p C (Check.chkKind (n + 1)) (.unit l) (n + 1 + 1 - 3 * wd (.unit l)) :=
  fun _ _ => seq_sim_lit (t := .unit) rfl (fun _ => rfl) (fun _ => rfl)
theorem simK_int : ∀ (l : Nat) (v : Int), 3 * wd (.int l v) < n + 2 →
    SimAt p C (Check.chkKind (n + 1)) (.int l v) (n + 1 + 1 - 3 * wd (.int l v)) :=
  fun _ _ _ => seq_sim_lit (t := .int) rfl (fun _ => rfl) (fun _ => rfl)
theorem simK_bool : ∀ (l : Nat) (v : Bool), 3 * wd (.bool l v) < n + 2 →
    SimAt p C (Check.chkKind (n + 1)) (.bool l v) (n + 1 + 1 - 3 * wd (.bool l v)) :=
  fun _ _ _ => seq_sim_lit (t := .bool) rfl (fun _ => rfl) (fun _ => rfl)
theorem simK_str : ∀ (l : Nat) (v : String), 3 * wd (.str l v) < n + 2 →
    SimAt p C (Check.chkKind (n + 1)) (.str l v) (n + 1 + 1 - 3 * wd (.str l v)) :=
  fun _ _ _ => seq_sim_lit (t := .str) rfl (fun _ => rfl) (fun _ => rfl)
theorem simK_coin : ∀ (l : Nat), 3 * wd (.coin l) < n + 2 →
    SimAt p C (Check.chkKind (n + 1)) (.coin l) (n + 1 + 1 - 3 * wd (.coin l)) :=
  fun _ _ => seq_sim_lit (t := .bool) rfl (fun _ => rfl) (fun _ => rfl)

theorem ctlK_unit : ∀ (l : Nat), CtlAt p (Check.chkKind (n + 1)) (.unit l) :=
  fun _ => seq_ctl_lit (fun _ => rfl)
theorem ctlK_int : ∀ (l : Nat) (v : Int), CtlAt p (Check.chkKind (n + 1)) (.int l v) :=
  fun _ _ => seq_ctl_lit (fun _ => rfl)
theorem ctlK_bool : ∀ (l : Nat) (v : Bool), CtlAt p (Check.chkKind (n + 1)) (.bool l v) :=
  fun _ _ => seq_ctl_lit (fun _ => rfl)
theorem ctlK_str : ∀ (l : Nat) (v : String), CtlAt p (Check.chkKind (n + 1)) (.str l v) :=
  fun _ _ => seq_ctl_lit (fun _ => rfl)
theorem ctlK_coin : ∀ (l : Nat), CtlAt p (Check.chkKind (n + 1)) (.coin l) :=
  fun _ => seq_ctl_lit (fun _ => rfl)

theorem goodK_unit : ∀ (l : Nat), 3 * wd (.unit l) < n + 2 →
    GoodAt p C (Check.chkKind (n + 1)) (.unit l) :=
  fun _ _ => seq_good_lit rfl (fun _ => rfl)
theorem goodK_int : ∀ (l : Nat) (v : Int), 3 * wd (.int l v) < n + 2 →
    GoodAt p C (Check.chkKind (n + 1)) (.int l v) :=
  fun _ _ _ => seq_good_lit rfl (fun _ => rfl)
theorem goodK_bool : ∀ (l : Nat) (v : Bool), 3 * wd (.bool l v) < n + 2 →
    GoodAt p C (Check.chkKind (n + 1)) (.bool l v) :=
  fun _ _ _ => seq_good_lit rfl (fun _ => rfl)
theorem goodK_str : ∀ (l : Nat) (v : String), 3 * wd (.str l v) < n + 2 →
    GoodAt p C (Check.chkKind (n + 1)) (.str l v) :=
  fun _ _ _ => seq_good_lit rfl (fun _ => rfl)
theorem goodK_coin : ∀ (l : Nat), 3 * wd (.coin l) < n + 2 →
    GoodAt p C (Check.chkKind (n + 1)) (.coin l) :=
  fun _ _ => seq_good_lit rfl (fun _ => rfl)

/-! ## `Name {}` -/

theorem seq_structDecl (p : Program) (x : String) : Check.structDecl p x = findStruct p x := rfl

theorem simK_structLit : ∀ (l : Nat) (x : String), 3 * wd (.structLit l x) < n + 2 →
    SimAt p C (Check.chkKind (n + 1)) (.structLit l x) (n + 1 + 1 - 3 * wd (.structLit l x)) := by
  intro l x _ s Γ cm mk _ _ _ _ _ _ hi hgh
  have hm := hi.mute
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  split
  · exact qs_err_bind hm (fun _ => fr_pure _)
  · apply qs_pure
    rename_i h
    rw [hi.prog, seq_structDecl] at h
    have hs : (findStruct p x).isSome = true := by cases hf : findStruct p x <;> simp_all
    exact ⟨_, by simp [W2.chk, hs], seq_post_lit hi (.struct x) _ rfl rfl,
      fun _ r hr => (nomatch hr)⟩

theorem ctlK_structLit : ∀ (l : Nat) (x : String), CtlAt p (Check.chkKind (n + 1)) (.structLit l x) := by
  intro l x s _ hw
  have hm := hw.mute
  simp only [Check.chkKind]
  qs_tac
  exact ⟨Ctl.refl p s, hw, Keep.refl _ s, fun _ _ => StaleK.refl s⟩

theorem goodK_structLit : ∀ (l : Nat) (x : String), 3 * wd (.structLit l x) < n + 2 →
    GoodAt p C (Check.chkKind (n + 1)) (.structLit l x) := by
  intro l x _ s sc _ _ hw _ _ _ _
  have hm := hw.mute
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  split
  · exact qs_err_bind hm (fun _ => fr_pure _)
  · exact qs_pure rfl

end

end KW.Refine
