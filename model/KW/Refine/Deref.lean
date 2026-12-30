/-
Weir's read `*…*x` through borrow locals (decision 3400): quiet specs of `placeTy` over a deref
chain, `frozenCopy` and `readOrigins`.
-/
module

public import KW.Refine.Stale
public import KW.Refine.SimConsume

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CTy)

/-- `*…*x` is rooted at the local `x`, not at `self`. -/
theorem derefVar_root : ∀ {q : Place}, derefVar q = true →
    Check.placeSelfRooted q = false ∧ Check.placeRoot q = some (W2.placeName q) ∧
      W2.placeName q ≠ "self"
  | .var x, h => by
    simp only [derefVar, bne_iff_ne, ne_eq] at h
    simp [Check.placeSelfRooted, Check.placeRoot, W2.placeName, h]
  | .deref q, h => by
    simp only [derefVar] at h
    simpa only [Check.placeSelfRooted, Check.placeRoot, W2.placeName] using derefVar_root h
  | .selfField _, h | .field .., h => by simp [derefVar] at h


/-! ## `placeTy` -/

/-- `placeTy` of a local other than `self`: its type, the local not moved (`movedUse` reports), and
no dead node among what its origins reach (`checkDeps` reports, S1b). -/
theorem qs_placeTy_var {x : String} {l : Nat} {s : St} {P : CTy × Bool → St → Prop}
    (hm : s.mute = 0) (hx : x ≠ "self")
    (h : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) →
      ¬ (s.flow.get id = false ∧ Check.isCopy s.prog (s.ctx.locals.getD id default).ty = false) →
      (∀ o ∈ s.flow.reach (s.flow.orig id), o ≠ id → DeadF s.prog s s.flow o = false) →
      P ((s.ctx.locals.getD id default).ty, false) s) :
    QS (Check.placeTy (.var x) l) s P := by
  rw [Check.placeTy]
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_prog; intro _ _
  split <;> (try contradiction)
  · exact absurd (Place.var.inj ‹_›) hx
  rename_i heq; cases heq
  qs_bindc
  refine cons_qs_lookupLocal (fun id hb => ?_) (fun _ => ?_)
  · dsimp only; intro _ _
    qs_bindc; apply qs_local; intro _ _
    qs_bindc; apply qs_owned; intro _ _
    split
    · qs_bindc; exact qs_movedUse hm
    · rename_i hmv
      qs_bindc
      refine qs_mono (qs_checkDeps_ok hm) fun _ _ ⟨hs, hd⟩ _ _ => ?_
      subst hs
      refine qs_pure (h id hb (fun ⟨h1, h2⟩ => hmv ?_) hd)
      simp only [Array.getD_eq_getD_getElem?] at h2
      simp [h1, h2]
  · intro _ _; qs_bindc; exact qs_err hm

/-- `placeTy` of `*q`: the referent type of `q`'s (W-Type unless a borrow, a box, a region
`Ref`/box, `!` or the error type). -/
theorem qs_placeTy_deref {q : Place} {l : Nat} {s : St} {P : CTy × Bool → St → Prop}
    (hm : s.mute = 0)
    (h : QS (Check.placeTy q l) s fun r s1 => s1.mute = s.mute →
      (∀ u, r.1 = .ref u ∨ r.1 = .refMut u ∨ r.1 = .box u ∨ (∃ g, r.1 = .rbox g u) ∨
        (∃ g, r.1 = .rref g u) → P (u, false) s1) ∧
      (r.1 = .never → P (.never, false) s1) ∧ (r.1 = .err → P (.err, false) s1)) :
    QS (Check.placeTy (.deref q) l) s P := by
  rw [Check.placeTy]
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_prog; intro _ _
  dsimp only
  refine qs_bind' (fr_placeTy _ _) (fun _ => by fr_tac) (qs_mono h fun r s1 hr hm1 _ => ?_)
  obtain ⟨hu, hn, he⟩ := hr hm1
  obtain ⟨t, b⟩ := r
  dsimp only at hu hn he ⊢
  split
  · exact qs_pure (hu _ (.inl rfl))
  · exact qs_pure (hu _ (.inr (.inl rfl)))
  · exact qs_pure (hu _ (.inr (.inr (.inl rfl))))
  · exact qs_pure (hu _ (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))))
  · exact qs_pure (hu _ (.inr (.inr (.inr (.inr ⟨_, rfl⟩)))))
  · exact qs_pure (hn rfl)
  · qs_bindc; exact qs_errMsg (hm1.trans hm)
  · exact qs_pure (he rfl)
  · qs_bindc; exact qs_err (hm1.trans hm)

/-- `placeTy` of `*…*x` changes nothing when quiet; its type keeps a property `R` of `x`'s type
that every step through a borrow keeps. -/
theorem qs_placeTy_chain {x : String} {l : Nat} {s : St} {R : CTy → Prop} (hm : s.mute = 0)
    (hR : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) →
      R (s.ctx.locals.getD id default).ty)
    (hstep : ∀ t, R t → (∀ u, t = .ref u ∨ t = .refMut u ∨ t = .box u ∨ (∃ g, t = .rbox g u) ∨
        (∃ g, t = .rref g u) → R u) ∧
      (t = .never → R .never) ∧ (t = .err → R .err)) :
    ∀ q, derefVar q = true → W2.placeName q = x →
      QS (Check.placeTy q l) s fun r s' => s' = s ∧ R r.1
  | .var y, hd, hn => by
    simp only [W2.placeName] at hn; subst hn
    exact qs_placeTy_var hm (derefVar_root hd).2.2 fun id hb _ _ => ⟨rfl, hR id hb⟩
  | .deref q, hd, hn => by
    refine qs_placeTy_deref hm (qs_mono (qs_placeTy_chain hm hR hstep q hd hn)
      fun r s1 ⟨hs1, hr⟩ _ => ?_)
    obtain ⟨hu, hn, he⟩ := hstep _ hr
    exact ⟨fun u h => ⟨hs1, hu u h⟩, fun h => ⟨hs1, hn h⟩, fun h => ⟨hs1, he h⟩⟩
  | .selfField _, hd, _ | .field .., hd, _ => by simp [derefVar] at hd

/-- `placeTy` of `*…*x` for a borrow local `x` of `check₂`'s entry `r`, alive once weir's quiet
`checkDeps` finds no dead node `x`'s origins reach (`corr_alive`, S1b): `r`'s origins are alive and
`check₂`'s `derefPlace` succeeds with the same type, its origins among what `r`'s reach. -/
theorem qs_placeTy_ref {p : Program} {s : St} {Γ : W2.Ctx} {l : Nat} {x : String} {r : W2.RefE}
    (hm : s.mute = 0)
    (hT : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) →
      (s.ctx.locals.getD id default).ty = CTy.of r.ty)
    (hf : Γ.find x = some (.ref r)) (htw : W4.tyW4 r.ty = true)
    (hal : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) →
      (∀ o ∈ s.flow.reach (s.flow.orig id), o ≠ id → DeadF s.prog s s.flow o = false) →
      Γ.alive p r.os = true) :
    ∀ q, derefVar q = true → W2.placeName q = x →
      QS (Check.placeTy q l) s fun res s' => s' = s ∧ Γ.alive p r.os = true ∧
        ∃ T os, W2.derefPlace p Γ q = some (T, os) ∧
        res.1 = CTy.of T ∧ W4.tyW4 T = true ∧ ∀ n ∈ os, n ∈ Γ.reach r.os
  | .var y, hd, hn => by
    simp only [W2.placeName] at hn; subst hn
    refine qs_placeTy_var hm (derefVar_root hd).2.2 fun id hb _ hdp =>
      ⟨rfl, hal id hb hdp, r.ty, r.os, ?_, hT id hb, htw, fun _ h => Soundness.Ctx.reachF_self _ _ _ h⟩
    simp [W2.derefPlace, hf, hal id hb hdp]
  | .deref q, hd, hn => by
    refine qs_placeTy_deref hm (qs_mono (qs_placeTy_ref (p := p) hm hT hf htw hal q hd hn)
      fun res s1 ⟨hs1, hal', T, os, hq, ht, hw, hsub⟩ _ => ?_)
    rw [ht]
    cases T with
    | ref T' =>
      refine ⟨fun u hu => ?_, fun h => absurd h (by simp [CTy.of]),
        fun h => absurd h (by simp [CTy.of])⟩
      have hu' : u = CTy.of T' := by
        rcases hu with h | h | h | ⟨_, h⟩ | ⟨_, h⟩ <;>
          simp only [CTy.of, CTy.ref.injEq, reduceCtorEq] at h
        exact h.symm
      subst hu'
      refine ⟨hs1, hal', T', Γ.reach os, by simp [W2.derefPlace, hq], rfl, by simpa [W4.tyW4] using hw,
        fun n hn => Soundness.Ctx.reach_reach (Soundness.Ctx.reach_mono hsub hn)⟩
    | _ =>
      refine ⟨fun u hu => ?_, fun h => ?_, fun h => ?_⟩ <;>
        simp_all [CTy.of, W4.tyW4, W2.tyW2]
  | .selfField _, hd, _ | .field .., hd, _ => by simp [derefVar] at hd

/-- A step of `qs_placeTy_refM`: `*q` where `q`'s type is `CTy.of T`, or (`q` the root of a
`match &mut` binder, S2b) `&mut` of `CTy.of u` with `T = .ref u`; weir's `placeTy` treats `&mut u`
as `&u` for a deref, `check₂`'s `derefPlace` does not look at `mu`. -/
theorem placeTy_refM_step {p : Program} {Γ : W2.Ctx} {r : W2.RefE} {q : Place} {s s1 : St}
    {res : CTy × Bool} {T : Ty} {os : List W2.Node} (hs1 : s1 = s) (hal' : Γ.alive p r.os = true)
    (hq : W2.derefPlace p Γ q = some (T, os))
    (ht : res.1 = CTy.of T ∨ ∃ u, T = .ref u ∧ res.1 = .refMut (CTy.of u))
    (hw : W4.tyW4 T = true) (hsub : ∀ n ∈ os, n ∈ Γ.reach r.os) :
    let P : CTy × Bool → St → Prop := fun res s' => s' = s ∧ Γ.alive p r.os = true ∧
      ∃ T os, W2.derefPlace p Γ (.deref q) = some (T, os) ∧
        res.1 = CTy.of T ∧ W4.tyW4 T = true ∧ ∀ n ∈ os, n ∈ Γ.reach r.os
    (∀ u, res.1 = .ref u ∨ res.1 = .refMut u ∨ res.1 = .box u ∨ (∃ g, res.1 = .rbox g u) ∨
        (∃ g, res.1 = .rref g u) → P (u, false) s1) ∧
      (res.1 = .never → P (.never, false) s1) ∧ (res.1 = .err → P (.err, false) s1) := by
  intro P
  -- the referent: `T = .ref T'`, `res.1` its `&` or `&mut`
  have hfin : ∀ T', T = .ref T' → (res.1 = .ref (CTy.of T') ∨ res.1 = .refMut (CTy.of T')) →
      (∀ u, res.1 = .ref u ∨ res.1 = .refMut u ∨ res.1 = .box u ∨ (∃ g, res.1 = .rbox g u) ∨
        (∃ g, res.1 = .rref g u) → P (u, false) s1) ∧
      (res.1 = .never → P (.never, false) s1) ∧ (res.1 = .err → P (.err, false) s1) := by
    intro T' hT hr
    subst hT
    refine ⟨fun u hu => ?_, fun h => ?_, fun h => ?_⟩
    · have hu' : u = CTy.of T' := by
        rcases hr with hr | hr <;> rw [hr] at hu <;>
          rcases hu with h | h | h | ⟨_, h⟩ | ⟨_, h⟩ <;>
          simp only [CTy.ref.injEq, CTy.refMut.injEq, reduceCtorEq] at h <;> exact h.symm
      subst hu'
      exact ⟨hs1, hal', T', Γ.reach os, by simp [W2.derefPlace, hq], rfl,
        by simpa [W4.tyW4] using hw,
        fun n hn => Soundness.Ctx.reach_reach (Soundness.Ctx.reach_mono hsub hn)⟩
    · rcases hr with hr | hr <;> rw [hr] at h <;> cases h
    · rcases hr with hr | hr <;> rw [hr] at h <;> cases h
  rcases ht with ht | ⟨u, rfl, ht⟩
  · cases T with
    | ref T' => exact hfin T' rfl (.inl (by rw [ht]; rfl))
    | _ =>
      refine ⟨fun u hu => ?_, fun h => ?_, fun h => ?_⟩ <;>
        simp_all [CTy.of, W4.tyW4, W2.tyW2]
  · exact hfin u rfl (.inr ht)

/-- `qs_placeTy_ref` for a borrow local whose weir type is `CTy.of r.ty` or, a `match &mut` binder
(`RefLocM`'s `mu` case, S2b), `&mut` of `CTy.of u` with `r.ty = .ref u`: at the root `placeTy`
gives that type, under a deref the same as `derefPlace`. -/
theorem qs_placeTy_refM {p : Program} {s : St} {Γ : W2.Ctx} {l : Nat} {x : String} {r : W2.RefE}
    (hm : s.mute = 0)
    (hT : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) →
      (s.ctx.locals.getD id default).ty = CTy.of r.ty ∨
        ∃ u, r.ty = .ref u ∧ (s.ctx.locals.getD id default).ty = .refMut (CTy.of u))
    (hf : Γ.find x = some (.ref r)) (htw : W4.tyW4 r.ty = true)
    (hal : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) →
      (∀ o ∈ s.flow.reach (s.flow.orig id), o ≠ id → DeadF s.prog s s.flow o = false) →
      Γ.alive p r.os = true) :
    ∀ q, derefVar q = true → W2.placeName q = x →
      QS (Check.placeTy q l) s fun res s' => s' = s ∧ Γ.alive p r.os = true ∧
        ∃ T os, W2.derefPlace p Γ q = some (T, os) ∧
        (res.1 = CTy.of T ∨ ∃ u, T = .ref u ∧ res.1 = .refMut (CTy.of u)) ∧ W4.tyW4 T = true ∧
        ∀ n ∈ os, n ∈ Γ.reach r.os
  | .var y, hd, hn => by
    simp only [W2.placeName] at hn; subst hn
    refine qs_placeTy_var hm (derefVar_root hd).2.2 fun id hb _ hdp =>
      ⟨rfl, hal id hb hdp, r.ty, r.os, ?_, hT id hb, htw, fun _ h => Soundness.Ctx.reachF_self _ _ _ h⟩
    simp [W2.derefPlace, hf, hal id hb hdp]
  | .deref q, hd, hn =>
    qs_placeTy_deref hm (qs_mono (qs_placeTy_refM (p := p) hm hT hf htw hal q hd hn)
      fun _ _ ⟨hs1, hal', T, os, hq, ht, hw, hsub⟩ _ => by
        obtain ⟨h1, h2, h3⟩ := placeTy_refM_step hs1 hal' hq ht hw hsub
        exact ⟨fun u hu => let ⟨a, b, T, os, c, d, e⟩ := h1 u hu; ⟨a, b, T, os, c, .inl d, e⟩,
          fun h => let ⟨a, b, T, os, c, d, e⟩ := h2 h; ⟨a, b, T, os, c, .inl d, e⟩,
          fun h => let ⟨a, b, T, os, c, d, e⟩ := h3 h; ⟨a, b, T, os, c, .inl d, e⟩⟩)
  | .selfField _, hd, _ | .field .., hd, _ => by simp [derefVar] at hd

/-- `qs_placeTy_refM` under a deref: `placeTy` of `*…*x` and `derefPlace` agree on the type. -/
theorem qs_placeTy_refM_deref {p : Program} {s : St} {Γ : W2.Ctx} {l : Nat} {x : String}
    {r : W2.RefE} (hm : s.mute = 0)
    (hT : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) →
      (s.ctx.locals.getD id default).ty = CTy.of r.ty ∨
        ∃ u, r.ty = .ref u ∧ (s.ctx.locals.getD id default).ty = .refMut (CTy.of u))
    (hf : Γ.find x = some (.ref r)) (htw : W4.tyW4 r.ty = true)
    (hal : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) →
      (∀ o ∈ s.flow.reach (s.flow.orig id), o ≠ id → DeadF s.prog s s.flow o = false) →
      Γ.alive p r.os = true)
    (q : Place) (hd : derefVar q = true) (hn : W2.placeName q = x) :
    QS (Check.placeTy (.deref q) l) s fun res s' => s' = s ∧ Γ.alive p r.os = true ∧
      ∃ T os, W2.derefPlace p Γ (.deref q) = some (T, os) ∧
      res.1 = CTy.of T ∧ W4.tyW4 T = true ∧ ∀ n ∈ os, n ∈ Γ.reach r.os :=
  qs_placeTy_deref hm (qs_mono (qs_placeTy_refM (p := p) hm hT hf htw hal q hd hn)
    fun _ _ ⟨hs1, hal', _, _, hq, ht, hw, hsub⟩ _ => placeTy_refM_step hs1 hal' hq ht hw hsub)

/-- A use of `*…*x` for a local `x` of a dead frame node reports (R-Escape, `DeadSt.report`). -/
theorem nst_placeTy {s : St} {x : String} {id f l : Nat} (hm : s.mute = 0) (hdd : DeadSt s x id f) :
    ∀ q, derefVar q = true → W2.placeName q = x → QS (Check.placeTy q l) s fun _ _ => False
  | .var y, hd, hn => by
    simp only [W2.placeName] at hn; subst hn
    rw [Check.placeTy]
    qs_bindc; apply qs_getCtx; intro _ _
    qs_bindc; apply qs_prog; intro _ _
    split <;> (try contradiction)
    · exact absurd (Place.var.inj ‹_›) hdd.1
    rename_i heq; cases heq
    qs_bindc
    refine cons_qs_lookupLocal (fun id' hb => ?_) (fun hn => absurd hdd.2.1 (hn id))
    rw [hdd.2.1] at hb
    simp only [Option.some.injEq, Binding.loc.injEq] at hb
    subst hb
    dsimp only; intro _ _
    qs_bindc; apply qs_local; intro _ _
    qs_bindc; apply qs_owned; intro _ _
    split
    · qs_bindc; exact qs_movedUse hm
    · exact qs_bind (fr_checkDeps _ _) (fun _ => by fr_tac) (DeadSt.report hm hdd)
  | .deref q, hd, hn =>
    qs_placeTy_deref hm (qs_mono (nst_placeTy hm hdd q hd hn) fun _ _ h => h.elim)
  | .selfField _, hd, _ | .field .., hd, _ => by simp [derefVar] at hd

/-! ## `frozenCopy` and `readOrigins` -/


theorem noop_placeDeclTy (q) : NoOp (Check.placeDeclTy q) := by
  induction q with
  | deref r ih => rw [Check.placeDeclTy]; no_tac
  | field r f ih => rw [Check.placeDeclTy]; no_tac
  | _ => rw [Check.placeDeclTy]; no_tac
no_register noop_placeDeclTy

theorem noop_storageCells (q) : NoOp (Check.storageCells q) := by
  induction q with
  | deref r ih => rw [Check.storageCells]; no_tac
  | field r f ih => rw [Check.storageCells]; no_tac
  | gen pa g ih => rw [Check.storageCells]; no_tac
  | _ => rw [Check.storageCells] <;> first | (intros; simp_all; done) | no_tac
no_register noop_storageCells

theorem noop_cellTarget (q) : NoOp (Check.cellTarget q) := by
  induction q with
  | deref r ih => rw [Check.cellTarget]; no_tac
  | field r f ih => rw [Check.cellTarget]; no_tac
  | _ => rw [Check.cellTarget] <;> first | (intros; simp_all; done) | no_tac
no_register noop_cellTarget

theorem noop_regionOwnStore (r i t os l) : NoOp (Check.regionOwnStore r i t os l) := by
  unfold Check.regionOwnStore; no_tac
no_register noop_regionOwnStore

theorem noop_placeShared (q) : NoOp (Check.placeShared q) := by
  induction q with
  | deref r ih => rw [Check.placeShared]; no_tac <;> exact ih
  | field r f ih => rw [Check.placeShared]; no_tac <;> exact ih
  | _ => rw [Check.placeShared]; no_tac
no_register noop_placeShared

theorem noop_placeK (q) : NoOp (Check.placeK q) := by
  induction q with
  | deref r ih => rw [Check.placeK]; no_tac <;> try exact ih
  | field r f ih => rw [Check.placeK]; no_tac <;> try exact ih
  | gen pa g ih => rw [Check.placeK]; no_tac <;> try exact ih
  | _ => rw [Check.placeK]; no_tac
no_register noop_placeK

theorem noop_handleFrozen (p q) : NoOp (Check.handleFrozen p q) := by
  unfold Check.handleFrozen; no_tac
no_register noop_handleFrozen

theorem noop_handleCrossed (p q) : NoOp (Check.handleCrossed p q) := by
  unfold Check.handleCrossed; no_tac
no_register noop_handleCrossed

theorem noop_derefFrozen (r) : NoOp (Check.derefFrozen r) := by
  unfold Check.derefFrozen; no_tac
no_register noop_derefFrozen

/-- `frozenCopy` changes nothing when quiet (W-Type is its only effect). -/
theorem qs_frozenCopy {q : Place} {t : CTy} {l : Nat} {s : St} {P : Unit → St → Prop}
    (h : P () s) : QS (Check.frozenCopy q t l) s P := by
  unfold Check.frozenCopy
  qs_tac
  all_goals exact h

/-- `readOrigins` of `*…*x` in a program naming no `Ref` or `Gen`: what `x`'s origins reach. -/
theorem qs_readOrigins {q : Place} {s : St} {id : Nat} {P : List Nat → St → Prop}
    (hd : derefVar q = true) (hprog : Check.usesMut s.prog = false)
    (hb : ((binds s.ctx).find? (·.1 == W2.placeName q)).map (·.2) = some (.loc id))
    (h : P (s.flow.reach (s.flow.orig id)) s) : QS (Check.readOrigins (.deref q)) s P := by
  obtain ⟨hsr, hrt, -⟩ := derefVar_root hd
  unfold Check.readOrigins
  qs_bindc; apply qs_getCtx; intro _ _
  simp only [Check.placeSelfRooted, hsr, Check.placeRoot, hrt, Bool.false_eq_true, ↓reduceIte]
  qs_bindc
  refine cons_qs_lookupLocal (fun id' hb' => ?_) (fun hn => absurd hb (hn id))
  rw [hb] at hb'
  simp only [Option.some.injEq, Binding.loc.injEq] at hb'
  subst hb'
  dsimp only; intro _ _
  qs_bindc; apply qs_origins; intro _ _
  qs_bindc; refine qs_reach ?_
  intro _ _
  qs_bindc; apply qs_prog; intro _ _
  simp only [hprog, Bool.not_false, ↓reduceIte]
  exact qs_pure h

theorem noop_storedIn (r t) : NoOp (Check.storedIn r t) := by
  unfold Check.storedIn; no_tac
no_register noop_storedIn

theorem noop_storedInAll (t) (rs : List String) : NoOp (Check.storedInAll t rs) := by
  induction rs with
  | nil => rw [Check.storedInAll]; no_tac
  | cons r rs ih => rw [Check.storedInAll]; no_tac
no_register noop_storedInAll

theorem noop_valueRead (q os) : NoOp (Check.valueRead q os) := by
  unfold Check.valueRead; no_tac
no_register noop_valueRead

theorem noop_readOrigins (q) : NoOp (Check.readOrigins q) := by
  unfold Check.readOrigins; no_tac

/-! ## The read `*…*x` -/

/-- Weir's read `*…*x` changes nothing when quiet; its type keeps `qs_placeTy_chain`'s `R`, its
origins are what `x`'s reach. -/
theorem qs_derefRead {n l : Nat} {q : Place} {s : St} {R : CTy → Prop} (hm : s.mute = 0)
    (hprog : Check.usesMut s.prog = false) (hd : derefVar q = true)
    (hR : ∀ id, ((binds s.ctx).find? (·.1 == W2.placeName q)).map (·.2) = some (.loc id) →
      R (s.ctx.locals.getD id default).ty)
    (hstep : ∀ t, R t → (∀ u, t = .ref u ∨ t = .refMut u ∨ t = .box u ∨ (∃ g, t = .rbox g u) ∨
        (∃ g, t = .rref g u) → R u) ∧
      (t = .never → R .never) ∧ (t = .err → R .err)) :
    QS (Check.chkKind (n + 1) (.read l (.deref q))) s fun i s' => s' = s ∧ R i.ty := by
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  simp only [hprog, Bool.false_eq_true, ↓reduceIte, Check.noteMutRead_free hprog]
  refine qs_bind' (fr_placeTy _ _) (fun _ => by fr_tac)
    (qs_mono (qs_placeTy_chain hm hR hstep (.deref q) hd rfl) fun res s1 ⟨hs1, hr⟩ _ _ => ?_)
  subst hs1
  obtain ⟨t, b⟩ := res
  dsimp only at hr ⊢
  split
  · qs_bindc; exact qs_err hm
  qs_bindc
  refine qs_frozenCopy ?_
  intro _ _
  qs_bindc
  refine qs_noop (noop_readOrigins _) ?_
  intro _ _
  exact qs_pure ⟨rfl, hr⟩

end KW.Refine
