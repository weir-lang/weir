/-
`W2.chk` keeps every name of the context in place, `self` where it is and a held local held, in
the context after and in every abort point's context (`GMono`). It may own a moved local again
(step 8.6, `Ctx.reinit`), so `GMono` says nothing of ownership.
-/
module

public import KW.W2

@[expose] public section

namespace KW.Refine

/-- Entry-wise: `self` stays `self`, and a held local stays held. -/
def GEnt : W2.Entry → W2.Entry → Prop
  | .other, b => b = .other
  | .held t, b => b = .held t
  | _, _ => True

/-- `Δ` has `Γ`'s names, `self` where `Γ` has it and `Γ`'s held locals held. -/
def GMono : W2.Ctx → W2.Ctx → Prop
  | [], [] => True
  | (y, a) :: Γ, (z, b) :: Δ => y = z ∧ GEnt a b ∧ GMono Γ Δ
  | _, _ => False

theorem GEnt.refl : ∀ a : W2.Entry, GEnt a a
  | .other | .held _ => rfl
  | .loc _ _ | .cap _ | .ref _ | .inst _ | .selfS _ _ => trivial

theorem GEnt.trans : ∀ {a b c : W2.Entry}, GEnt a b → GEnt b c → GEnt a c
  | .other, _, _, h1, h2 => by subst h1; exact h2
  | .held _, _, _, h1, h2 => by subst h1; exact h2
  | .loc _ _, _, _, _, _ | .cap _, _, _, _, _ | .ref _, _, _, _, _ | .inst _, _, _, _, _
  | .selfS _ _, _, _, _, _ => trivial

theorem GMono.refl : ∀ Γ : W2.Ctx, GMono Γ Γ
  | [] => trivial
  | (_, a) :: Γ => ⟨rfl, GEnt.refl a, GMono.refl Γ⟩

theorem GMono.trans : ∀ {Γ Δ Θ : W2.Ctx}, GMono Γ Δ → GMono Δ Θ → GMono Γ Θ
  | [], [], [], _, _ => trivial
  | (_, _) :: _, (_, _) :: _, (_, _) :: _, ⟨e1, h1, r1⟩, ⟨e2, h2, r2⟩ =>
    ⟨e1.trans e2, h1.trans h2, GMono.trans r1 r2⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => nomatch h
  | [], [], _ :: _, _, h | _ :: _, _ :: _, [], _, h => nomatch h

theorem GMono.tail {y : String} {a : W2.Entry} {Γ : W2.Ctx} :
    ∀ {Δ : W2.Ctx}, GMono ((y, a) :: Γ) Δ → GMono Γ Δ.tail
  | [], h => nomatch h
  | (_, _) :: _, ⟨_, _, h⟩ => h

theorem GEnt.disown : ∀ a : W2.Entry, GEnt a a.disown
  | .other | .held _ => rfl
  | .loc _ _ | .cap _ | .ref _ | .inst _ | .selfS _ _ => trivial

theorem GEnt.hold : ∀ a : W2.Entry, GEnt a a.hold
  | .other | .held _ => rfl
  | .loc _ _ | .cap _ | .ref _ | .inst _ | .selfS _ _ => trivial

theorem GMono.disown (x : String) : ∀ Γ : W2.Ctx, GMono Γ (W2.Ctx.disown Γ x)
  | [] => trivial
  | (y, a) :: Γ => by
    simp only [W2.Ctx.disown]
    split
    · exact ⟨rfl, GEnt.disown a, GMono.refl Γ⟩
    · exact ⟨rfl, GEnt.refl a, GMono.disown x Γ⟩

theorem GMono.view (H : List String) : ∀ Γ : W2.Ctx, GMono Γ (W2.Ctx.view Γ H)
  | [] => trivial
  | (y, a) :: Γ => by
    refine ⟨rfl, ?_, GMono.view H Γ⟩
    split
    · exact GEnt.refl a
    · exact GEnt.disown a

theorem GMono.hold (H : List String) : ∀ Γ : W2.Ctx, GMono Γ (W2.Ctx.hold Γ H)
  | [] => trivial
  | (y, a) :: Γ => by
    refine ⟨rfl, ?_, GMono.hold H Γ⟩
    split
    · exact GEnt.hold a
    · exact GEnt.refl a

theorem GMono.restore : ∀ {Γ Δ : W2.Ctx}, GMono Γ Δ → GMono Γ (W2.Ctx.restore Δ Γ)
  | [], [], _ => trivial
  | (y, a) :: Γ, (z, b) :: Δ, ⟨e, h, r⟩ => by
    refine ⟨e, ?_, GMono.restore r⟩
    cases a with
    | other => simp only [GEnt] at h; subst h; rfl
    | held _ => simp only [GEnt] at h; subst h; rfl
    | loc _ _ | cap _ | ref _ | inst _ | selfS _ _ => trivial
  | [], _ :: _, h | _ :: _, [], h => nomatch h

theorem GEnt.join {p : Program} : ∀ {a b c e : W2.Entry}, GEnt a b → W2.Entry.join p b c = some e →
    GEnt a e
  | .other, b, c, e, h1, h2 => by
    simp only [GEnt] at h1 ⊢; subst h1
    cases c <;> simp only [W2.Entry.join, reduceCtorEq, Option.some.injEq] at h2
    exact h2.symm
  | .held t, b, c, e, h1, h2 => by
    simp only [GEnt] at h1 ⊢; subst h1
    cases c <;> simp only [W2.Entry.join, reduceCtorEq] at h2
    split at h2
    · cases h2; rfl
    · cases h2
  | .loc _ _, _, _, _, _, _ | .cap _, _, _, _, _, _ | .ref _, _, _, _, _, _
  | .inst _, _, _, _, _, _ | .selfS _ _, _, _, _, _, _ => trivial

theorem GMono.join {p : Program} : ∀ {Γ A B J : W2.Ctx}, GMono Γ A → W2.Ctx.join p A B = some J →
    GMono Γ J
  | [], [], [], J, _, h => by simp [W2.Ctx.join] at h; subst h; trivial
  | (y, a) :: Γ, (z, b) :: A, (w, c) :: B, J, ⟨e1, h1, r1⟩, h => by
    simp only [W2.Ctx.join] at h
    split at h
    · split at h
      · rename_i e r he hr
        cases h
        exact ⟨e1, h1.join he, GMono.join r1 hr⟩
      · cases h
    · cases h
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => nomatch h
  | [], [], _ :: _, _, _, h | _ :: _, _ :: _, [], _, _, h => by simp [W2.Ctx.join] at h

theorem GMono.joinAll {p : Program} {Γ : W2.Ctx} :
    ∀ {A J : W2.Ctx} {Ls : List W2.Ctx}, GMono Γ A → W2.joinAll p A Ls = some J → GMono Γ J
  | _, _, [], h, hj => by simp [W2.joinAll] at hj; subst hj; exact h
  | _, _, L :: Ls, h, hj => by
    simp only [W2.joinAll] at hj
    split at hj
    · exact GMono.joinAll (GMono.join h ‹_›) hj
    · cases hj

/-- `self` is found where it was. -/
theorem GMono.find_other {x : String} : ∀ {Γ Δ : W2.Ctx}, GMono Γ Δ → Γ.find x = some .other →
    Δ.find x = some .other
  | [], [], _, h => by simp [W2.Ctx.find] at h
  | (y, a) :: Γ, (z, b) :: Δ, ⟨e, ha, r⟩, h => by
    subst e
    simp only [W2.Ctx.find] at h ⊢
    split
    · rename_i hy; simp only [hy, ite_true, Option.some.injEq] at h; subst h; simp only [GEnt] at ha
      rw [ha]
    · rename_i hy; simp only [hy, Bool.false_eq_true, ite_false] at h; exact GMono.find_other r h
  | [], _ :: _, h, _ | _ :: _, [], h, _ => nomatch h

/-! ### W₄'s context updates rewrite borrow and `self` entries in place -/

/-- A map that keeps every name and moves each entry along `GEnt`. -/
theorem GMono.map_of (f : String × W2.Entry → String × W2.Entry)
    (hf : ∀ y e, ∃ b, f (y, e) = (y, b) ∧ GEnt e b) : ∀ Γ : W2.Ctx, GMono Γ (Γ.map f)
  | [] => trivial
  | (y, e) :: Γ => by
    obtain ⟨b, hb, hg⟩ := hf y e
    simp only [List.map_cons, hb]
    exact ⟨rfl, hg, GMono.map_of f hf Γ⟩

theorem GMono.prune (Γ : W2.Ctx) : GMono Γ (W2.Ctx.prune Γ) := by
  unfold W2.Ctx.prune
  refine GMono.map_of _ (fun y e => ?_) Γ
  cases e with
  | ref r => dsimp only; split <;> exact ⟨_, rfl, trivial⟩
  | _ => exact ⟨_, rfl, GEnt.refl _⟩

theorem GMono.setField (f : String) (b : Bool) (Γ : W2.Ctx) : GMono Γ (W2.Ctx.setField Γ f b) := by
  unfold W2.Ctx.setField
  refine GMono.map_of _ (fun y e => ?_) Γ
  cases e with
  | selfS h own => cases own <;> exact ⟨_, rfl, trivial⟩
  | _ => exact ⟨_, rfl, GEnt.refl _⟩

theorem GMono.setOs (x : String) (os : List W2.Node) : ∀ Γ : W2.Ctx, GMono Γ (W2.Ctx.setOs Γ x os)
  | [] => trivial
  | (y, a) :: Γ => by
    simp only [W2.Ctx.setOs]
    split
    · refine ⟨rfl, ?_, GMono.refl Γ⟩
      cases a <;> first | trivial | exact GEnt.refl _
    · exact ⟨rfl, GEnt.refl a, GMono.setOs x os Γ⟩

theorem GMono.killIn {Δ : W2.Ctx} {bad : W2.Node → Bool} :
    ∀ {Γ Γ' : W2.Ctx}, W2.Ctx.killIn Δ bad Γ = some Γ' → GMono Γ Γ'
  | [], Γ', h => by simp only [W2.Ctx.killIn, Option.some.injEq] at h; subst h; trivial
  | (y, e) :: Γ, Γ', h => by
    cases e with
    | ref r =>
      simp only [W2.Ctx.killIn] at h
      split at h
      · split at h
        · cases h
        · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨rfl, trivial, GMono.killIn hL⟩
      · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨rfl, trivial, GMono.killIn hL⟩
    | _ =>
      simp only [W2.Ctx.killIn] at h
      obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, GEnt.refl _, GMono.killIn hL⟩

theorem GMono.kill {Γ Γ' : W2.Ctx} {bad : W2.Node → Bool} (h : W2.Ctx.kill Γ bad = some Γ') :
    GMono Γ Γ' := GMono.killIn h

theorem GMono.retire {Γ Γ' : W2.Ctx} {n : Nat} {f : Option String}
    (h : W2.Ctx.retire Γ n f = some Γ') : GMono Γ Γ' := GMono.killIn h

theorem GMono.written {Γ Γ' : W2.Ctx} {n : Nat}
    (h : W2.Ctx.written Γ n = some Γ') : GMono Γ Γ' := GMono.killIn h

theorem GMono.killSharedIn {Δ : W2.Ctx} {bad : W2.Node → Bool} :
    ∀ {Γ Γ' : W2.Ctx}, W2.Ctx.killSharedIn Δ bad Γ = some Γ' → GMono Γ Γ'
  | [], Γ', h => by simp only [W2.Ctx.killSharedIn, Option.some.injEq] at h; subst h; trivial
  | (y, e) :: Γ, Γ', h => by
    cases e with
    | ref r =>
      simp only [W2.Ctx.killSharedIn] at h
      split at h
      · split at h
        · cases h
        · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨rfl, trivial, GMono.killSharedIn hL⟩
      · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨rfl, trivial, GMono.killSharedIn hL⟩
    | _ =>
      simp only [W2.Ctx.killSharedIn] at h
      obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, GEnt.refl _, GMono.killSharedIn hL⟩

theorem GMono.writtenThrough {Γ Γ' : W2.Ctx} {os : List W2.Node}
    (h : W2.Ctx.writtenThrough Γ os = some Γ') : GMono Γ Γ' := GMono.killSharedIn h

theorem GMono.reown (x : String) : ∀ Γ : W2.Ctx, GMono Γ (W2.Ctx.reown Γ x)
  | [] => trivial
  | (y, a) :: Γ => by
    simp only [W2.Ctx.reown]
    split
    · refine ⟨rfl, ?_, GMono.refl Γ⟩
      cases a <;> first | trivial | exact GEnt.refl _
    · exact ⟨rfl, GEnt.refl a, GMono.reown x Γ⟩

theorem GMono.reinit {Γ Γ' : W2.Ctx} {x : String} {n : Nat}
    (h : W2.Ctx.reinit Γ x n = some Γ') : GMono Γ Γ' := by
  obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (GMono.kill hk).trans (GMono.reown x Γk)

theorem GMono.use {p : Program} {Γ Γ' : W2.Ctx} {E : List Nat} {hs : List W2.Node}
    (h : W2.Ctx.use p Γ E hs = some Γ') : GMono Γ Γ' := by
  unfold W2.Ctx.use at h
  split at h
  · cases h
  · exact GMono.kill h

theorem GMono.callUse {p : Program} {C : W2.Cert} {Γ Γ' : W2.Ctx} {f : String} {caps : List String}
    {hs : List W2.Node} (h : W2.callUse p C Γ f caps hs = some Γ') : GMono Γ Γ' := by
  unfold W2.callUse at h
  dsimp only at h
  split at h
  · cases h
  · exact GMono.use h

theorem GMono.finUse {p : Program} {h : HandlerDecl} {caps : List String} {Γ Γ' : W2.Ctx}
    {hs : List W2.Node} (hf : W2.finUse p h caps Γ hs = some Γ') : GMono Γ Γ' := by
  unfold W2.finUse at hf
  split at hf
  · cases hf; exact GMono.refl Γ
  · exact GMono.use hf

theorem GMono.finArrs {p : Program} {h : HandlerDecl} {caps : List String} {Γ : W2.Ctx} :
    ∀ {rs rs' : List W2.Arr}, W2.finArrs p h caps rs = some rs' → (∀ r ∈ rs, GMono Γ r.ctx) →
      ∀ r ∈ rs', GMono Γ r.ctx
  | [], rs', hf, _ => by
    simp only [W2.finArrs, Option.some.injEq] at hf
    subst hf
    simp
  | r :: rs, rs', hf, hr => by
    simp only [W2.finArrs] at hf
    split at hf
    · cases hf
      intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact (hr r List.mem_cons_self).trans (GMono.finUse ‹W2.finUse p h caps r.ctx [] = some _›)
      · exact GMono.finArrs ‹W2.finArrs p h caps rs = some _›
          (fun x hx => hr x (List.mem_cons_of_mem _ hx)) r' hr'
    · cases hf

/-- A result whose context and abort points are `Γ`'s, modulo `GMono`. -/
def GOut (Γ : W2.Ctx) (o : W2.Out) : Prop := GMono Γ o.ctx ∧ ∀ r ∈ o.arr, GMono Γ r.ctx

theorem gout_refl (Γ : W2.Ctx) (t : Ty) (os : List W2.Node) : GOut Γ ⟨t, Γ, [], os⟩ :=
  ⟨GMono.refl Γ, by simp⟩

theorem gout_disown (Γ : W2.Ctx) (x : String) (t : Ty) (os : List W2.Node) :
    GOut Γ ⟨t, W2.Ctx.disown Γ x, [], os⟩ :=
  ⟨GMono.disown x Γ, by simp⟩

theorem guard_own {Γ : W2.Ctx} {arr : List W2.Arr} {f : W2.Arr → Bool}
    (h : ∀ r ∈ arr, GMono Γ r.ctx.tail) : ∀ L ∈ (arr.filter f).map (fun x => x.ctx.tail), GMono Γ L := by
  simp only [List.mem_map, List.mem_filter]
  rintro L ⟨r, ⟨hr, _⟩, rfl⟩
  exact h r hr

theorem guard_with_joined {p : Program} {Γ Γb Γa : W2.Ctx} {own : List W2.Ctx} {c : Prop} [Decidable c]
    (h : (if c then (match own with | [] => some Γb | L :: Ls => W2.joinAll p L Ls)
      else W2.joinAll p Γb own) = some Γa)
    (hb : GMono Γ Γb) (ho : ∀ L ∈ own, GMono Γ L) : GMono Γ Γa := by
  split at h
  · split at h
    · cases h; exact hb
    · exact GMono.joinAll (ho _ List.mem_cons_self) h
  · exact GMono.joinAll hb h

/-- The abort points that pass a `with` and those its clauses take through its capabilities. -/
theorem guard_with_pass {Γ : W2.Ctx} {arr : List W2.Arr} {f : W2.Arr → Bool}
    {h : HandlerDecl} {ce : W2.HCert} {caps : List String} {c : String}
    (hm : ∀ r ∈ arr, GMono Γ r.ctx.tail) :
    ∀ r ∈ (arr.filter f).map W2.Arr.tail ++ W2.withEscs h ce caps c arr, GMono Γ r.ctx := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact hm r' (List.mem_filter.mp hr').1
  · obtain ⟨r0, hr0, -, hr⟩ := W2.withEscs_mem hr
    rw [W2.escArrs_ctx hr]; exact hm r0 hr0

macro "gm_close" : tactic => `(tactic| first
  | (cases ‹some _ = some _›
     first
       | exact gout_refl _ _ _
       | exact gout_disown _ _ _ _
       | exact ⟨GMono.setField _ _ _, by simp⟩)
  | (simp only [reduceCtorEq] at *; done))

theorem guard_pushBinds_rev (bs : List (String × Ty)) : ∀ Γ : W2.Ctx,
    W2.pushBinds bs Γ = bs.reverse.foldr (fun b Γ => (b.1, W2.Entry.loc b.2 true) :: Γ) Γ := by
  induction bs with
  | nil => intro Γ; rfl
  | cons b bs ih =>
    intro Γ
    rw [List.reverse_cons, List.foldr_append]
    exact ih _

theorem guard_drop_mono : ∀ (L : List (String × Ty)) (Γ Δ : W2.Ctx),
    GMono (L.foldr (fun b Γ => (b.1, W2.Entry.loc b.2 true) :: Γ) Γ) Δ → GMono Γ (Δ.drop L.length)
  | [], _, _, h => h
  | (y, u) :: L, Γ, Δ, h => by
    cases Δ with
    | nil => exact (h : False).elim
    | cons d Δ1 =>
      obtain ⟨z, a⟩ := d
      obtain ⟨_, _, hr⟩ := h
      exact guard_drop_mono L Γ Δ1 hr

theorem guard_popBinds_mono (p : Program) (t : Ty) : ∀ (L : List (String × Ty)) (Γ Δ Γ' : W2.Ctx),
    W2.popBinds p t L Δ = some Γ' →
    GMono (L.foldr (fun b Γ => (b.1, W2.Entry.loc b.2 true) :: Γ) Γ) Δ → GMono Γ Γ'
  | [], Γ, Δ, Γ', h, hm => by
    simp only [W2.popBinds, Option.some.injEq] at h
    subst h
    exact hm
  | (y, u) :: L, Γ, Δ, Γ', h, hm => by
    cases Δ with
    | nil => simp [W2.popBinds] at h
    | cons d Δ1 =>
      obtain ⟨z, a⟩ := d
      cases a with
      | loc v own =>
        simp only [W2.popBinds] at h
        split at h
        · obtain ⟨_, _, hr⟩ := hm
          exact guard_popBinds_mono p t L Γ Δ1 Γ' h hr
        · cases h
      | _ => simp [W2.popBinds] at h

/-- `match &q`'s binders are pushed on top of the context. -/
theorem guard_pushRefs_eq (mt : Bool) (os : List W2.Node) (bs : List (String × Ty)) : ∀ Γ : W2.Ctx,
    W2.pushRefs mt os bs Γ =
      bs.reverse.map (fun b => (b.1, W2.Entry.ref ⟨.ref b.2, os, mt, false⟩)) ++ Γ := by
  induction bs with
  | nil => intro Γ; rfl
  | cons b bs ih =>
    intro Γ
    rw [List.reverse_cons, List.map_append, List.append_assoc]
    exact ih _

theorem guard_drop_append : ∀ (P Γ Δ : W2.Ctx), GMono (P ++ Γ) Δ → GMono Γ (Δ.drop P.length)
  | [], _, _, h => h
  | (y, e) :: P, Γ, Δ, h => by
    cases Δ with
    | nil => exact (h : False).elim
    | cons d Δ1 =>
      obtain ⟨z, a⟩ := d
      obtain ⟨_, _, hr⟩ := h
      exact guard_drop_append P Γ Δ1 hr

theorem guard_popRefs_mono : ∀ (L : List (String × Ty)) (P Γ Δ Γ' : W2.Ctx), P.length = L.length →
    W2.popRefs L Δ = some Γ' → GMono (P ++ Γ) Δ → GMono Γ Γ'
  | [], P, Γ, Δ, Γ', hl, h, hm => by
    simp only [W2.popRefs, Option.some.injEq] at h
    subst h
    cases P with
    | nil => exact hm
    | cons => simp at hl
  | (y, u) :: L, P, Γ, Δ, Γ', hl, h, hm => by
    cases P with
    | nil => simp at hl
    | cons q P =>
      cases Δ with
      | nil => simp [W2.popRefs] at h
      | cons d Δ1 =>
        obtain ⟨z, a⟩ := d
        obtain ⟨x, e⟩ := q
        cases a with
        | ref r =>
          simp only [W2.popRefs] at h
          split at h
          · obtain ⟨_, _, hr⟩ := hm
            exact guard_popRefs_mono L P Γ Δ1 Γ' (by simpa using hl) h hr
          · cases h
        | _ => simp [W2.popRefs] at h

theorem guard_joinOut_mono {p : Program} {Γ : W2.Ctx} {ot oe j : W2.Out} (ho : GOut Γ ot)
    (he : GOut Γ oe) (h : W2.joinOut p ot oe = some j) : GOut Γ j := by
  have harr : ∀ r ∈ ot.arr ++ oe.arr, GMono Γ r.ctx := by
    simp only [List.mem_append]
    rintro r (hr | hr)
    · exact ho.2 r hr
    · exact he.2 r hr
  simp only [W2.joinOut] at h
  split at h
  · cases h
    exact ⟨he.1, harr⟩
  · split at h
    · cases h
      exact ⟨ho.1, harr⟩
    · split at h
      · cases h
      · match hJ : W2.Ctx.join p ot.ctx oe.ctx with
        | none => simp [hJ] at h
        | some J =>
          simp only [hJ, Option.map, Option.some.injEq] at h
          subst h
          exact ⟨GMono.join ho.1 hJ, harr⟩

theorem guard_joinArms_mono (p : Program) {Γ : W2.Ctx} : ∀ (os : List W2.Out) (o j : W2.Out),
    GOut Γ o → (∀ o' ∈ os, GOut Γ o') → W2.joinArms p o os = some j → GOut Γ j
  | [], o, j, ho, _, h => by
    simp only [W2.joinArms, Option.some.injEq] at h
    subst h
    exact ho
  | o' :: os, o, j, ho, hos, h => by
    match hj : W2.joinOut p o o' with
    | none => simp [W2.joinArms, hj] at h
    | some j1 =>
      have h1 := guard_joinOut_mono ho (hos o' List.mem_cons_self) hj
      refine guard_joinArms_mono p os j1 j h1 (fun x hx => hos x (List.mem_cons_of_mem _ hx)) ?_
      simpa [W2.joinArms, hj] using h

theorem guard_arms_fin {p : Program} {Γ : W2.Ctx} {ox o : W2.Out} {os : List W2.Out} {j : W2.Out}
    (hx : GOut Γ ox) (hA : ∀ o' ∈ o :: os, GOut ox.ctx o')
    (hj : W2.joinArms p o os = some j) : GOut Γ ⟨j.ty, j.ctx, ox.arr ++ j.arr, j.os⟩ := by
  have hJ := guard_joinArms_mono p os o j (hA o List.mem_cons_self)
    (fun x hx' => hA x (List.mem_cons_of_mem _ hx')) hj
  refine ⟨hx.1.trans hJ.1, ?_⟩
  simp only [List.mem_append]
  rintro r (hr | hr)
  · exact hx.2 r hr
  · exact hx.1.trans (hJ.2 r hr)

theorem GMono.length : ∀ {Γ Δ : W2.Ctx}, GMono Γ Δ → Δ.length = Γ.length
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, ⟨_, _, r⟩ => by simp [GMono.length r]
  | [], _ :: _, h | _ :: _, [], h => nomatch h

theorem guard_ent_cons_ne {y : String} {e : W2.Entry} {Γ : W2.Ctx} {n : Nat}
    (hn : Γ.length ≠ n) : W2.Ctx.ent ((y, e) :: Γ) n = W2.Ctx.ent Γ n := by
  simp only [W2.Ctx.ent, List.reverse_cons]
  rcases Nat.lt_or_ge n Γ.length with hl | hl
  · rw [List.getElem?_append_left (by simpa using hl)]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem guard_ent_cons_eq {y : String} {e : W2.Entry} {Γ : W2.Ctx} :
    W2.Ctx.ent ((y, e) :: Γ) Γ.length = some e := by
  simp [W2.Ctx.ent, List.reverse_cons]

theorem guard_ownedOwner_ent {Γ : W2.Ctx} {n : Nat} (h : Γ.ownedOwner n = true) :
    ∀ a, Γ.ent n = some a → ∀ b, GEnt a b := by
  intro a ha b
  simp only [W2.Ctx.ownedOwner] at h
  rw [ha] at h
  cases a <;> first | trivial | (simp at h; done) | (revert h; decide) | (exact absurd h (by rfl))

/-- Holding the entry at level `n` (an owned owner) and unholding it afterwards keeps `GMono`. -/
theorem guard_modAt_hold (n : Nat) : ∀ (Γ Δ : W2.Ctx), (∀ a, Γ.ent n = some a → ∀ b, GEnt a b) →
    GMono (Γ.modAt n W2.Entry.hold) Δ → GMono Γ (Δ.modAt n W2.Entry.unhold)
  | [], Δ, _, h => by
    cases Δ with
    | nil => trivial
    | cons => exact (h : False).elim
  | (y, e) :: Γ, Δ, hH, h => by
    cases Δ with
    | nil =>
      simp only [W2.Ctx.modAt] at h
      split at h <;> exact (h : False).elim
    | cons d Δ =>
      obtain ⟨z, b⟩ := d
      simp only [W2.Ctx.modAt] at h
      split at h
      · rename_i hn
        obtain ⟨e1, -, r⟩ := h
        have hl : Δ.length = n := by rw [GMono.length r, hn]
        simp only [W2.Ctx.modAt, hl, ite_true]
        exact ⟨e1, hH e (hn ▸ guard_ent_cons_eq) _, r⟩
      · rename_i hn
        obtain ⟨e1, g, r⟩ := h
        have hl : Δ.length ≠ n := by
          rw [GMono.length r, W2.Ctx.length_modAt]; exact hn
        simp only [W2.Ctx.modAt, hl, ite_false]
        refine ⟨e1, g, guard_modAt_hold n Γ Δ (fun a ha => hH a ?_) r⟩
        rw [guard_ent_cons_ne hn]; exact ha

mutual
/-- `chk` keeps the context's names, `self` and its held locals (`GOut`). -/
theorem guard_chk_mono (p : Program) (C : W2.Cert) :
    ∀ (e : Expr) (Γ : W2.Ctx) (o : W2.Out), W2.chk p C Γ e = some o → GOut Γ o := by
  intro e Γ o h
  cases e with
  | unit | int | bool | str | coin | structLit | destroy | discard | forget | borrow =>
    simp only [W2.chk] at h
    repeat' split at h
    all_goals gm_close
  | borrowMut =>
    simp only [W2.chk] at h
    repeat' split at h
    all_goals first
      | (obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
         exact ⟨GMono.written hL, by simp⟩)
      | gm_close
  | read l pl =>
    cases pl
    case field q f =>
      obtain ⟨t, -, rfl⟩ := W2.chk_readField_eq h
      exact gout_refl _ _ _
    all_goals simp only [W2.chk] at h
    all_goals repeat' split at h
    all_goals gm_close
  | destroyCaps | project | tracked | pool | genNew
  | genGet | genSet | genFree | genLive => simp [W2.chk] at h
  | new l c lit =>
    obtain ⟨r, ol, -, hl, rfl⟩ := W2.chk_new_eq h
    exact guard_chk_mono p C lit Γ ol hl
  | arena l c =>
    obtain ⟨-, rfl⟩ := W2.chk_arena_eq h
    exact gout_refl _ _ _
  | allocRef l lk q e =>
    obtain ⟨x, ov, -, hv, hr⟩ := W2.chk_allocRef_eq h
    obtain ⟨hc, ha, -⟩ := W2.refOut_eq hr
    have iv := guard_chk_mono p C e Γ ov hv
    exact ⟨hc ▸ iv.1, ha ▸ iv.2⟩
  | activate l x body =>
    obtain ⟨n, ob, -, hown, hb, ha⟩ := W2.chk_activate_eq h
    obtain ⟨y, Γb, hc, rfl⟩ := W2.actOut_eq ha
    have ib := guard_chk_mono p C body _ ob hb
    have hH := guard_ownedOwner_ent hown
    refine ⟨guard_modAt_hold n Γ Γb hH ?_, ?_⟩
    · have := ib.1; rw [hc] at this; exact this.2.2
    · simp only [List.mem_map]
      rintro _ ⟨r, hr, rfl⟩
      exact guard_modAt_hold n Γ _ hH (GMono.tail (ib.2 r hr))
  | assign l q a =>
    simp only [W2.chk] at h
    split at h
    · cases h
    · rename_i oa ha
      have ia := guard_chk_mono p C a Γ oa ha
      split at h
      · cases h; exact ia
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (simp only [reduceCtorEq] at h; done)
        | (cases h; exact ia)
        | (obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
           first
             | exact ⟨ia.1.trans ((GMono.kill hk).trans (GMono.setOs _ _ _)), ia.2⟩
             | exact ⟨ia.1.trans (GMono.written hk), ia.2⟩
             | exact ⟨ia.1.trans (GMono.reinit hk), ia.2⟩
             | exact ⟨ia.1.trans (GMono.writtenThrough hk), ia.2⟩
             | exact ⟨ia.1.trans (GMono.retire hk), ia.2⟩
             | exact ⟨ia.1.trans (GMono.kill hk), ia.2⟩)
  | match_ l b x pats bodies =>
    cases b with
    | some mt =>
      cases x with
      | read l' q =>
        simp only [W2.chk] at h
        repeat' split at h
        all_goals first
          | (cases h; done)
          | (cases h; exact gout_refl _ _ _)
          | exact guard_joinArms_mono p _ _ _
              (guard_armRefs_mono p C Γ _ _ _ _ _ _ ‹W2.armRefs p C Γ _ _ _ _ _ = some _› _
                List.mem_cons_self)
              (fun o' ho' => guard_armRefs_mono p C Γ _ _ _ _ _ _
                ‹W2.armRefs p C Γ _ _ _ _ _ = some _› o' (List.mem_cons_of_mem _ ho')) h
      | _ => simp [W2.chk] at h
    | none =>
      simp only [W2.chk] at h
      split at h
      · cases h
      · rename_i ox hx
        have ix := guard_chk_mono p C x Γ ox hx
        split at h
        · cases h; exact ix
        · repeat' split at h
          all_goals first
            | (cases h; done)
            | (cases h; exact ix)
            | (cases h; exact guard_arms_fin ix (guard_armOuts_mono p C ox.ctx _ _ _ _ ‹W2.armOuts p C ox.ctx _ _ _ = some _›) ‹W2.joinArms p _ _ = some _›)
  | variant l v bare args =>
    simp only [W2.chk] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         exact guard_chkArgs_mono p C args _ _ _ _ ‹W2.chkArgs p C Γ [] _ args = some _›)
  | let_ l x ann a b =>
    simp only [W2.chk] at h
    split at h
    · cases h
    · rename_i oa ha
      have ia := guard_chk_mono p C a Γ oa ha
      split at h
      · cases h; exact ia
      split at h
      · cases h
      split at h
      · split at h
        · cases h
          have ib := guard_chk_mono p C b _ _ ‹W2.chk p C _ b = some _›
          refine ⟨ia.1.trans (ib.1.2.2.trans (GMono.prune _)), ?_⟩
          simp only [List.mem_append, List.mem_map]
          rintro r (hr | ⟨r', hr', rfl⟩)
          · exact ia.2 r hr
          · exact ia.1.trans (GMono.tail (ib.2 r' hr'))
        · cases h
      · cases h
  | seq l a b | bin l _ a b =>
    simp only [W2.chk] at h
    split at h
    · cases h
    · rename_i oa ha
      have ia := guard_chk_mono p C a Γ oa ha
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact ia)
        | (cases h
           have ib := guard_chk_mono p C b _ _ ‹W2.chk p C oa.ctx b = some _›
           refine ⟨ia.1.trans ib.1, ?_⟩
           simp only [List.mem_append]
           rintro r (hr | hr)
           · exact ia.2 r hr
           · exact ia.1.trans (ib.2 r hr))
  | event l a =>
    simp only [W2.chk] at h
    split at h
    · cases h
    · rename_i oa ha
      have ia := guard_chk_mono p C a Γ oa ha
      repeat' split at h
      all_goals first | (cases h; done) | (cases h; exact ia)
  | if_ l c t e =>
    simp only [W2.chk] at h
    split at h
    · cases h
    · rename_i oc hc
      have ic := guard_chk_mono p C c Γ oc hc
      split at h
      · cases h; exact ic
      split at h
      · cases h
      split at h
      · rename_i ot oe ht he
        have it := guard_chk_mono p C t _ _ ht
        have ie := guard_chk_mono p C e _ _ he
        have harr : ∀ r ∈ oc.arr ++ ot.arr ++ oe.arr, GMono Γ r.ctx := by
          simp only [List.mem_append]
          rintro r ((hr | hr) | hr)
          · exact ic.2 r hr
          · exact ic.1.trans (it.2 r hr)
          · exact ic.1.trans (ie.2 r hr)
        repeat' split at h
        all_goals first
          | (cases h; done)
          | (cases h; exact ⟨ic.1.trans ie.1, harr⟩)
          | (cases h; exact ⟨ic.1.trans it.1, harr⟩)
          | (cases h; exact ⟨GMono.join (ic.1.trans it.1) ‹_›, harr⟩)
      · cases h
  | abort l a =>
    simp only [W2.chk] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         have ia := guard_chk_mono p C a Γ _ ‹W2.chk p C Γ a = some _›
         first
           | exact ia
           | (refine ⟨ia.1, ?_⟩
              simp only [List.mem_append, List.mem_singleton]
              rintro r (hr | rfl)
              · exact ia.2 r hr
              · exact ia.1))
  | onAbort l x g =>
    simp only [W2.chk] at h
    split at h
    · cases h
    split at h
    · cases h
    · rename_i og hg
      have ig := guard_chk_mono p C g _ og hg
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      · rename_i ox hx
        have ix := guard_chk_mono p C x _ ox hx
        split at h
        · cases h
        · rename_i arr harr
          cases h
          refine ⟨GMono.restore ((GMono.hold _ Γ).trans ix.1), fun r' hr' => ?_⟩
          obtain ⟨r, hr, og', hog', -, rfl⟩ := W2.guardArrs_mem harr r' hr'
          exact ((GMono.restore ((GMono.hold _ Γ).trans (ix.2 r hr))).trans
            (GMono.prune _)).trans (guard_chk_mono p C g _ og' hog').1
  | call l f _ caps args =>
    simp only [W2.chk] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         exact guard_chkArgs_mono p C args _ _ _ _ ‹W2.chkArgs p C Γ [] _ args = some _›)
      | (cases h
         have ia := guard_chkArgs_mono p C args _ _ _ _ ‹W2.chkArgs p C Γ [] _ args = some _›
         have hk := ia.1.trans (GMono.callUse ‹W2.callUse p C _ _ _ _ = some _›)
         refine ⟨hk, ?_⟩
         simp only [List.mem_append]
         rintro r (hr | hr)
         · exact ia.2 r hr
         · rw [W2.callArrs_ctx hr]; exact hk)
  | perform l c op args =>
    simp only [W2.chk] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         have ia := guard_chkArgs_mono p C args _ _ _ _ ‹W2.chkArgs p C Γ [] _ args = some _›
         first
           | exact ia
           | (refine ⟨ia.1, ?_⟩
              simp only [List.mem_append, List.mem_singleton]
              rintro r (hr | rfl)
              · exact ia.2 r hr
              · exact ia.1))
      | (cases h
         have ia := guard_chkArgs_mono p C args _ _ _ _ ‹W2.chkArgs p C Γ [] _ args = some _›
         have hk := ia.1.trans (GMono.use ‹W2.Ctx.use p _ _ _ = some _›)
         first
           | exact ⟨hk, ia.2⟩
           | (refine ⟨hk, ?_⟩
              simp only [List.mem_append, List.mem_singleton]
              rintro r (hr | rfl)
              · exact ia.2 r hr
              · exact hk))
  | with_ l c hn caps args body =>
    simp only [W2.chk] at h
    repeat' split at h
    all_goals try (cases h; done)
    all_goals first
      | (cases h
         exact guard_chkArgs_mono p C args _ _ _ _ ‹W2.chkArgs p C Γ [] _ args = some _›)
      | (cases h
         have ia := guard_chkArgs_mono p C args _ _ _ _ ‹W2.chkArgs p C Γ [] _ args = some _›
         have ib := guard_chk_mono p C body _ _ ‹W2.chk p C _ body = some _›
         have hb := GMono.tail ib.1
         have hr : ∀ r : W2.Arr, r ∈ _ → GMono _ r.ctx.tail := fun r hr => GMono.tail (ib.2 r hr)
         have hj := guard_with_joined ‹(if _ then _ else _) = some _› hb (guard_own hr)
         have ha := hj.trans ((GMono.prune _).trans (GMono.finUse ‹W2.finUse p _ _ _ _ = some _›))
         have hpe := GMono.finArrs ‹W2.finArrs p _ _ _ = some _› (guard_with_pass hr)
         refine ⟨ia.1.trans ha, ?_⟩
         simp only [List.mem_append]
         rintro r ((hr' | hr') | hr')
         · exact ia.2 r hr'
         · exact ia.1.trans (hpe r hr')
         · first
             | simp at hr'
             | (rw [W2.escArrs_ctx hr']; exact ia.1.trans ha))
  | resume l k v =>
    simp only [W2.chk] at h
    split at h
    · split at h
      · cases h
      · rename_i ov hv
        have iv := guard_chk_mono p C v Γ ov hv
        repeat' split at h
        all_goals first
          | (cases h; done)
          | (cases h; exact iv)
          | (cases h; exact ⟨iv.1.trans (GMono.disown k _), iv.2⟩)
    · cases h
  | cancel l k =>
    simp only [W2.chk] at h
    repeat' split at h
    all_goals gm_close
  | queue | push | pop | dropEmpty => simp [W2.chk] at h
  | fieldLit l n fs args =>
    obtain ⟨ts, dead, aos, -, hc, -, -⟩ := W2.chk_fieldLit_eq h
    exact guard_chkArgs_mono p C args Γ [] ts _ hc
theorem guard_armOuts_mono (p : Program) (C : W2.Cert) (Γ : W2.Ctx)
    (en : EnumDecl) :
    ∀ (pats : List Pat) (bodies : List Expr) (outs : List W2.Out),
      W2.armOuts p C Γ en pats bodies = some outs → ∀ o ∈ outs, GOut Γ o
  | [], [], outs, h => by
    simp only [W2.armOuts, Option.some.injEq] at h
    subst h
    intro o ho
    cases ho
  | pat :: pats, body :: bodies, outs, h => by
    simp only [W2.armOuts] at h
    split at h
    · cases h
    · rename_i bs hbs
      split at h
      · cases h
      · rename_i ob hob
        have ib := guard_chk_mono p C body _ _ hob
        split at h
        · cases h
        · rename_i Γ' hΓ'
          split at h
          · cases h
          split at h
          · cases h
          · rename_i os hos
            cases h
            intro o ho
            rcases List.mem_cons.mp ho with rfl | ho'
            · have hib := ib.1
              rw [guard_pushBinds_rev] at hib
              refine ⟨(guard_popBinds_mono p ob.ty bs.reverse Γ ob.ctx Γ' hΓ' hib).trans
                (GMono.prune Γ'), ?_⟩
              intro r hr
              simp only [List.mem_map] at hr
              obtain ⟨r', hr', rfl⟩ := hr
              have hr2 := ib.2 r' hr'
              rw [guard_pushBinds_rev] at hr2
              have hd := guard_drop_mono bs.reverse Γ r'.ctx hr2
              rw [List.length_reverse] at hd
              exact hd
            · exact guard_armOuts_mono p C Γ en pats bodies os hos o ho'
  | [], _ :: _, _, h => by simp [W2.armOuts] at h
  | _ :: _, [], _, h => by simp [W2.armOuts] at h

theorem guard_armRefs_mono (p : Program) (C : W2.Cert) (Γ : W2.Ctx)
    (en : EnumDecl) (mt : Bool)
    (sos : List W2.Node) :
    ∀ (pats : List Pat) (bodies : List Expr) (outs : List W2.Out),
      W2.armRefs p C Γ en mt sos pats bodies = some outs → ∀ o ∈ outs, GOut Γ o
  | [], [], outs, h => by
    simp only [W2.armRefs, Option.some.injEq] at h
    subst h
    intro o ho
    cases ho
  | pat :: pats, body :: bodies, outs, h => by
    simp only [W2.armRefs] at h
    split at h
    · cases h
    · rename_i bs hbs
      split at h
      · cases h
      · rename_i ob hob
        have ib := guard_chk_mono p C body _ _ hob
        split at h
        · cases h
        · rename_i Γ' hΓ'
          split at h
          · cases h
          split at h
          · cases h
          · rename_i os hos
            cases h
            intro o ho
            rcases List.mem_cons.mp ho with rfl | ho'
            · have hib := ib.1
              rw [guard_pushRefs_eq] at hib
              refine ⟨(guard_popRefs_mono bs.reverse _ Γ ob.ctx Γ' (by simp) hΓ' hib).trans
                (GMono.prune Γ'), ?_⟩
              intro r hr
              simp only [List.mem_map] at hr
              obtain ⟨r', hr', rfl⟩ := hr
              have hr2 := ib.2 r' hr'
              rw [guard_pushRefs_eq] at hr2
              have hd := guard_drop_append _ Γ r'.ctx hr2
              simp only [List.length_map, List.length_reverse] at hd
              exact hd
            · exact guard_armRefs_mono p C Γ en mt sos pats bodies os hos o ho'
  | [], _ :: _, _, h => by simp [W2.armRefs] at h
  | _ :: _, [], _, h => by simp [W2.armRefs] at h

theorem guard_chkArgs_mono (p : Program) (C : W2.Cert) :
    ∀ (args : List Expr) (Γ : W2.Ctx)
    (done ts : List Ty) (res : W2.Ctx × List W2.Arr × Bool × List W2.Node),
    W2.chkArgs p C Γ done ts args = some res → GMono Γ res.1 ∧ ∀ r ∈ res.2.1, GMono Γ r.ctx := by
  intro args Γ done ts res h
  cases args with
  | nil =>
    cases ts with
    | nil => simp only [W2.chkArgs, Option.some.injEq] at h; subst h; exact ⟨GMono.refl Γ, by simp⟩
    | cons => simp [W2.chkArgs] at h
  | cons e es =>
    cases ts with
    | nil => simp [W2.chkArgs] at h
    | cons t ts =>
      simp only [W2.chkArgs] at h
      split at h
      · cases h
      · rename_i o ho
        have ie := guard_chk_mono p C e Γ o ho
        split at h
        · cases h
        split at h
        · cases h; exact ie
        split at h
        · cases h
        split at h
        · split at h
          · split at h
            · cases h
              have ir := guard_chkArgs_mono p C es _ _ _ _ ‹W2.chkArgs p C _ _ ts es = some _›
              have h2 : GMono o.ctx _ := ir.1.2.2
              refine ⟨ie.1.trans h2, ?_⟩
              simp only [List.mem_append, List.mem_map]
              rintro r (h1 | ⟨r', h1, rfl⟩)
              · exact ie.2 r h1
              · exact ie.1.trans (GMono.tail (ir.2 r' h1))
            · cases h
          · cases h
        · split at h
          · cases h
          · rename_i Γ' arr dead os hr
            cases h
            have ir := guard_chkArgs_mono p C es _ _ _ _ hr
            refine ⟨ie.1.trans ir.1, ?_⟩
            simp only [List.mem_append]
            rintro r (h1 | h1)
            · exact ie.2 r h1
            · exact ie.1.trans (ir.2 r h1)
end

end KW.Refine
