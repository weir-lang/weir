/-
An arm of `match &*o` in tail position (S3, decision 3521) checked by `check₂` with borrow binders
over the scrutinee's origins `sos` (the perform site's frame and its `.variantOut`) succeeds where
the same arm checked with binders of no origins does (`chk_armRel`): an arm (`armS`) reads a binder
only under `*`, at a payload type that borrows nothing, and hands no binder to `resume`, so the
binders' origins are read only by liveness checks, which a frame or `.variantOut` node passes. The
context the arm sees otherwise borrows only the frame or dead nodes (`ArmFr`), with no level node, so
`reach` and `prune` leave it as it is.
-/
module

public import KW.Refine.S1Code

@[expose] public section

namespace KW.Refine

/-- An entry borrowing at most the frame or dead nodes. -/
def ArmFr (e : W2.Entry) : Prop := ∀ r, e = .ref r → ∀ n ∈ r.os, n = .frame ∨ n = .stale

/-- Entries of the two contexts: equal and `ArmFr`, or a payload binder (named in `bs`) of a payload
type borrowing nothing, over `sos` and over no origins. -/
def ArmE (sos : List W2.Node) (bs : List String) (a b : String × W2.Entry) : Prop :=
  a.1 = b.1 ∧ ((a.2 = b.2 ∧ ArmFr a.2) ∨ (a.1 ∈ bs ∧ ∃ P, W2.isRefTy P = false ∧
    a.2 = .ref ⟨.ref P, sos, false, false⟩ ∧ b.2 = .ref ⟨.ref P, [], false, false⟩))

/-- The arm's context with binders over `sos` against the one with binders over no origins. -/
inductive ArmRel (sos : List W2.Node) (bs : List String) : W2.Ctx → W2.Ctx → Prop
  | nil : ArmRel sos bs [] []
  | cons {a b : String × W2.Entry} {Γ Γ' : W2.Ctx} : ArmE sos bs a b → ArmRel sos bs Γ Γ' →
      ArmRel sos bs (a :: Γ) (b :: Γ')

section
variable {p : Program} {C : W2.Cert} {sos : List W2.Node} {bs : List String}

theorem reachF_noLoc (Γ : W2.Ctx) {os : List W2.Node} (h : ∀ n ∈ os, ∀ m, n ≠ .loc m) :
    ∀ k, Γ.reachF k os = os
  | 0 => rfl
  | k + 1 => by
    simp only [W2.Ctx.reachF]
    conv => rhs; rw [← List.append_nil os]
    congr 1
    rw [List.flatMap_eq_nil_iff]
    intro o ho
    cases o with
    | loc m => exact absurd rfl (h _ ho m)
    | _ => rfl

theorem reach_noLoc (Γ : W2.Ctx) {os : List W2.Node} (h : ∀ n ∈ os, ∀ m, n ≠ .loc m) :
    Γ.reach os = os := reachF_noLoc Γ h _

/-- A node of the arm's origins. -/
def ArmNode (n : W2.Node) : Prop := n = .frame ∨ n = .stale ∨ n = .variantOut

theorem ArmNode.noLoc {n : W2.Node} (h : ArmNode n) : ∀ m, n ≠ .loc m := by
  rintro m rfl; rcases h with h | h | h <;> cases h

theorem all_congr' {α : Type} {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem alive_arm (Γ Γ' : W2.Ctx) {os : List W2.Node} (h : ∀ n ∈ os, ArmNode n) :
    Γ.alive p os = Γ'.alive p os := by
  unfold W2.Ctx.alive
  rw [reach_noLoc Γ fun n hn => (h n hn).noLoc, reach_noLoc Γ' fun n hn => (h n hn).noLoc]
  exact all_congr' fun n hn => by rcases h n hn with rfl | rfl | rfl <;> rfl

theorem alive_frame (Γ : W2.Ctx) {os : List W2.Node} (h : ∀ n ∈ os, ArmNode n)
    (ha : Γ.alive p os = true) : ∀ n ∈ os, n = .frame ∨ n = .variantOut := by
  intro n hn
  unfold W2.Ctx.alive at ha
  rw [reach_noLoc Γ fun n hn => (h n hn).noLoc] at ha
  have := List.all_eq_true.mp ha n hn
  rcases h n hn with rfl | rfl | rfl
  · exact .inl rfl
  · simp [W2.Ctx.nodeOk] at this
  · exact .inr rfl

theorem handed_arm (Γ Γ' : W2.Ctx) {os : List W2.Node} (h : ∀ n ∈ os, ArmNode n) :
    (Γ.reach os).all Γ.handedOk = (Γ'.reach os).all Γ'.handedOk := by
  rw [reach_noLoc Γ fun n hn => (h n hn).noLoc, reach_noLoc Γ' fun n hn => (h n hn).noLoc]
  exact all_congr' fun n hn => by rcases h n hn with rfl | rfl | rfl <;> rfl

theorem tyOs_sub' {t : Ty} {os : List W2.Node} {n : W2.Node} (h : n ∈ W2.tyOs t os) : n ∈ os := by
  unfold W2.tyOs at h; split at h
  · exact h
  · cases h

/-! ## The relation -/

theorem ArmRel.length {Γ Γ' : W2.Ctx} (h : ArmRel sos bs Γ Γ') : Γ.length = Γ'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem ArmRel.find {Γ Γ' : W2.Ctx} (h : ArmRel sos bs Γ Γ') {x : String} {e' : W2.Entry}
    (hf : Γ'.find x = some e') : ∃ e, Γ.find x = some e ∧ ((e = e' ∧ ArmFr e) ∨ (x ∈ bs ∧
      ∃ P, W2.isRefTy P = false ∧ e = .ref ⟨.ref P, sos, false, false⟩ ∧
        e' = .ref ⟨.ref P, [], false, false⟩)) := by
  induction h with
  | nil => cases hf
  | @cons a b Γ Γ' hab _ ih =>
    obtain ⟨y, e⟩ := a
    obtain ⟨y', e2⟩ := b
    obtain ⟨hy, hab⟩ := hab
    dsimp only at hy hab
    subst hy
    simp only [W2.Ctx.find] at hf ⊢
    split at hf
    · rename_i hyx
      cases hf
      have hyx' : y = x := by simpa using hyx
      subst hyx'
      exact ⟨e, by simp, hab⟩
    · rename_i hyx
      simp only [hyx, Bool.false_eq_true, ite_false]
      exact ih hf

theorem ArmFr.disown {e : W2.Entry} (h : ArmFr e) : ArmFr e.disown := by
  intro r hr n hn
  cases e with
  | ref r0 =>
    simp only [W2.Entry.disown] at hr
    split at hr
    · cases hr; exact h r rfl n hn
    · cases hr; simp [W2.RefE.kill] at hn; exact .inr hn
  | selfS hh o => cases o <;> simp [W2.Entry.disown] at hr
  | _ => simp [W2.Entry.disown] at hr

theorem ArmE.disown {a b : String × W2.Entry} (h : ArmE sos bs a b) :
    ArmE sos bs (a.1, a.2.disown) (b.1, b.2.disown) := by
  obtain ⟨h1, ⟨h2, h3⟩ | ⟨hb, P, hP, ha, hb'⟩⟩ := h
  · exact ⟨h1, .inl ⟨by rw [h2], h3.disown⟩⟩
  · refine ⟨h1, .inl ⟨?_, ?_⟩⟩
    · rw [ha, hb']; simp [W2.Entry.disown, W2.RefE.kill]
    · rw [ha]; intro r hr n hn
      simp only [W2.Entry.disown, Bool.false_eq_true, ite_false, W2.Entry.ref.injEq] at hr
      subst hr; simp [W2.RefE.kill] at hn; exact .inr hn

theorem ArmRel.disown {Γ Γ' : W2.Ctx} (h : ArmRel sos bs Γ Γ') (x : String) :
    ArmRel sos bs (Γ.disown x) (Γ'.disown x) := by
  induction h with
  | nil => exact .nil
  | @cons a b Γ Γ' hab _ ih =>
    obtain ⟨y, e⟩ := a
    obtain ⟨y', e2⟩ := b
    have hy : y = y' := hab.1
    subst hy
    simp only [W2.Ctx.disown]
    split
    · exact .cons hab.disown ‹_›
    · exact .cons hab ih

theorem ArmE.free {a b : String × W2.Entry} (h : ArmE sos bs a b) : a.2.free p = b.2.free p := by
  obtain ⟨-, ⟨h2, -⟩ | ⟨-, P, -, ha, hb⟩⟩ := h
  · rw [h2]
  · rw [ha, hb]; rfl

theorem ArmRel.mdFree {Γ Γ' : W2.Ctx} (h : ArmRel sos bs Γ Γ') : Γ.mdFree p = Γ'.mdFree p := by
  induction h with
  | nil => rfl
  | @cons a b Γ Γ' hab _ ih =>
    simp only [W2.Ctx.mdFree, List.all_cons] at ih ⊢
    rw [hab.free, ih]

theorem ArmE.letEnds {a b : String × W2.Entry} (h : ArmE sos bs a b) (u t : Ty) :
    W2.letEnds p u t a.2 = W2.letEnds p u t b.2 := by
  obtain ⟨-, ⟨h2, -⟩ | ⟨-, P, -, ha, hb⟩⟩ := h
  · rw [h2]
  · rw [ha, hb]; rfl

/-- A context whose borrows hold no level node is its own `prune`. -/
theorem prune_id {Γ : W2.Ctx}
    (h : ∀ e ∈ Γ, ∀ r, e.2 = .ref r → ∀ n ∈ r.os, ArmNode n) : Γ.prune = Γ := by
  unfold W2.Ctx.prune
  refine (List.map_congr_left fun e he => ?_).trans (List.map_id Γ)
  obtain ⟨y, e⟩ := e
  cases e with
  | ref r =>
    have hr := h _ he r rfl
    have : Γ.reachesFrom Γ.length r.os = false := by
      unfold W2.Ctx.reachesFrom
      rw [reach_noLoc Γ fun n hn => (hr n hn).noLoc, List.any_eq_false]
      intro n hn
      rcases hr n hn with rfl | rfl | rfl <;> simp [W2.Node.lvl]
    simp [this]
  | _ => rfl

theorem ArmRel.arm₁ {Γ Γ' : W2.Ctx} (hs : ∀ n ∈ sos, n = .frame ∨ n = .variantOut)
    (h : ArmRel sos bs Γ Γ') :
    (∀ e ∈ Γ, ∀ r, e.2 = .ref r → ∀ n ∈ r.os, ArmNode n) ∧
      (∀ e ∈ Γ', ∀ r, e.2 = .ref r → ∀ n ∈ r.os, ArmNode n) := by
  induction h with
  | nil => exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | @cons a b Γ Γ' hab _ ih =>
    obtain ⟨-, ⟨h2, h3⟩ | ⟨-, P, -, ha, hb⟩⟩ := hab
    · refine ⟨fun e he => ?_, fun e he => ?_⟩
      · rcases List.mem_cons.mp he with rfl | he
        · intro r hr n hn
          rcases h3 r hr n hn with h | h
          · exact .inl h
          · exact .inr (.inl h)
        · exact ih.1 e he
      · rcases List.mem_cons.mp he with rfl | he
        · intro r hr n hn
          rw [← h2] at hr
          rcases h3 r hr n hn with h | h
          · exact .inl h
          · exact .inr (.inl h)
        · exact ih.2 e he
    · refine ⟨fun e he => ?_, fun e he => ?_⟩
      · rcases List.mem_cons.mp he with rfl | he
        · intro r hr n hn
          rw [ha] at hr; cases hr
          rcases hs n hn with h | h
          · exact .inl h
          · exact .inr (.inr h)
        · exact ih.1 e he
      · rcases List.mem_cons.mp he with rfl | he
        · intro r hr n hn
          rw [hb] at hr; cases hr; cases hn
        · exact ih.2 e he

theorem ArmRel.prune {Γ Γ' : W2.Ctx} (hs : ∀ n ∈ sos, n = .frame ∨ n = .variantOut)
    (h : ArmRel sos bs Γ Γ') : ArmRel sos bs Γ.prune Γ'.prune := by
  have ⟨h1, h2⟩ := h.arm₁ hs
  rw [prune_id h1, prune_id h2]; exact h

/-! ## Reads -/

/-- `derefPlace` in the two contexts: the same, borrowing the frame; or through a binder, at a
type whose referent borrows nothing. -/
theorem ArmRel.derefPlace {Γ Γ' : W2.Ctx} (hs : ∀ n ∈ sos, n = .frame ∨ n = .variantOut)
    (h : ArmRel sos bs Γ Γ') :
    ∀ (q : Place) (t : Ty) (os' : List W2.Node), W2.derefPlace p Γ' q = some (t, os') →
    ∃ os, W2.derefPlace p Γ q = some (t, os) ∧ ((os = os' ∧ ∀ n ∈ os, n = .frame) ∨
      ((∀ u, t = .ref u → W2.isRefTy u = false) ∧ os' = [] ∧ ∀ n ∈ os, n = .frame ∨ n = .variantOut))
  | .var x, t, os', hd => by
    simp only [W2.derefPlace] at hd ⊢
    cases hf : Γ'.find x with
    | none => rw [hf] at hd; cases hd
    | some e' =>
      rw [hf] at hd
      obtain ⟨e, he, ⟨rfl, hfr⟩ | ⟨-, P, hP, rfl, rfl⟩⟩ := h.find hf
      · rw [he]
        cases e with
        | ref r =>
          simp only at hd ⊢
          split at hd
          · rename_i ha
            cases hd
            have hn : ∀ n ∈ r.os, ArmNode n := fun n hn => by
              rcases hfr r rfl n hn with h | h
              · exact .inl h
              · exact .inr (.inl h)
            rw [alive_arm Γ Γ' hn, ite_eq_left ha]
            refine ⟨_, rfl, .inl ⟨rfl, fun n hn' => ?_⟩⟩
            rcases alive_frame Γ' hn ha n hn' with h | h
            · exact h
            · rcases hfr r rfl n hn' with h' | h' <;> (rw [h'] at h; cases h)
          · cases hd
        | _ => cases hd
      · rw [he]
        simp only at hd ⊢
        have hn : ∀ n ∈ sos, ArmNode n := fun n hn => by
          rcases hs n hn with h | h
          · exact .inl h
          · exact .inr (.inr h)
        have ha : Γ.alive p sos = true := by
          rw [alive_arm Γ [] hn]
          unfold W2.Ctx.alive
          rw [reach_noLoc [] fun n hn' => (hn n hn').noLoc]
          exact List.all_eq_true.mpr fun n hn' => by rcases hs n hn' with rfl | rfl <;> rfl
        have ha' : W2.Ctx.alive p Γ' [] = true := by
          unfold W2.Ctx.alive; rw [reach_noLoc Γ' (fun _ hn => absurd hn List.not_mem_nil)]; rfl
        simp only [ha', ite_true] at hd
        cases hd
        rw [ite_eq_left ha]
        exact ⟨_, rfl, .inr ⟨fun u hu => by cases hu; exact hP, rfl, hs⟩⟩
  | .deref q, t, os', hd => by
    simp only [W2.derefPlace] at hd ⊢
    cases hq : W2.derefPlace p Γ' q with
    | none => rw [hq] at hd; cases hd
    | some r =>
      obtain ⟨t1, os1⟩ := r
      rw [hq] at hd
      cases t1 with
      | ref u =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        obtain ⟨os, hq', hc⟩ := h.derefPlace hs q _ _ hq
        rw [hq']
        simp only
        rcases hc with ⟨rfl, hfr⟩ | ⟨hu, rfl, hos⟩
        · have hn : ∀ n ∈ os, ArmNode n := fun n hn => .inl (hfr n hn)
          refine ⟨_, rfl, .inl ⟨?_, ?_⟩⟩
          · rw [reach_noLoc Γ fun n h => (hn n h).noLoc, reach_noLoc Γ' fun n h => (hn n h).noLoc]
          · rw [reach_noLoc Γ fun n h => (hn n h).noLoc]; exact hfr
        · have hn : ∀ n ∈ os, ArmNode n := fun n hn => by
            rcases hos n hn with h | h
            · exact .inl h
            · exact .inr (.inr h)
          have hur := hu u rfl
          refine ⟨_, rfl, .inr ⟨fun u' hu' => (by subst hu'; cases hur),
            reach_noLoc Γ' (fun _ hn => absurd hn List.not_mem_nil), ?_⟩⟩
          rw [reach_noLoc Γ fun n h => (hn n h).noLoc]; exact hos
      | _ => cases hd
  | .selfField _, _, _, hd => by simp [W2.derefPlace] at hd
  | .field .., _, _, hd => by simp [W2.derefPlace] at hd

/-- A deref read in the two contexts. -/
theorem ArmRel.chk_deref {Γ Γ' : W2.Ctx} (hs : ∀ n ∈ sos, n = .frame ∨ n = .variantOut)
    (h : ArmRel sos bs Γ Γ') {l : Nat} {q : Place} {o' : W2.Out}
    (hc : W2.chk p C Γ' (.read l (.deref q)) = some o') :
    W2.chk p C Γ (.read l (.deref q)) = some ⟨o'.ty, Γ, [], o'.os⟩ ∧ o'.ctx = Γ' ∧ o'.arr = [] ∧
      ∀ n ∈ o'.os, n = .frame := by
  simp only [W2.chk] at hc ⊢
  cases hq : W2.derefPlace p Γ' q with
  | none => rw [hq] at hc; cases hc
  | some r =>
    obtain ⟨t1, os1⟩ := r
    rw [hq] at hc
    cases t1 with
    | ref u =>
      simp only at hc
      split at hc
      · rename_i hcp
        cases hc
        obtain ⟨os, hq', hcase⟩ := h.derefPlace hs q _ _ hq
        rw [hq']
        simp only [hcp, ite_true, Option.some.injEq]
        rcases hcase with ⟨rfl, hfr⟩ | ⟨hu, rfl, hos⟩
        · have hn : ∀ n ∈ os, ArmNode n := fun n hn => .inl (hfr n hn)
          rw [reach_noLoc Γ fun n h => (hn n h).noLoc, reach_noLoc Γ' fun n h => (hn n h).noLoc]
          exact ⟨by trivial, by trivial, by trivial, fun n hn' => hfr n (tyOs_sub' hn')⟩
        · have hur := hu u rfl
          simp only [W2.tyOs, hur, Bool.false_eq_true, ite_false]
          exact ⟨by trivial, by trivial, by trivial, fun n hn => (nomatch hn)⟩
      · cases hc
    | _ => cases hc

/-- A `resume` value of an arm (`valS`: a literal, or a read of a name no binder has) in the two
contexts. -/
theorem ArmRel.chk_val {Γ Γ' : W2.Ctx} (h : ArmRel sos bs Γ Γ') {v : Expr} (hv : valS bs v = true)
    {o' : W2.Out} (hc : W2.chk p C Γ' v = some o') :
    ∃ o, W2.chk p C Γ v = some o ∧ o.ty = o'.ty ∧ o.os = o'.os ∧ o.arr = [] ∧ o'.arr = [] ∧
      (∀ n ∈ o.os, n = .frame ∨ n = .stale) ∧ ArmRel sos bs o.ctx o'.ctx := by
  cases v with
  | unit => simp only [W2.chk, Option.some.injEq] at hc ⊢; subst hc; exact ⟨_, rfl, rfl, rfl, rfl, rfl, fun _ h => (nomatch h), h⟩
  | int => simp only [W2.chk, Option.some.injEq] at hc ⊢; subst hc; exact ⟨_, rfl, rfl, rfl, rfl, rfl, fun _ h => (nomatch h), h⟩
  | bool => simp only [W2.chk, Option.some.injEq] at hc ⊢; subst hc; exact ⟨_, rfl, rfl, rfl, rfl, rfl, fun _ h => (nomatch h), h⟩
  | read l q =>
    cases q with
    | var y =>
      have hy : y ∉ bs := by simpa [valS] using hv
      simp only [W2.chk] at hc ⊢
      cases hf : Γ'.find y with
      | none => rw [hf] at hc; cases hc
      | some e' =>
        rw [hf] at hc
        obtain ⟨e, he, ⟨rfl, hfr⟩ | ⟨hyb, -⟩⟩ := h.find hf
        rotate_left
        · exact absurd hyb hy
        rw [he]
        cases e with
        | loc t o =>
          cases o with
          | false => cases hc
          | true =>
            simp only at hc ⊢
            split at hc
            · cases hc
            · rename_i hnc
              cases hc
              refine ⟨⟨t, if W2.copyTy p t then Γ else Γ.disown y, [], []⟩, by simp [hnc], rfl, rfl, rfl,
                rfl, fun _ h => (nomatch h), ?_⟩
              dsimp only
              split
              · exact h
              · exact h.disown y
        | held t =>
          simp only at hc ⊢
          split at hc
          · rename_i hcp
            cases hc
            exact ⟨⟨t, Γ, [], []⟩, by simp [hcp], rfl, rfl, rfl, rfl, fun _ h => (nomatch h), h⟩
          · cases hc
        | ref r =>
          simp only at hc ⊢
          split at hc
          · rename_i ha
            cases hc
            have hn : ∀ n ∈ r.os, ArmNode n := fun n hn => by
              rcases hfr r rfl n hn with h | h
              · exact .inl h
              · exact .inr (.inl h)
            rw [show (!r.mu && Γ.alive p r.os) = (!r.mu && Γ'.alive p r.os) by
              rw [alive_arm Γ Γ' hn], ite_eq_left ha]
            exact ⟨_, rfl, rfl, rfl, rfl, rfl, hfr r rfl, h⟩
          · cases hc
        | _ => cases hc
    | _ => simp [valS] at hv
  | _ => simp [valS] at hv

/-! ## An arm -/

theorem ArmFr.bindE {t : Ty} {os : List W2.Node} (h : ∀ n ∈ os, n = .frame) : ArmFr (W2.bindE t os) := by
  intro r hr n hn
  unfold W2.bindE at hr
  split at hr
  · cases hr; exact .inl (h n hn)
  · cases hr

/-- `armS` arms in the two contexts: where the one with binders over no origins succeeds, so does
the one over `sos`, at the same type and origins, with no abort point. -/
theorem chk_armRel (hs : ∀ n ∈ sos, n = .frame ∨ n = .variantOut) (k : String) :
    ∀ (e : Expr), armS k bs e = true → ∀ (Γ Γ' : W2.Ctx), ArmRel sos bs Γ Γ' →
    ∀ o', W2.chk p C Γ' e = some o' → ∃ o, W2.chk p C Γ e = some o ∧ o.ty = o'.ty ∧
      o.os = o'.os ∧ o.arr = [] ∧ ArmRel sos bs o.ctx o'.ctx
  | .resume l k' v, ha, Γ, Γ', h, o', hc => by
    simp only [armS, Bool.and_eq_true] at ha
    obtain ⟨-, hv⟩ := ha
    simp only [W2.chk] at hc ⊢
    cases hf : Γ'.find k' with
    | none => rw [hf] at hc; cases hc
    | some e' =>
      rw [hf] at hc
      obtain ⟨e, he, ⟨rfl, -⟩ | ⟨-, P, -, -, rfl⟩⟩ := h.find hf
      rotate_left
      · cases hc
      rw [he]
      split at hc
      · rename_i T kd
        cases hv' : W2.chk p C Γ' v with
        | none => rw [hv'] at hc; cases hc
        | some ov' =>
          rw [hv'] at hc
          obtain ⟨ov, hov, hty, hos, harr, harr', hfr, hR⟩ := h.chk_val hv hv'
          simp only [hov, hty, hos]
          have hn : ∀ n ∈ W2.tyOs ov'.ty ov'.os, ArmNode n := fun n hn => by
            rcases hfr n (hos ▸ tyOs_sub' hn) with h | h
            · exact .inl h
            · exact .inr (.inl h)
          rw [handed_arm ov.ctx ov'.ctx hn, hR.disown k' |>.mdFree (p := p)]
          simp only at hc ⊢
          split at hc
          · cases hc
            exact ⟨_, ite_eq_left ‹_›, rfl, rfl, harr, hR⟩
          · rename_i hn1
            rw [ite_eq_right hn1]
            split at hc
            · cases hc
            · rename_i hn2
              rw [ite_eq_right hn2]
              split at hc
              · cases hc
              · rename_i hn3
                rw [ite_eq_right hn3]
                split at hc
                · cases hc
                  exact ⟨_, ite_eq_left ‹_›, rfl, rfl, harr, hR.disown k'⟩
                · cases hc
      · cases hc
  | .cancel l k', _, Γ, Γ', h, o', hc => by
    simp only [W2.chk] at hc ⊢
    cases hf : Γ'.find k' with
    | none => rw [hf] at hc; cases hc
    | some e' =>
      rw [hf] at hc
      obtain ⟨e, he, ⟨rfl, -⟩ | ⟨-, P, -, -, rfl⟩⟩ := h.find hf
      rotate_left
      · cases hc
      rw [he]
      split at hc
      · rw [(h.disown k').mdFree (p := p)]
        try simp only at hc ⊢
        split at hc
        · cases hc
          exact ⟨_, ite_eq_left ‹_›, rfl, rfl, rfl, h.disown k'⟩
        · cases hc
      · cases hc
  | .let_ l x ann a b, ha, Γ, Γ', h, o', hc => by
    simp only [armS, Bool.and_eq_true] at ha
    obtain ⟨⟨⟨-, -⟩, hda⟩, hb⟩ := ha
    obtain ⟨la, q, hae, -⟩ := derefRead_inv hda
    simp only [W2.chk] at hc ⊢
    cases hca : W2.chk p C Γ' a with
    | none => rw [hca] at hc; cases hc
    | some oa' =>
      rw [hca] at hc
      obtain ⟨hoa, hctx, harr, hfr⟩ := h.chk_deref hs (hae ▸ hca)
      rw [hae, hoa]
      simp only at hc ⊢
      split at hc
      · cases hc
        refine ⟨_, ite_eq_left ‹_›, rfl, rfl, rfl, ?_⟩
        rw [hctx]; exact h
      · rename_i hn1
        rw [ite_eq_right hn1]
        split at hc
        · cases hc
        · rename_i hn2
          rw [ite_eq_right hn2]
          have hR : ArmRel sos bs ((x, W2.bindE oa'.ty oa'.os) :: Γ)
              ((x, W2.bindE oa'.ty oa'.os) :: oa'.ctx) := by
            rw [hctx]; exact .cons ⟨rfl, .inl ⟨rfl, ArmFr.bindE hfr⟩⟩ h
          cases hcb : W2.chk p C ((x, W2.bindE oa'.ty oa'.os) :: oa'.ctx) b with
          | none => rw [hcb] at hc; cases hc
          | some ob' =>
            rw [hcb] at hc
            obtain ⟨ob, hob, hty, hos, harrb, hRb⟩ := chk_armRel hs k b hb _ _ hR ob' hcb
            rw [hob]
            obtain ⟨t', ctx', arr', bos'⟩ := ob'
            obtain ⟨t, ctx, arr, bos⟩ := ob
            dsimp only at hty hos harrb hRb
            subst hty hos harrb
            cases hRb with
            | nil => cases hc
            | @cons a b' rest rest' hab hrest =>
              obtain ⟨y, e⟩ := a
              obtain ⟨y', e'⟩ := b'
              have hy : y = y' := hab.1
              subst hy
              simp only at hc ⊢
              rw [hab.letEnds (p := p) oa'.ty t, hrest.length]
              split at hc
              · cases hc
                rw [ite_eq_left ‹_›]
                exact ⟨_, rfl, rfl, rfl, by simp, hrest.prune hs⟩
              · cases hc
  | .seq l a b, ha, Γ, Γ', h, o', hc => by
    simp only [armS, Bool.and_eq_true] at ha
    obtain ⟨hna, hb⟩ := ha
    have key : ∀ oa', W2.chk p C Γ' a = some oa' →
        W2.chk p C Γ a = some ⟨oa'.ty, Γ, [], oa'.os⟩ ∧ oa'.ctx = Γ' ∧ oa'.arr = [] := by
      intro oa' hca
      by_cases hu : ∃ lu, a = .unit lu
      · obtain ⟨lu, rfl⟩ := hu
        simp only [W2.chk, Option.some.injEq] at hca ⊢; subst hca; exact ⟨rfl, rfl, rfl⟩
      · have hd : derefRead a = true := by cases a <;> simp_all [armNT]
        obtain ⟨la, q, rfl, -⟩ := derefRead_inv hd
        obtain ⟨h1, h2, h3, -⟩ := h.chk_deref hs hca
        exact ⟨h1, h2, h3⟩
    simp only [W2.chk] at hc ⊢
    cases hca : W2.chk p C Γ' a with
    | none => rw [hca] at hc; cases hc
    | some oa' =>
      rw [hca] at hc
      obtain ⟨hoa, hctx, harr⟩ := key oa' hca
      rw [hoa]
      simp only at hc ⊢
      split at hc
      · cases hc
        refine ⟨_, ite_eq_left ‹_›, rfl, rfl, rfl, ?_⟩
        rw [hctx]; exact h
      · rename_i hn1
        rw [ite_eq_right hn1]
        split at hc
        · cases hc
        · rename_i hn2
          rw [ite_eq_right hn2]
          cases hcb : W2.chk p C oa'.ctx b with
          | none => rw [hcb] at hc; cases hc
          | some ob' =>
            rw [hcb] at hc
            cases hc
            obtain ⟨ob, hob, hty, hos, harrb, hRb⟩ :=
              chk_armRel hs k b hb _ _ (by rw [hctx]; exact h) ob' hcb
            rw [hob]
            exact ⟨_, rfl, hty, hos, by simp [harrb], hRb⟩
  | .unit _, ht, _, _, _, _, _ | .int .., ht, _, _, _, _, _ | .bool .., ht, _, _, _, _, _
  | .str .., ht, _, _, _, _, _ | .read .., ht, _, _, _, _, _
  | .bin .., ht, _, _, _, _, _ | .structLit .., ht, _, _, _, _, _ | .destroy .., ht, _, _, _, _, _
  | .destroyCaps .., ht, _, _, _, _, _
  | .discard .., ht, _, _, _, _, _ | .forget .., ht, _, _, _, _, _ | .borrow .., ht, _, _, _, _, _
  | .borrowMut .., ht, _, _, _, _, _
  | .assign .., ht, _, _, _, _, _ | .call .., ht, _, _, _, _, _ | .perform .., ht, _, _, _, _, _
  | .with_ .., ht, _, _, _, _, _
  | .variant .., ht, _, _, _, _, _ | .onAbort .., ht, _, _, _, _, _ | .abort .., ht, _, _, _, _, _
  | .coin _, ht, _, _, _, _, _ | .event .., ht, _, _, _, _, _
  | .queue _, ht, _, _, _, _, _ | .push .., ht, _, _, _, _, _ | .pop .., ht, _, _, _, _, _
  | .dropEmpty .., ht, _, _, _, _, _ | .project .., ht, _, _, _, _, _
  | .fieldLit .., ht, _, _, _, _, _ | .new .., ht, _, _, _, _, _ | .if_ .., ht, _, _, _, _, _
  | .match_ .., ht, _, _, _, _, _ => by simp [armS] at ht

end

end KW.Refine
