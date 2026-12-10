/-
What a `with` body's check leaves of the outer part (part (c), the `with` join): code whose
assigned names it borrows nowhere (`codeS1`'s `with` arm, `disj (asgs body) (borrowsOf body)`)

* changes the origins of an outer borrow local only by killing or joining, except at the levels its
  assignments target (`chk_shrS`, `chk_shrinks` with the assigned levels exempt; `with_unasgShr`);
* leaves no borrow holding a level an assigned name resolves to (`chk_noBrO`; `with_asgNoLoc`).

So, in the join of the body's outcomes, a chain of outer borrow locals never passes through an
assigned outer local, and a holder pruned for reaching a level the body popped names one directly.
-/
module

public import KW.Refine.NoMv
public import KW.Refine.Shrinks

@[expose] public section

namespace KW.Refine
open KW.W2

/-- `Shrinks` level by level, the later context second, except at the levels `S`, whose entries
may change freely (what assignments target). -/
def CtxShrS (S : Nat → Prop) : Ctx → Ctx → Prop
  | [], [] => True
  | (x, a) :: Γ, (y, b) :: Δ => x = y ∧ (S Γ.length ∨ Shrinks a b) ∧ CtxShrS S Γ Δ
  | _, _ => False

theorem shr_reown (y : String) : ∀ Γ : Ctx, CtxShr Γ (Γ.reown y)
  | [] => trivial
  | (z, e) :: Γ => by
    simp only [Ctx.reown]
    split
    · refine ⟨rfl, ?_, CtxShr.refl Γ⟩
      cases e with
      | loc t o => exact Shrinks.of_noRef fun r h => by simp [Entry.reown] at h
      | _ => exact Shrinks.refl _
    · exact ⟨rfl, Shrinks.refl e, shr_reown y Γ⟩

theorem ctx_ent_some {Γ : Ctx} {k : Nat} (h : k < Γ.length) : ∃ a, Γ.ent k = some a := by
  cases hk : Γ.ent k with
  | some a => exact ⟨a, rfl⟩
  | none =>
    exfalso
    simp only [Ctx.ent, Option.map_eq_none_iff, List.getElem?_eq_none_iff, List.length_reverse]
      at hk
    omega

namespace CtxShrS
variable {S : Nat → Prop}

theorem length : ∀ {Γ Δ : Ctx}, CtxShrS S Γ Δ → Γ.length = Δ.length
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, ⟨_, _, h⟩ => by simp [length h]
  | [], _ :: _, h | _ :: _, [], h => absurd h id

theorem names : ∀ {Γ Δ : Ctx}, CtxShrS S Γ Δ → Δ.map Prod.fst = Γ.map Prod.fst
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, ⟨h1, _, h⟩ => by simp [h1, names h]
  | [], _ :: _, h | _ :: _, [], h => absurd h id

theorem of_shr : ∀ {Γ Δ : Ctx}, CtxShr Γ Δ → CtxShrS S Γ Δ
  | [], [], _ => trivial
  | (_, _) :: _, (_, _) :: _, ⟨h1, h2, h3⟩ => ⟨h1, .inr h2, of_shr h3⟩
  | [], _ :: _, h | _ :: _, [], h => absurd h id

theorem refl (Γ : Ctx) : CtxShrS S Γ Γ := of_shr (CtxShr.refl Γ)

theorem trans : ∀ {Γ Δ Θ : Ctx}, CtxShrS S Γ Δ → CtxShrS S Δ Θ → CtxShrS S Γ Θ
  | [], [], [], _, _ => trivial
  | (_, _) :: _, (_, _) :: _, (_, _) :: _, ⟨h1, h2, h3⟩, ⟨g1, g2, g3⟩ => by
    refine ⟨h1.trans g1, ?_, trans h3 g3⟩
    rcases h2 with h2 | h2
    · exact .inl h2
    rcases g2 with g2 | g2
    · exact .inl (by rw [length h3]; exact g2)
    · exact .inr (h2.trans g2)
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => absurd h id
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => absurd h id

theorem shr {Γ Δ Θ : Ctx} (h : CtxShrS S Γ Δ) (g : CtxShr Δ Θ) : CtxShrS S Γ Θ :=
  h.trans (of_shr g)

theorem tail {x : String} {a : Entry} {Γ : Ctx} : ∀ {L : Ctx}, CtxShrS S ((x, a) :: Γ) L →
    CtxShrS S Γ L.tail
  | [], h => absurd h id
  | (_, _) :: _, h => h.2.2

theorem drop : ∀ (k : Nat) {Γ L : Ctx}, CtxShrS S Γ L → CtxShrS S (Γ.drop k) (L.drop k)
  | 0, _, _, h => h
  | _ + 1, [], [], _ => trivial
  | k + 1, (_, _) :: _, (_, _) :: _, h => drop k h.2.2
  | _ + 1, [], _ :: _, h | _ + 1, _ :: _, [], h => absurd h id

theorem restore : ∀ {X A : Ctx}, CtxShrS S X A → ∀ Δ : Ctx, CtxShrS S X (Ctx.restore A Δ)
  | [], [], _, Δ => by cases Δ <;> trivial
  | _ :: _, (y, a) :: A, h, [] => by simp only [Ctx.restore]; exact h
  | (_, _) :: X, (y, a) :: A, ⟨h1, h2, h3⟩, (_, b) :: Δ =>
    ⟨h1, h2.imp_right (·.restore b), restore h3 Δ⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

theorem join {p : Program} : ∀ {X A B J : Ctx}, CtxShrS S X A → CtxShrS S X B →
    Ctx.join p A B = some J → CtxShrS S X J
  | [], [], [], J, _, _, h => by simp only [Ctx.join, Option.some.injEq] at h; subst h; trivial
  | (_, _) :: X, (y, a) :: A, (z, b) :: B, J, ⟨ha1, ha2, ha3⟩, ⟨_, hb2, hb3⟩, h => by
    simp only [Ctx.join] at h
    split at h
    · split at h
      · rename_i e r he hr
        cases h
        refine ⟨ha1, ?_, join ha3 hb3 hr⟩
        rcases ha2 with ha2 | ha2
        · exact .inl ha2
        rcases hb2 with hb2 | hb2
        · exact .inl hb2
        · exact .inr (ha2.join hb2 he)
      · cases h
    · cases h
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => absurd h id
  | [], [], _ :: _, _, _, h, _ | _ :: _, _ :: _, [], _, _, h, _ => absurd h id

theorem joinAll {p : Program} : ∀ {X Γ : Ctx} {Ls : List Ctx} {J : Ctx}, CtxShrS S X Γ →
    (∀ L ∈ Ls, CtxShrS S X L) → joinAll p Γ Ls = some J → CtxShrS S X J
  | X, Γ, [], J, hΓ, _, h => by simp only [W2.joinAll, Option.some.injEq] at h; subst h; exact hΓ
  | X, Γ, L :: Ls, J, hΓ, hL, h => by
    simp only [W2.joinAll] at h
    split at h
    · rename_i J' hJ'
      exact joinAll (hΓ.join (hL L List.mem_cons_self) hJ')
        (fun L' h' => hL L' (List.mem_cons_of_mem _ h')) h
    · cases h

theorem finArrs {p : Program} {hd : HandlerDecl} {caps : List String} {X : Ctx} :
    ∀ {rs rs' : List Arr}, W2.finArrs p hd caps rs = some rs' → (∀ r ∈ rs, CtxShrS S X r.ctx) →
      ∀ r ∈ rs', CtxShrS S X r.ctx
  | [], rs', hf, _ => by
    simp only [W2.finArrs, Option.some.injEq] at hf; subst hf; intro r hr; cases hr
  | r :: rs, rs', hf, ha => by
    simp only [W2.finArrs] at hf
    split at hf
    · rename_i L rs'' hL hr
      cases hf
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (ha r List.mem_cons_self).shr (CtxShr.finUse hL)
      · exact finArrs hr (fun x hx => ha x (List.mem_cons_of_mem _ hx)) x hx
    · cases hf

/-- An assignment's strong update changes only the level it targets. -/
theorem setOs (x : String) (os : List Node) : ∀ {Γ : Ctx}, (∀ k, Γ.lvl x = some k → S k) →
    CtxShrS S Γ (Γ.setOs x os)
  | [], _ => trivial
  | (y, e) :: Γ, hS => by
    simp only [Ctx.setOs]
    split
    · rename_i hyx
      refine ⟨rfl, .inl (hS _ ?_), refl Γ⟩
      rw [Soundness.Ctx.lvl_cons, ite_eq_left (beq_iff_eq.mp hyx)]
    · rename_i hyx
      refine ⟨rfl, .inr (Shrinks.refl e), setOs x os fun k hk => hS k ?_⟩
      rw [Soundness.Ctx.lvl_cons, ite_eq_right (fun h => hyx (beq_iff_eq.mpr h))]
      exact hk

/-- Outside `S`, the later entry shrinks from the earlier one. -/
theorem ent : ∀ {Γ Δ : Ctx}, CtxShrS S Γ Δ → ∀ {k : Nat} {a b : Entry}, ¬ S k →
    Γ.ent k = some a → Δ.ent k = some b → Shrinks a b
  | [], [], _, k, a, b, _, h, _ => by simp [Ctx.ent] at h
  | (_, _) :: Γ, (_, _) :: Δ, ⟨_, h2, h3⟩, k, a, b, hk, ha, hb => by
    rw [Soundness.Ctx.ent_cons] at ha hb
    rw [← length h3] at hb
    by_cases hlt : k < Γ.length
    · rw [ite_eq_left hlt] at ha hb
      exact ent h3 hk ha hb
    · rw [ite_eq_right hlt] at ha hb
      by_cases he : k = Γ.length
      · subst he
        rw [ite_eq_left rfl] at ha hb
        cases ha; cases hb
        exact h2.resolve_left hk
      · rw [ite_eq_right he] at ha; cases ha
  | [], _ :: _, h, _, _, _, _, _, _ | _ :: _, [], h, _, _, _, _, _, _ => absurd h id

end CtxShrS

/-- The names `A` resolve to levels in `S`, and so does every level from the context's length on
(where binders are pushed). -/
def AsgIn (S : Nat → Prop) (A : List String) (Γ : Ctx) : Prop :=
  (∀ y ∈ A, ∀ k, Γ.lvl y = some k → S k) ∧ ∀ k, Γ.length ≤ k → S k

namespace AsgIn
variable {S : Nat → Prop} {A : List String}

theorem sub {A' : List String} {Γ : Ctx} (h : AsgIn S A Γ) (hs : ∀ y ∈ A', y ∈ A) :
    AsgIn S A' Γ :=
  ⟨fun y hy => h.1 y (hs y hy), h.2⟩

theorem names {Γ Γ' : Ctx} (hn : Γ'.map Prod.fst = Γ.map Prod.fst) (h : AsgIn S A Γ) :
    AsgIn S A Γ' := by
  have hl : Γ'.length = Γ.length := by simpa using congrArg List.length hn
  refine ⟨fun y hy k hk => h.1 y hy k ?_, fun k hk => h.2 k (by omega)⟩
  rwa [Soundness.Ctx.lvl_of_names hn] at hk

theorem cons {Γ : Ctx} (x : String) (e : Entry) (h : AsgIn S A Γ) : AsgIn S A ((x, e) :: Γ) := by
  refine ⟨fun y hy k hk => ?_, fun k hk => h.2 k (by simp only [List.length_cons] at hk; omega)⟩
  rw [Soundness.Ctx.lvl_cons] at hk
  split at hk
  · cases hk; exact h.2 _ (Nat.le_refl _)
  · exact h.1 y hy k hk

theorem pushBinds : ∀ (bs : List (String × Ty)) {Γ : Ctx}, AsgIn S A Γ →
    AsgIn S A (W2.pushBinds bs Γ)
  | [], _, h => h
  | b :: bs, Γ, h => by
    rw [show W2.pushBinds (b :: bs) Γ = W2.pushBinds bs ((b.1, Entry.loc b.2 true) :: Γ) from rfl]
    exact pushBinds bs (h.cons _ _)

theorem pushRefs (mt : Bool) (os : List Node) : ∀ (bs : List (String × Ty)) {Γ : Ctx},
    AsgIn S A Γ → AsgIn S A (W2.pushRefs mt os bs Γ)
  | [], _, h => h
  | b :: bs, Γ, h => by
    rw [show W2.pushRefs mt os (b :: bs) Γ =
        W2.pushRefs mt os bs ((b.1, Entry.ref ⟨.ref b.2, os, mt, false⟩) :: Γ) from rfl]
    exact pushRefs mt os bs (h.cons _ _)

end AsgIn

section chk
variable {p : Program} {C : Cert} {S : Nat → Prop}

/-- What an outcome keeps of `X` outside `S`. -/
def ShrSOut (S : Nat → Prop) (X : Ctx) (o : Out) : Prop :=
  CtxShrS S X o.ctx ∧ ∀ r ∈ o.arr, CtxShrS S X r.ctx

theorem shrS_arrs_app {X : Ctx} {A B : List Arr} (ha : ∀ r ∈ A, CtxShrS S X r.ctx)
    (hb : ∀ r ∈ B, CtxShrS S X r.ctx) : ∀ r ∈ A ++ B, CtxShrS S X r.ctx :=
  fun r hr => (List.mem_append.mp hr).elim (ha r) (hb r)

theorem joinOut_shrS {X : Ctx} {a b j : Out} (ha : ShrSOut S X a) (hb : ShrSOut S X b)
    (h : W2.joinOut p a b = some j) : ShrSOut S X j := by
  unfold W2.joinOut at h
  have harr := shrS_arrs_app ha.2 hb.2
  split at h
  · cases h; exact ⟨hb.1, harr⟩
  split at h
  · cases h; exact ⟨ha.1, harr⟩
  split at h
  · cases h
  obtain ⟨J, hJ, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨ha.1.join hb.1 hJ, harr⟩

theorem joinArms_shrS {X : Ctx} : ∀ {o : Out} {os : List Out} {j : Out},
    W2.joinArms p o os = some j → (∀ x ∈ o :: os, ShrSOut S X x) → ShrSOut S X j
  | o, [], j, h, ho => by
    simp only [W2.joinArms, Option.some.injEq] at h; subst h; exact ho _ List.mem_cons_self
  | o, o' :: os, j, h, ho => by
    simp only [W2.joinArms] at h
    obtain ⟨j', hj', h⟩ := Option.bind_eq_some_iff.mp h
    refine joinArms_shrS h fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact joinOut_shrS (ho _ List.mem_cons_self)
        (ho _ (List.mem_cons_of_mem _ List.mem_cons_self)) hj'
    · exact ho x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

set_option maxHeartbeats 400000 in
mutual
/-- `chk_shrinks` of code that may assign: outside the levels its assigned names resolve to (and
those above the context, `AsgIn`), its context after and every abort point's shrink from the one
it started in. -/
theorem chk_shrS : ∀ (e : Expr) {Γ : Ctx} {o : Out}, codeS1 e = true → AsgIn S (asgs e) Γ →
    chk p C Γ e = some o → ShrSOut S Γ o
  | .unit _, Γ, _, _, _, h | .int .., Γ, _, _, _, h | .bool .., Γ, _, _, _, h
  | .str .., Γ, _, _, _, h | .coin _, Γ, _, _, _, h => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨CtxShrS.refl Γ, by simp⟩
  | .read _ (.var x), Γ, _, _, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      cases h
      refine ⟨?_, by simp⟩
      split
      · exact CtxShrS.refl Γ
      · exact CtxShrS.of_shr (CtxShr.disown x Γ)
    · split at h
      · cases h; exact ⟨CtxShrS.refl Γ, by simp⟩
      · contradiction
    · split at h
      · cases h; exact ⟨CtxShrS.refl Γ, by simp⟩
      · contradiction
    · contradiction
  | .let_ _ x ann init body, Γ, _, hw, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oi hi
    obtain ⟨i1, i3⟩ := chk_shrS init hw.1.1.2 (hI.sub fun _ hy => by simp [asgs, hy]) hi
    split at h
    · cases h; exact ⟨i1, i3⟩
    split at h
    · contradiction
    split at h
    · rename_i t y e rest arr bos hb
      split at h
      · cases h
        obtain ⟨b1, b3⟩ := chk_shrS body hw.1.2
          (((hI.sub fun _ hy => by simp [asgs, hy]).names i1.names).cons _ _) hb
        refine ⟨(i1.trans b1.tail).shr (CtxShr.prune _), shrS_arrs_app i3 fun r hr => ?_⟩
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact i1.trans (b3 r' hr').tail
      · contradiction
    · contradiction
  | .seq _ a b, Γ, _, hw, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha'
    obtain ⟨a1, a3⟩ := chk_shrS a hw.1.1 (hI.sub fun _ hy => by simp [asgs, hy]) ha'
    split at h
    · cases h; exact ⟨a1, a3⟩
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i ob hb
      obtain ⟨b1, b3⟩ := chk_shrS b hw.1.2
        ((hI.sub fun _ hy => by simp [asgs, hy]).names a1.names) hb
      cases h
      exact ⟨a1.trans b1, shrS_arrs_app a3 fun r hr => a1.trans (b3 r hr)⟩
  | .if_ _ c t e, Γ, _, hw, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oc hc
    obtain ⟨c1, c3⟩ := chk_shrS c hw.1.1.1 (hI.sub fun _ hy => by simp [asgs, hy]) hc
    split at h
    · cases h; exact ⟨c1, c3⟩
    split at h
    · contradiction
    split at h
    · rename_i ot oe hot hoe
      obtain ⟨t1, t3⟩ := chk_shrS t hw.1.1.2
        ((hI.sub fun _ hy => by simp [asgs, hy]).names c1.names) hot
      obtain ⟨e1, e3⟩ := chk_shrS e hw.1.2
        ((hI.sub fun _ hy => by simp [asgs, hy]).names c1.names) hoe
      have ha := shrS_arrs_app (shrS_arrs_app c3 fun r hr => c1.trans (t3 r hr))
        fun r hr => c1.trans (e3 r hr)
      split at h
      · cases h; exact ⟨c1.trans e1, ha⟩
      split at h
      · cases h; exact ⟨c1.trans t1, ha⟩
      split at h
      · contradiction
      split at h
      · rename_i j hj
        cases h
        exact ⟨(c1.trans t1).join (c1.trans e1) hj, ha⟩
      · contradiction
    · contradiction
  | .bin _ op a b, Γ, _, hw, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha'
    obtain ⟨a1, a3⟩ := chk_shrS a hw.1.1 (hI.sub fun _ hy => by simp [asgs, hy]) ha'
    split at h
    · cases h; exact ⟨a1, a3⟩
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i ob hb
    obtain ⟨b1, b3⟩ := chk_shrS b hw.1.2
      ((hI.sub fun _ hy => by simp [asgs, hy]).names a1.names) hb
    have hA := shrS_arrs_app a3 fun r hr => a1.trans (b3 r hr)
    split at h
    · cases h; exact ⟨a1.trans b1, hA⟩
    split at h
    · contradiction
    · cases h; exact ⟨a1.trans b1, hA⟩
  | .structLit .., Γ, _, _, _, h => by
    simp only [chk] at h
    split at h
    · cases h; exact ⟨CtxShrS.refl Γ, by simp⟩
    · contradiction
  | .destroy _ x, Γ, _, _, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      · split at h <;> try contradiction
        cases h
        refine ⟨?_, by simp⟩
        split
        · exact CtxShrS.refl Γ
        · exact CtxShrS.of_shr (CtxShr.disown x Γ)
    · cases h; exact ⟨CtxShrS.refl Γ, by simp⟩
    · contradiction
  | .discard _ x, Γ, _, _, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h; exact ⟨CtxShrS.of_shr (CtxShr.disown x Γ), by simp⟩
      · contradiction
    · contradiction
  | .forget _ x, Γ, _, _, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h
        refine ⟨?_, by simp⟩
        split
        · exact CtxShrS.refl Γ
        · exact CtxShrS.of_shr (CtxShr.disown x Γ)
      · contradiction
    · cases h; exact ⟨CtxShrS.refl Γ, by simp⟩
    · cases h; exact ⟨CtxShrS.refl Γ, by simp⟩
    · cases h; exact ⟨CtxShrS.refl Γ, by simp⟩
    · contradiction
  | .event _ a, Γ, _, hw, hI, h => by
    simp only [codeS1] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha'
    obtain ⟨a1, a3⟩ := chk_shrS a hw (hI.sub fun _ hy => by simp [asgs, hy]) ha'
    split at h
    · cases h; exact ⟨a1, a3⟩
    split at h
    · contradiction
    · cases h; exact ⟨a1, a3⟩
  | .assign _ (.var y) a, Γ, _, hw, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha'
    obtain ⟨a1, a3⟩ := chk_shrS a hw.1.1.2 (hI.sub fun _ hy => by simp [asgs, hy]) ha'
    have hy : ∀ k, oa.ctx.lvl y = some k → S k := fun k hk =>
      hI.1 y (by simp [asgs]) k (by rwa [Soundness.Ctx.lvl_of_names a1.names] at hk)
    split at h
    · cases h; exact ⟨a1, a3⟩
    split at h
    · split at h
      · contradiction
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        have hsk := CtxShr.killIn _ _ hk
        exact ⟨(a1.shr hsk).trans (CtxShrS.setOs y _ fun k h' => hy k (by
          rwa [Soundness.Ctx.lvl_of_names (CtxShrS.of_shr (S := S) hsk).names] at h')), a3⟩
    · split at h
      · contradiction
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨a1.shr (CtxShr.killIn _ _ hk), a3⟩
    · split at h
      · contradiction
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨Γ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hk
        exact ⟨(a1.shr (CtxShr.killIn _ _ h1)).shr (shr_reown y _), a3⟩
    · contradiction
  | .assign _ (.deref q) a, Γ, _, hw, hI, h => by
    -- `*b = e` (S2b): the value's context, unchanged
    obtain ⟨b, rfl, -, ha⟩ := codeS1_asgDeref hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha'
    obtain ⟨a1, a3⟩ := chk_shrS a ha (hI.sub fun _ hy => by simpa [asgs] using hy) ha'
    split at h
    · cases h; exact ⟨a1, a3⟩
    repeat' split at h
    all_goals first | contradiction | (cases h; exact ⟨a1, a3⟩) | (
      obtain ⟨_, hk, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨a1.shr (CtxShr.killSharedIn _ _ hk), a3⟩)
  | .call _ f _ caps args, Γ, _, hw, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw; replace hw := hw.1.2
    simp only [chk] at h
    generalize hF : findFn p f = F at h
    cases F with
    | none => split at h <;> contradiction
    | some fd =>
      split at h <;> try contradiction
      split at h
      · split at h
        · contradiction
        rename_i Γ' arr dead aos hargs
        obtain ⟨h1, h3⟩ := chkArgs_shrS args hw (hI.sub fun _ hy => by simpa [asgs] using hy) hargs
        split at h
        · cases h; exact ⟨h1, h3⟩
        split at h
        · contradiction
        rename_i Γk hk
        have hk1 := h1.shr (CtxShr.callUse hk)
        split at h
        · cases h
          exact ⟨hk1, shrS_arrs_app h3 fun r hr => by rw [W2.callArrs_ctx hr]; exact hk1⟩
        · contradiction
      · contradiction
  | .perform _ c op args, Γ, _, hw, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw; replace hw := hw.1
    have hI' : AsgIn S (asgsL args) Γ := hI.sub fun _ hy => by simpa [asgs] using hy
    simp only [chk] at h
    split at h
    · split at h
      · split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          obtain ⟨h1, h3⟩ := chkArgs_shrS args hw hI' hargs
          split at h
          · cases h; exact ⟨h1, h3⟩
          split at h
          · split at h
            · cases h
              exact ⟨h1, shrS_arrs_app h3 fun r hr => by rw [List.mem_singleton.mp hr]; exact h1⟩
            · contradiction
          · cases h; exact ⟨h1, h3⟩
      · contradiction
    · split at h
      · split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          obtain ⟨h1, h3⟩ := chkArgs_shrS args hw hI' hargs
          split at h
          · cases h; exact ⟨h1, h3⟩
          split at h
          · contradiction
          rename_i Γk hk
          have hk1 := h1.shr (CtxShr.use hk)
          split at h
          · split at h
            · cases h
              exact ⟨hk1, shrS_arrs_app h3 fun r hr => by rw [List.mem_singleton.mp hr]; exact hk1⟩
            · contradiction
          · cases h; exact ⟨hk1, h3⟩
      · contradiction
    · contradiction
  | .onAbort _ x g, Γ, _, hw, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i ox hx
      split at h
      · contradiction
      · rename_i arr harr
        cases h
        have hh : CtxShrS S Γ (Γ.hold (W2.fv g)) := CtxShrS.of_shr (CtxShr.hold (W2.fv g) Γ)
        obtain ⟨x1, x3⟩ := chk_shrS x hw.1.1
          ((hI.sub fun _ hy => by simp [asgs, hy]).names hh.names) hx
        refine ⟨(hh.trans x1).restore _, fun r' hr' => ?_⟩
        obtain ⟨r, hr, og', hog', -, rfl⟩ := W2.guardArrs_mem harr r' hr'
        have hg := ((hh.trans (x3 r hr)).restore Γ).shr (CtxShr.prune _)
        exact hg.trans (chk_shrS g hw.1.2
          ((hI.sub fun _ hy => by simp [asgs, hy]).names hg.names) hog').1
  | .with_ _ c hn caps args body, Γ, _, hw, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    have hargsw : codesS1 args = true := hw.1.1.1.1
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      · split at h
        · split at h
          · contradiction
          rename_i Γ0 aarr adead aos hargs
          obtain ⟨h0, a0⟩ := chkArgs_shrS args hargsw (hI.sub fun _ hy => by simp [asgs, hy]) hargs
          split at h
          · cases h; exact ⟨h0, a0⟩
          split at h
          · contradiction
          rename_i we hwe
          split at h
          · rename_i T hd Γb arr bos hb
            obtain ⟨b1, b3⟩ := chk_shrS body hw.1.2
              (((hI.sub fun _ hy => by simp [asgs, hy]).names h0.names).cons _ _) hb
            have hown : ∀ r ∈ arr, CtxShrS S Γ r.ctx.tail := fun r hr => h0.trans (b3 r hr).tail
            have hpass : ∀ r ∈ (arr.filter (·.cap != c)).map Arr.tail, CtxShrS S Γ r.ctx :=
              fun r hr => by
                obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
                exact hown r' (List.mem_filter.mp hr').1
            have hesc : ∀ hd' ce', ∀ r ∈ W2.withEscs hd' ce' caps c arr, CtxShrS S Γ r.ctx :=
              fun _ _ r hr => by
                obtain ⟨r', hr', -, hr⟩ := W2.withEscs_mem hr
                rw [W2.escArrs_ctx hr]
                exact hown r' hr'
            split at h
            · contradiction
            · rename_i Γj hj
              have hΓj : CtxShrS S Γ Γj := by
                have hbt : CtxShrS S Γ Γb := h0.trans b1.tail
                have ho : ∀ L ∈ (arr.filter (·.cap == c)).map (·.ctx.tail), CtxShrS S Γ L := by
                  intro L hL
                  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
                  exact hown r (List.mem_filter.mp hr).1
                split at hj
                · split at hj
                  · cases hj; exact hbt
                  · rename_i L Ls hLs
                    rw [hLs] at ho
                    exact CtxShrS.joinAll (ho L List.mem_cons_self)
                      (fun L' h' => ho L' (List.mem_cons_of_mem _ h')) hj
                · exact CtxShrS.joinAll hbt ho hj
              split at h
              · rename_i Γa pe hfu hfa
                have ha : CtxShrS S Γ Γa :=
                  (hΓj.shr (CtxShr.prune _)).shr (CtxShr.finUse hfu)
                have hpe : ∀ r ∈ pe, CtxShrS S Γ r.ctx :=
                  CtxShrS.finArrs hfa (shrS_arrs_app hpass (hesc _ _))
                have hfin : ∀ (E : Nat → List String), ∀ r ∈ W2.escArrs E caps Γa,
                    CtxShrS S Γ r.ctx :=
                  fun E r hr => by rw [W2.escArrs_ctx hr]; exact ha
                repeat' (split at h)
                all_goals first | contradiction | (cases h; first
                  | exact ⟨ha, shrS_arrs_app (shrS_arrs_app a0 hpe) (hfin _)⟩
                  | exact ⟨ha, shrS_arrs_app (shrS_arrs_app a0 hpe) (by simp)⟩)
              · contradiction
          · contradiction
        · contradiction
    · contradiction
  | .variant _ v bare args, Γ, _, hw, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw; replace hw := hw.1
    simp only [chk] at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i Γ' arr dead aos hr
    cases h
    exact chkArgs_shrS args hw (hI.sub fun _ hy => by simpa [asgs] using hy) hr
  | .match_ _ none x pats bodies, Γ, _, hw, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i ox hx
    obtain ⟨x1, x3⟩ := chk_shrS x hw.1.1.2 (hI.sub fun _ hy => by simp [asgs, hy]) hx
    split at h
    · cases h; exact ⟨x1, x3⟩
    split at h
    · rename_i n
      split at h
      · contradiction
      rename_i en hen
      split at h
      · contradiction
      generalize hA : W2.armOuts p C ox.ctx en pats bodies = A at h
      cases A with
      | none => contradiction
      | some l =>
        cases l with
        | nil => simp only at h; cases h; exact ⟨x1, x3⟩
        | cons o os =>
          simp only at h
          split at h
          · contradiction
          rename_i j hj
          cases h
          have hj' := joinArms_shrS hj (armOuts_shrS pats bodies hw.1.2
            ((hI.sub fun _ hy => by simp [asgs, hy]).names x1.names) hA)
          exact ⟨x1.trans hj'.1, shrS_arrs_app x3 fun r hr => x1.trans (hj'.2 r hr)⟩
    · contradiction
  | .abort _ x, Γ, _, hw, hI, h => by
    simp only [codeS1] at hw
    have hI' : AsgIn S (asgs x) Γ := hI.sub fun _ hy => by simpa [asgs] using hy
    simp only [chk] at h
    split at h <;> try contradiction
    all_goals
      split at h
      · contradiction
      rename_i ox hx
      obtain ⟨x1, x3⟩ := chk_shrS x hw hI' hx
      split at h
      · cases h; exact ⟨x1, x3⟩
      split at h
      · contradiction
      split at h
      · cases h
        exact ⟨x1, shrS_arrs_app x3 fun r hr => by rw [List.mem_singleton.mp hr]; exact x1⟩
      · contradiction
  | .read _ (.deref _), Γ, _, _, _, h => by
    obtain ⟨_, _, _, _, rfl⟩ := chk_deref h; exact ⟨CtxShrS.refl Γ, by simp⟩
  | .borrow _ (.var _), Γ, _, _, _, h => by
    simp only [chk] at h
    split at h
    · cases h; exact ⟨CtxShrS.refl Γ, by simp⟩
    · contradiction
  | .match_ _ (some _) x pats bodies, Γ, _, hw, hI, h => by
    obtain ⟨-, lx, y, rfl, -, -, hbw, -⟩ := codeS1_matchSome hw
    have hI' : AsgIn S (asgsL bodies) Γ := hI.sub fun _ hy => by simp [asgs, hy]
    simp only [chk] at h
    split at h
    · contradiction
    rename_i n sos nu hmp
    split at h
    · contradiction
    rename_i en hen
    split at h
    · contradiction
    split at h
    · contradiction
    generalize hA : W2.armRefs p C Γ en _ sos pats bodies = A at h
    cases A with
    | none => contradiction
    | some l =>
      cases l with
      | nil => simp only at h; cases h; exact ⟨CtxShrS.refl Γ, by simp⟩
      | cons o os => exact joinArms_shrS h (armRefs_shrS pats bodies hbw hI' hA)
  | .read _ (.selfField f), Γ, _, _, _, h => by
    obtain ⟨_, _, _, -, -, -, harr, -, hc⟩ := chk_selfField h
    refine ⟨?_, by simp [harr]⟩
    rcases hc with ⟨-, -, hc⟩ | ⟨-, -, -, -, hc⟩ <;> rw [hc]
    · exact CtxShrS.refl Γ
    · exact CtxShrS.of_shr (CtxShr.setField f false Γ)
  | .read _ (.field ..), _, _, hw, _, _
  | .assign _ (.selfField _) _, _, _, hw, _, _
  | .assign _ (.field ..) _, _, _, hw, _, _
  | .borrow _ (.selfField _), _, _, hw, _, _ | .borrow _ (.deref _), _, _, hw, _, _
  | .borrow _ (.field ..), _, _, hw, _, _
  | .resume .., _, _, hw, _, _
  | .cancel .., _, _, hw, _, _
  | .queue .., _, _, hw, _, _ | .push .., _, _, hw, _, _ | .pop .., _, _, hw, _, _
  | .dropEmpty .., _, _, hw, _, _ | .destroyCaps .., _, _, hw, _, _
  | .fieldLit .., _, _, hw, _, _
  | .project .., _, _, hw, _, _ | .new .., _, _, hw, _, _ => by simp [codeS1] at hw

theorem chkArgs_shrS : ∀ (es : List Expr) {Γ : Ctx} {done ts : List Ty}
    {r : Ctx × List Arr × Bool × List Node}, codesS1 es = true → AsgIn S (asgsL es) Γ →
    chkArgs p C Γ done ts es = some r → CtxShrS S Γ r.1 ∧ ∀ a ∈ r.2.1, CtxShrS S Γ a.ctx
  | [], Γ, _, ts, _, _, _, h => by
    cases ts with
    | nil => simp only [chkArgs, Option.some.injEq] at h; subst h; exact ⟨CtxShrS.refl Γ, by simp⟩
    | cons => simp [chkArgs] at h
  | e :: es, Γ, _, ts, _, hw, hI, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    cases ts with
    | nil => simp [chkArgs] at h
    | cons t ts =>
      simp only [chkArgs] at h
      split at h
      · contradiction
      rename_i o ho
      obtain ⟨h1, h3⟩ := chk_shrS e hw.1 (hI.sub fun _ hy => by simp [asgsL, hy]) ho
      have hI' : AsgIn S (asgsL es) o.ctx :=
        (hI.sub fun _ hy => by simp [asgsL, hy]).names h1.names
      split at h
      · contradiction
      split at h
      · cases h; exact ⟨h1, h3⟩
      split at h
      · contradiction
      split at h
      · split at h
        · rename_i y r Γ' arr dead os hr
          obtain ⟨g1, g3⟩ := chkArgs_shrS es hw.2 (hI'.cons _ _) hr
          split at h
          · cases h
            refine ⟨h1.trans g1.tail, shrS_arrs_app h3 fun x hx => ?_⟩
            obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
            exact h1.trans (g3 x' hx').tail
          · contradiction
        · contradiction
      · split at h
        · contradiction
        · rename_i Γ' ab dead os hr
          obtain ⟨g1, g3⟩ := chkArgs_shrS es hw.2 hI' hr
          cases h
          exact ⟨h1.trans g1, shrS_arrs_app h3 fun a ha => h1.trans (g3 a ha)⟩

theorem armOuts_shrS : ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl}
    {os : List Out}, codesS1 bodies = true → AsgIn S (asgsL bodies) Γ →
    W2.armOuts p C Γ en pats bodies = some os → ∀ x ∈ os, ShrSOut S Γ x
  | [], [], Γ, en, os, _, _, h => by
    simp only [W2.armOuts, Option.some.injEq] at h
    subst h
    intro x hx
    simp at hx
  | pat :: pats, body :: bodies, Γ, en, os, hw, hI, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    simp only [W2.armOuts] at h
    split at h
    · contradiction
    rename_i bs hbs
    split at h
    · contradiction
    rename_i ob hob
    split at h
    · contradiction
    rename_i Γ' hΓ'
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i os' hos'
    cases h
    obtain ⟨b1, b3⟩ := chk_shrS body hw.1
      ((hI.sub fun _ hy => by simp [asgsL, hy]).pushBinds bs) hob
    have hd := CtxShr.pushBinds_drop bs Γ
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨?_, fun r hr => ?_⟩
      · rw [CtxShr.popBinds_drop _ hΓ', List.length_reverse]
        have := b1.drop bs.length
        rw [hd] at this
        exact this.shr (CtxShr.prune _)
      · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
        have := (b3 r0 hr0).drop bs.length
        rw [hd] at this
        exact this
    · exact armOuts_shrS pats bodies hw.2 (hI.sub fun _ hy => by simp [asgsL, hy]) hos' x hx
  | [], _ :: _, _, _, _, _, _, h => by simp [W2.armOuts] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [W2.armOuts] at h

theorem armRefs_shrS : ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl}
    {mt : Bool} {sos : List Node} {os : List Out}, codesS1 bodies = true →
    AsgIn S (asgsL bodies) Γ →
    W2.armRefs p C Γ en mt sos pats bodies = some os → ∀ x ∈ os, ShrSOut S Γ x
  | [], [], Γ, en, mt, sos, os, _, _, h => by
    simp only [W2.armRefs, Option.some.injEq] at h
    subst h
    intro x hx
    simp at hx
  | pat :: pats, body :: bodies, Γ, en, mt, sos, os, hw, hI, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    simp only [W2.armRefs] at h
    split at h
    · contradiction
    rename_i bs hbs
    split at h
    · contradiction
    rename_i ob hob
    split at h
    · contradiction
    rename_i Γ' hΓ'
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i os' hos'
    cases h
    obtain ⟨b1, b3⟩ := chk_shrS body hw.1
      ((hI.sub fun _ hy => by simp [asgsL, hy]).pushRefs mt sos bs) hob
    have hd := CtxShr.pushRefs_drop mt sos bs Γ
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨?_, fun r hr => ?_⟩
      · rw [CtxShr.popRefs_drop _ hΓ', List.length_reverse]
        have := b1.drop bs.length
        rw [hd] at this
        exact this.shr (CtxShr.prune _)
      · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
        have := (b3 r0 hr0).drop bs.length
        rw [hd] at this
        exact this
    · exact armRefs_shrS pats bodies hw.2 (hI.sub fun _ hy => by simp [asgsL, hy]) hos' x hx
  | [], _ :: _, _, _, _, _, _, _, _, h => by simp [W2.armRefs] at h
  | _ :: _, [], _, _, _, _, _, _, _, h => by simp [W2.armRefs] at h
end

/-- (U) A `with` body's check leaves an outer level no assignment of the body targets with origins
some of those it had at the start, or dead: in its context after and in every abort point's. -/
theorem with_unasgShr {Γ : Ctx} {c : String} {we : Entry} {body : Expr} {o : Out}
    (hw : codeS1 body = true) (h : chk p C ((c, we) :: Γ) body = some o) :
    ∀ K ∈ o.ctx :: o.arr.map (·.ctx), ∀ k < Γ.length,
      (∀ y ∈ asgs body, Ctx.lvl ((c, we) :: Γ) y ≠ some k) →
      ∀ r', K.ent k = some (.ref r') → ∀ x ∈ r'.os,
        x = .stale ∨ ∃ r0, Ctx.ent ((c, we) :: Γ) k = some (.ref r0) ∧ x ∈ r0.os := by
  intro K hK k hk hna r' hK' x hx
  let S : Nat → Prop := fun k => Γ.length ≤ k ∨ ∃ y ∈ asgs body, Ctx.lvl ((c, we) :: Γ) y = some k
  have hI : AsgIn S (asgs body) ((c, we) :: Γ) :=
    ⟨fun y hy k hk => .inr ⟨y, hy, hk⟩, fun k hk => .inl (by simp only [List.length_cons] at hk; omega)⟩
  obtain ⟨o1, o3⟩ := chk_shrS (S := S) body hw hI h
  have hKS : CtxShrS S ((c, we) :: Γ) K := by
    rcases List.mem_cons.mp hK with rfl | hK
    · exact o1
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hK
      exact o3 r hr
  have hnS : ¬ S k := by
    rintro (hl | ⟨y, hy, hl⟩)
    · omega
    · exact hna y hy hl
  obtain ⟨a, ha⟩ := ctx_ent_some (Γ := (c, we) :: Γ) (k := k) (by simp only [List.length_cons]; omega)
  rcases hKS.ent hnS ha hK' r' rfl x hx with hs | ⟨r0, rfl, hr0⟩
  · exact .inl hs
  · exact .inr ⟨r0, ha, hr0⟩

/-- (N) No borrow of a `with` body's outcome holds a level an assigned name resolves to at the
start (the body borrows no name it assigns; none held one then): in its context after and in every
abort point's. -/
theorem with_asgNoLoc (hf : Soundness.Frag p) {Δ : Ctx} {body : Expr} {o : Out}
    (hw : codeS1 body = true) (hA : W4.argsIn (W4.sigOf p) body = true)
    (hd : disj (asgs body) (borrowsOf body) = true) (hbn : Soundness.Ctx.Bnd Δ)
    (hnb : ∀ y ∈ asgs body, NoBr Δ y) (h : chk p C Δ body = some o) :
    ∀ K ∈ o.ctx :: o.arr.map (·.ctx), ∀ y ∈ asgs body, ∀ k, Δ.lvl y = some k →
      ∀ m r, K.ent m = some (.ref r) → ¬ LvIn k r.os := by
  intro K hK y hy k hk m r hm hl
  have hc : (borrowsOf body).contains y = false := by
    have := List.all_eq_true.mp hd y hy
    simpa using this
  obtain ⟨n1, -, n3⟩ := chk_noBrO hf body hw hA hc hbn (hnb y hy) h
  have hg := Soundness.chk_gle' body h
  have hKn : NoBr K y ∧ K.map Prod.fst = Δ.map Prod.fst := by
    rcases List.mem_cons.mp hK with rfl | hK
    · exact ⟨n1, Soundness.Ctx.GLe.names hg.1⟩
    · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hK
      exact ⟨n3 r0 hr0, Soundness.Ctx.GLe.names (hg.2 r0 hr0)⟩
  obtain ⟨z, hz⟩ := Soundness.Ctx.ent_mem hm
  apply hKn.1 z r hz k hl
  rw [nameAt_of_names hKn.2 k]
  exact nameAt_of_lvl hk

end chk

end KW.Refine
