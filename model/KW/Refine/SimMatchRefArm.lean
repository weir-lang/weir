/-
One arm of `match &x` (S2, decision 3510): weir's `matchBinders (some false)` declares each binder
a borrow of its payload borrowing what the scrutinee does (`mbDeclsR`), which `check₂`'s
`W2.pushRefs false sos` realises as `Corr.ref` entries (`seqDecl_invE` of a borrow), and the end of
their scope pops them (`W2.popRefs`) as `seq_let_pop` pops a borrow `let`. The by-value arm's
machinery (`SimMatch.lean`) with borrow binders.
-/
module

public import KW.Refine.MatchRefSpec

@[expose] public section

namespace KW.Refine
open KW.Check (St CTy Binding Flow Local)

/-! ## The declarations of an arm, borrow binders -/

section decls
variable {p : Program} {C : W2.Cert}

/-- The relation of `matchBinders (some false)`' declarations to `armBinds`' binders: a borrow of
the payload, borrowing `sOs`. -/
def RDRel (sOs : List Nat) (d : MDecl) (b : String × Ty) : Prop :=
  d.1 = b.1 ∧ d.2.1 = CTy.of (.ref b.2) ∧ d.2.2.2 = sOs ∧ W2.tyW2 b.2 = true

theorem RDRel.names {sOs : List Nat} : ∀ {ds : List MDecl} {bs : List (String × Ty)},
    UnitF2 (RDRel sOs) ds bs → ds.map (·.1) = bs.map (·.1)
  | _, _, .nil => rfl
  | _, _, .cons h hr => by simp [h.1, RDRel.names hr]

theorem mbDeclsR_rel (vd : VariantDecl) (sOs : List Nat)
    (hty : ∀ t ∈ vd.payload, W2.tyW2 t = true) :
    ∀ (bs : List (String × Nat)) (j : Nat), j + bs.length = vd.payload.length →
    UnitF2 (RDRel sOs) (mbDeclsR (some vd) sOs j bs) ((bs.zip (vd.payload.drop j)).filterMap
      fun ((b, _), t) => if b = "_" then none else some (b, t)) ∧
    (mbDeclsR (some vd) sOs j bs).map (·.1) = (bs.map (·.1)).filter (· != "_")
  | [], j, _ => by simp [mbDeclsR, UnitF2.nil]
  | (b, bl) :: bs, j, h => by
    simp only [List.length_cons] at h
    have hj : j < vd.payload.length := by omega
    obtain ⟨ih1, ih2⟩ := mbDeclsR_rel vd sOs hty bs (j + 1) (by omega)
    rw [List.drop_eq_getElem_cons hj, List.zip_cons_cons, List.filterMap_cons]
    have hmb : CTy.ref (mbTy (some vd) j) = CTy.of (.ref vd.payload[j]) := by
      simp [mbTy, List.getElem?_eq_getElem hj, CTy.of]
    by_cases hb : b = "_"
    · subst hb
      simp only [mbDeclsR, bne_self_eq_false, Bool.false_eq_true, ite_false, List.nil_append,
        ite_true, List.map_cons, List.filter_cons]
      exact ⟨ih1, ih2⟩
    · have hb' : (b != "_") = true := by simpa using hb
      simp only [mbDeclsR, hb', ite_true, ite_eq_right hb, List.singleton_append, List.map_cons,
        List.filter_cons]
      refine ⟨.cons ⟨rfl, hmb, rfl, hty _ (List.getElem_mem hj)⟩ ih1, ?_⟩
      simp [ih2]

theorem mbDeclsR_names (vd? : Option VariantDecl) (sOs : List Nat) :
    ∀ (bs : List (String × Nat)) (j : Nat),
    (mbDeclsR vd? sOs j bs).map (·.1) = (bs.map (·.1)).filter (· != "_")
  | [], _ => rfl
  | (b, bl) :: bs, j => by
    by_cases hb : b = "_"
    · subst hb; simp [mbDeclsR, mbDeclsR_names vd? sOs bs (j + 1)]
    · have hb' : (b != "_") = true := by simpa using hb
      simp [mbDeclsR, hb', mbDeclsR_names vd? sOs bs (j + 1)]

/-- What the binders' check₂ origins `sos` ask of a state and context (S2): levels `ν` maps into
the scrutinee's weir origins `sOs`, nothing outside the unit. -/
def SosOK (s : St) (Γ : W2.Ctx) (sOs : List Nat) (sos : List W2.Node) : Prop :=
  (∀ n ∈ sos, ValNode n) ∧ W2.Node.frame ∉ sos ∧ W2.Node.ext ∉ sos ∧
    (∀ k, LvIn k sos → ∃ j, nuOf (binds s.ctx) Γ k = some j ∧ j ∈ sOs) ∧
    (W2.Node.variantOut ∈ sos → OutK s)

theorem SosOK.phiVal {s : St} {Γ : W2.Ctx} {sOs : List Nat} {sos : List W2.Node} (u : Ty)
    (h : SosOK s Γ sOs sos) : PhiVal s (nuOf (binds s.ctx) Γ) sOs (.ref u) sos := by
  have hto : W2.tyOs (.ref u) sos = sos := by simp [W2.tyOs, W2.isRefTy]
  refine ⟨fun hm => absurd (hto ▸ hm) h.2.1, fun hm => absurd (hto ▸ hm) h.2.2.1,
    fun k hk => h.2.2.2.1 k (hto ▸ hk), fun hm => h.2.2.2.2 (hto ▸ hm)⟩

/-- `SosOK` across a declaration: its levels are below the context's, kept by the alignment. -/
theorem SosOK.decl {s : St} {Γ : W2.Ctx} {sOs : List Nat} {sos : List W2.Node} {x : String}
    {t : CTy} {l : Nat} {os : List Nat} {o : Check.Owner} {E : W2.Entry} (hx : x ≠ "self")
    (h : SosOK s Γ sOs sos) : SosOK (seqDecl s x t l os o) ((x, E) :: Γ) sOs sos := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun k hk => ?_, h.2.2.2.2⟩
  obtain ⟨j, hj, hjo⟩ := h.2.2.2.1 k hk
  refine ⟨j, ?_, hjo⟩
  rw [seqDecl_binds, nuOf_cons_lt hx (nuOf_lt hj)]; exact hj

theorem bindE_ref (u : Ty) (os : List W2.Node) :
    W2.bindE (.ref u) os = .ref ⟨.ref u, os, false, false⟩ := by
  simp [W2.bindE, W2.isRefTy, W2.shareTy, W2.isMutRef]

theorem pushRefs_cons (os : List W2.Node) (b : String × Ty) (bs : List (String × Ty))
    (Γ : W2.Ctx) : W2.pushRefs false os (b :: bs) Γ =
      W2.pushRefs false os bs ((b.1, .ref ⟨.ref b.2, os, false, false⟩) :: Γ) := rfl

/-- The simulation invariant after an arm's borrow declarations. -/
theorem declsR_inv (o : Check.Owner) {cm : Int} {sOs : List Nat} {sos : List W2.Node}
    {ds : List MDecl} {bs : List (String × Ty)} (hr : UnitF2 (RDRel sOs) ds bs) :
    ∀ (a : St) (Γ : W2.Ctx) (mk : List Bool), (∀ d ∈ ds, d.1 ≠ "self") →
    Inv p C a Γ cm mk → SosOK a Γ sOs sos →
    Inv p C (declsSt o ds a) (W2.pushRefs false sos bs Γ) cm (List.replicate bs.length false ++ mk) ∧
      SosOK (declsSt o ds a) (W2.pushRefs false sos bs Γ) sOs sos := by
  induction hr with
  | nil => intro _ _ _ _ hi hs; exact ⟨hi, hs⟩
  | @cons d b ds bs hd _ ih =>
    intro a Γ mk hx hi hs
    obtain ⟨x, t, l, os⟩ := d
    obtain ⟨y, u⟩ := b
    obtain ⟨h1, h2, h3, h4⟩ := hd
    dsimp only at h1 h2 h3 h4
    subst h1 h2 os
    have hxs : x ≠ "self" := hx _ List.mem_cons_self
    have hi1 := seqDecl_invE (l := l) (os := sOs) (o := o) hi hxs
      (by simpa [W4.tyW4] using W4.tyW4_of_tyW2 h4) hs.1 (hs.phiVal u)
    rw [bindE_ref] at hi1
    have := ih _ _ _ (fun d hd => hx d (List.mem_cons_of_mem _ hd)) hi1 (hs.decl hxs)
    rw [List.length_cons, replicate_cons, pushRefs_cons]
    exact this

theorem popRefs_append : ∀ (L1 L2 : List (String × Ty)) (Δ : W2.Ctx),
    W2.popRefs (L1 ++ L2) Δ = (W2.popRefs L1 Δ).bind (W2.popRefs L2)
  | [], _, _ => rfl
  | (y, u) :: L1, L2, Δ => by
    cases Δ with
    | nil => rfl
    | cons e Δ =>
      obtain ⟨z, e⟩ := e
      cases e with
      | ref r =>
        simp only [List.cons_append, W2.popRefs]
        split
        · exact popRefs_append L1 L2 Δ
        · rfl
      | _ => rfl

/-- `popRefs` succeeds on an arm body's outcome: its binders' entries are borrows of the payload
types where `pushRefs` put them (`GLe` keeps a borrow's type). -/
theorem popR_ok {sos : List W2.Node} {Γ : W2.Ctx} :
    ∀ (L : List (String × Ty)) (Δ : W2.Ctx),
    Soundness.Ctx.GLe p Δ (L.map (fun b => (b.1, W2.Entry.ref ⟨.ref b.2, sos, false, false⟩)) ++ Γ) →
    W2.popRefs L Δ = some (Δ.drop L.length)
  | [], Δ, _ => rfl
  | (y, u) :: L, [], hg => by simp [Soundness.Ctx.GLe] at hg
  | (y, u) :: L, (z, e) :: Δ, hg => by
    simp only [List.map_cons, List.cons_append, Soundness.Ctx.GLe] at hg
    obtain ⟨rfl, he, hg⟩ := hg
    cases e with
    | ref r =>
      simp only [Soundness.Entry.GLe, Soundness.Entry.RefGLe] at he
      simp only [W2.popRefs, he.1, true_and, ite_true, List.length_cons, List.drop_succ_cons]
      exact popR_ok L Δ hg
    | _ => simp [Soundness.Entry.GLe] at he

/-- Below an arm's borrow binders, the alignment relates the context before them. -/
theorem popR_corrN {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat} {cm : Int}
    {R : List (String × Binding)} {sos : List W2.Node} {Γ : W2.Ctx} {mk : List Bool} :
    ∀ (L : List (String × Ty)) (B : List (String × Binding)) (Δ : W2.Ctx),
    B.length = L.length →
    Soundness.Ctx.GLe p Δ (L.map (fun b => (b.1, W2.Entry.ref ⟨.ref b.2, sos, false, false⟩)) ++ Γ) →
    CorrN p s f G X ν cm (B ++ R) Δ (List.replicate L.length false ++ mk) →
    CorrN p s f G X ν cm R (Δ.drop L.length) mk
  | [], [], _, _, _, h => h
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | (y, u) :: L, [], _, hl, _, _ => by simp at hl
  | (y, u) :: L, (x, b) :: B, [], _, hg, _ => by simp [Soundness.Ctx.GLe] at hg
  | (y, u) :: L, (x, b) :: B, (z, e) :: Δ, hl, hg, H => by
    simp only [List.map_cons, List.cons_append, Soundness.Ctx.GLe] at hg
    obtain ⟨rfl, he, hg⟩ := hg
    cases e with
    | ref r =>
      simp only [List.cons_append, List.length_cons, List.replicate_succ] at H
      cases H with
      | ref _ _ _ _ hr =>
        simpa only [List.length_cons, List.drop_succ_cons] using
          popR_corrN L B Δ (by simpa using hl) hg hr
    | _ => simp [Soundness.Entry.GLe] at he

/-- The level map of an arm's alignment sends a borrow binder's level to the binder's local. -/
theorem nuOf_popR {R : List (String × Binding)} {sos : List W2.Node} {Γ : W2.Ctx} :
    ∀ (L : List (String × Ty)) (B : List (String × Binding)) (Δ : W2.Ctx),
    B.length = L.length →
    Soundness.Ctx.GLe p Δ (L.map (fun b => (b.1, W2.Entry.ref ⟨.ref b.2, sos, false, false⟩)) ++ Γ) →
    (∀ b ∈ L, b.1 ≠ "self") → (∀ b ∈ B, ∃ id, b.2 = .loc id) →
    ∀ k j, nuOf (B ++ R) Δ k = some j → (Δ.drop L.length).length ≤ k → j ∈ locIds B
  | [], [], _, _, _, _, _, k, j, hj, hk => by
    have := nuOf_lt hj; simp at hk; omega
  | [], _ :: _, _, hl, _, _, _, _, _, _, _ => by simp at hl
  | (y, u) :: L, [], _, hl, _, _, _, _, _, _, _ => by simp at hl
  | (y, u) :: L, (x, b) :: B, [], _, hg, _, _, _, _, _, _ => by simp [Soundness.Ctx.GLe] at hg
  | (y, u) :: L, (x, b) :: B, (z, e) :: Δ, hl, hg, hns, hB, k, j, hj, hk => by
    simp only [List.map_cons, List.cons_append, Soundness.Ctx.GLe] at hg
    obtain ⟨rfl, -, hg⟩ := hg
    have hy : z ≠ "self" := hns _ List.mem_cons_self
    obtain ⟨id, rfl⟩ := hB _ List.mem_cons_self
    simp only [List.cons_append, nuOf, hy, ite_false] at hj
    simp only [locIds, List.mem_cons]
    split at hj
    · cases hj; exact .inl rfl
    · refine .inr (nuOf_popR L B Δ (by simpa using hl) hg (fun b hb => hns b (List.mem_cons_of_mem _ hb))
        (fun b hb => hB b (List.mem_cons_of_mem _ hb)) k j hj ?_)
      simpa only [List.length_cons, List.drop_succ_cons] using hk

/-- Below the binders, the alignment's level map is the popped context's. -/
theorem nuOf_popR_lt {R : List (String × Binding)} {sos : List W2.Node} {Γ : W2.Ctx} :
    ∀ (L : List (String × Ty)) (B : List (String × Binding)) (Δ : W2.Ctx),
    B.length = L.length →
    Soundness.Ctx.GLe p Δ (L.map (fun b => (b.1, W2.Entry.ref ⟨.ref b.2, sos, false, false⟩)) ++ Γ) →
    (∀ b ∈ L, b.1 ≠ "self") →
    ∀ k < (Δ.drop L.length).length, nuOf (B ++ R) Δ k = nuOf R (Δ.drop L.length) k
  | [], [], _, _, _, _, _, _ => rfl
  | [], _ :: _, _, hl, _, _, _, _ => by simp at hl
  | (y, u) :: L, [], _, hl, _, _, _, _ => by simp at hl
  | (y, u) :: L, (x, b) :: B, [], _, hg, _, _, _ => by simp [Soundness.Ctx.GLe] at hg
  | (y, u) :: L, (x, b) :: B, (z, e) :: Δ, hl, hg, hns, k, hk => by
    simp only [List.map_cons, List.cons_append, Soundness.Ctx.GLe] at hg
    obtain ⟨rfl, -, hg⟩ := hg
    have hy : z ≠ "self" := hns _ List.mem_cons_self
    simp only [List.length_cons, List.drop_succ_cons] at hk ⊢
    have hk' : k < Δ.length := Nat.lt_of_lt_of_le hk (by simp)
    rw [List.cons_append, nuOf_cons_lt hy hk']
    exact nuOf_popR_lt L B Δ (by simpa using hl) hg (fun b hb => hns b (List.mem_cons_of_mem _ hb))
      k hk

/-- A `Post` whose outcome's value part is replaced (its abort points kept): every field but
`ok` reads only the abort points. -/
theorem PostE.setOk {s s' : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {E : List Nat}
    {o o' : W2.Out} {i : Check.Info} (hp : PostE p C s Γ cm mk E o i s') (harr : o'.arr = o.arr)
    (hok : o'.ty ≠ .never →
      CorrX p s' s'.flow (Guarded s') (Ex E s' s'.flow) cm (binds s.ctx) o'.ctx mk ∧
      s'.flow.dead = false ∧ i.ty = CTy.of o'.ty ∧
      (W4.tyW4 o'.ty = true ∧ ∀ n ∈ o'.os, ValNode n) ∧
      PhiVal s' (nuOf (binds s.ctx) o'.ctx) i.origins o'.ty o'.os) :
    PostE p C s Γ cm mk E o' i s' := by
  refine { ctl := hp.ctl, winv := hp.winv, ok := hok, eff := fun r hr => ?_,
           ab := fun r hr => ?_, pend := fun r hr => ?_, crossOk := fun r hr => ?_,
           selfOk := fun r hr => ?_, cause := fun r hr => ?_, escEff := fun r hr => ?_,
           afT := fun r hr => ?_, abX := fun r hr => ?_ }
  all_goals rw [harr] at hr
  · exact hp.eff r hr
  · exact hp.ab r hr
  · exact hp.pend r hr
  · exact hp.crossOk r hr
  · exact hp.selfOk r hr
  · exact hp.cause r hr
  · exact hp.escEff r hr
  · exact hp.afT r hr
  · exact hp.abX r hr

/-- An arm's body outcome of type `!`, its borrow binders popped one at a time (`seq_let_pop`):
the outcome of the arm from before the declarations, up to the end of their scope. Only the abort
points are read: a binder may hold a later binder's level, so an intermediate context need not be
related (the arm relates the final one); an abort record keeps its level map (`RecRel`). -/
theorem declsR_popN (o : Check.Owner) {cm : Int} {ie : Check.Eff} {sOs : List Nat}
    {sos : List W2.Node} {ds : List MDecl} {bs : List (String × Ty)} {bos : List W2.Node}
    (hr : UnitF2 (RDRel sOs) ds bs) :
    ∀ (a : St) (Γ : W2.Ctx) (mk : List Bool) (Γ' : W2.Ctx) (ob : W2.Out) (bi : Check.Info)
      (s7 : St), (∀ d ∈ ds, d.1 ≠ "self") → Inv p C a Γ cm mk → SosOK a Γ sOs sos →
      Post p C (declsSt o ds a) (W2.pushRefs false sos bs Γ) cm (List.replicate bs.length false ++ mk)
        ob bi s7 → ob.ty = .never →
      (bi.ty = .never → s7.flow.dead = true) →
      W2.popRefs bs.reverse ob.ctx = some Γ' →
      Soundness.ArrsGLe p ob.arr (W2.pushRefs false sos bs Γ) → EffLe bi.eff ie →
      Post p C a Γ cm mk ⟨ob.ty, Γ', ob.arr.map (adrop bs.length), bos⟩
        ⟨if s7.flow.dead = true then .never else bi.ty, ie, bi.origins, bi.owner⟩
        (endSt a ds.length s7) := by
  induction hr with
  | nil =>
    intro a Γ mk Γ' ob bi s7 _ _ _ hpb hnv hdead hpop _ he
    simp only [List.reverse_nil, W2.popRefs, Option.some.injEq] at hpop
    subst hpop
    have hs : endSt a 0 s7 = s7 := withScopes_of hpb.ctl.scopes
    show Post p C a Γ cm mk _ _ (endSt a 0 s7)
    rw [hs]
    refine hpb.retype rfl (by
        show List.map (adrop 0) ob.arr = ob.arr
        rw [show adrop 0 = id from funext armDrop_zero, List.map_id])
      (fun hn => absurd hnv hn) he
  | @cons d b ds bs hd _ ih =>
    intro a Γ mk Γ' ob bi s7 hx hi hs hpb hnv hdead hpop hgl he
    obtain ⟨x, t, l, os⟩ := d
    obtain ⟨y, u⟩ := b
    obtain ⟨h1, h2, h3, h4⟩ := hd
    dsimp only at h1 h2 h3 h4
    subst h1 h2 os
    have hxs : x ≠ "self" := hx _ List.mem_cons_self
    have hi1 := seqDecl_invE (l := l) (os := sOs) (o := o) hi hxs
      (by simpa [W4.tyW4] using W4.tyW4_of_tyW2 h4) hs.1 (hs.phiVal u)
    rw [bindE_ref] at hi1
    rw [List.length_cons, replicate_cons] at hpb
    rw [pushRefs_cons] at hpb hgl
    rw [List.reverse_cons, popRefs_append] at hpop
    cases hp1 : W2.popRefs bs.reverse ob.ctx with
    | none => rw [hp1] at hpop; cases hpop
    | some Γ1 =>
      rw [hp1] at hpop
      simp only [Option.bind_some] at hpop
      obtain ⟨r, hctx⟩ : ∃ r, Γ1 = (x, .ref r) :: Γ' := by
        cases Γ1 with
        | nil => simp [W2.popRefs] at hpop
        | cons e Γ1 =>
          obtain ⟨z, e⟩ := e
          cases e with
          | ref r =>
            simp only [W2.popRefs] at hpop
            split at hpop
            · rename_i hc
              obtain ⟨rfl, -⟩ := hc
              simp only [Option.some.injEq] at hpop
              exact ⟨r, by rw [hpop]⟩
            · cases hpop
          | _ => simp [W2.popRefs] at hpop
      have hpi := ih (seqDecl a x (CTy.of (.ref u)) l sOs o)
        ((x, .ref ⟨.ref u, sos, false, false⟩) :: Γ) (false :: mk) Γ1 ob bi s7
        (fun d hd => hx d (List.mem_cons_of_mem _ hd)) hi1 (hs.decl hxs) hpb hnv hdead hp1 hgl he
      have hgl' : Soundness.ArrsGLe p (ob.arr.map (adrop bs.length))
          ((x, .ref ⟨.ref u, sos, false, false⟩) :: Γ) := by
        intro r hr
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact Soundness.Ctx.GLe.drop_pushRefs (hgl r' hr')
      have hd8 : (endSt (seqDecl a x (CTy.of (.ref u)) l sOs o) ds.length s7).flow.dead =
          s7.flow.dead := endFl_dead _ _ _
      have hs8 : ((if s7.flow.dead = true then CTy.never else bi.ty) = .never ∧
          endSt (seqDecl a x (CTy.of (.ref u)) l sOs o) ds.length s7 =
            seqDead (endSt (seqDecl a x (CTy.of (.ref u)) l sOs o) ds.length s7)) ∨
          ((if s7.flow.dead = true then CTy.never else bi.ty) ≠ .never ∧
          endSt (seqDecl a x (CTy.of (.ref u)) l sOs o) ds.length s7 =
            endSt (seqDecl a x (CTy.of (.ref u)) l sOs o) ds.length s7) := by
        cases h7 : s7.flow.dead
        · refine Or.inr ⟨?_, rfl⟩
          simp only [Bool.false_eq_true, ite_false]
          intro hn; have := hdead hn; rw [h7] at this; cases this
        · exact Or.inl ⟨by simp, (seqDead_of (by rw [hd8, h7])).symm⟩
      have hpop' := seq_let_pop (ie := ie) (bos := bos) hi hxs hpi hs8 hctx hgl'
        (EffLe.refl _) (fun _ h => h) (.inr ⟨_, rfl⟩) (fun h => absurd hnv h)
        (fun h => absurd hnv h)
      rw [endSt_cons, hd8] at hpop'
      simp only [List.map_map, List.length_cons] at hpop' ⊢
      have hf : (W2.Arr.tail ∘ adrop bs.length) = adrop (bs.length + 1) :=
        funext (armDrop_tail bs.length)
      rw [hf] at hpop'
      exact hpop'.retype rfl rfl (fun hn => absurd hnv hn) (EffLe.refl _)

/-- The borrow binders are visible in an arm body; other names as outside. `match &mut` binders
(`mt`) only where the body never uses them whole (S2b, decision 3522). -/
theorem vis_pushR {Γ : W2.Ctx} {mk : List Bool} {mt : Bool} {sos : List W2.Node}
    {bs : List (String × Ty)} {e : Expr}
    (hmt : mt = true → ∀ x ∈ bs.map (·.1), x ∉ Check.nonDerefNames e)
    (h : ∀ x ∈ W2.fv e, x ∈ bs.map (·.1) ∨
      (maskOf Γ mk x = false ∧ (∀ t, W2.Ctx.find Γ x ≠ some (.held t)) ∧
        (∀ T kd o, W2.Ctx.find Γ x ≠ some (.loc (.cont T kd) o)) ∧
        (x ∈ Check.nonDerefNames e → ∀ r, W2.Ctx.find Γ x = some (.ref r) → r.mu = false))) :
    Vis (W2.pushRefs mt sos bs Γ) (List.replicate bs.length false ++ mk) e := by
  rw [Soundness.pushRefs_eq]
  have gen : ∀ (L : List (String × Ty)) (x : String),
      x ∈ L.map (·.1) ∨ (maskOf Γ mk x = false ∧ (∀ t, W2.Ctx.find Γ x ≠ some (.held t)) ∧
        (∀ T kd o, W2.Ctx.find Γ x ≠ some (.loc (.cont T kd) o))) →
      maskOf (L.map (fun b => (b.1, W2.Entry.ref ⟨.ref b.2, sos, mt, false⟩)) ++ Γ)
        (List.replicate L.length false ++ mk) x = false ∧
      (∀ t, W2.Ctx.find (L.map (fun b => (b.1, W2.Entry.ref ⟨.ref b.2, sos, mt, false⟩)) ++ Γ) x ≠
        some (.held t)) ∧
      (∀ T kd o, W2.Ctx.find (L.map (fun b => (b.1, W2.Entry.ref ⟨.ref b.2, sos, mt, false⟩)) ++ Γ) x ≠
        some (.loc (.cont T kd) o)) := by
    intro L
    induction L with
    | nil =>
      intro x hx
      rcases hx with hx | hx
      · simp at hx
      · simpa using hx
    | cons b L ih =>
      intro x hx
      simp only [List.map_cons, List.cons_append, List.length_cons, List.replicate_succ,
        maskOf, W2.Ctx.find]
      by_cases hb : b.1 = x
      · simp [hb]
      · have hb' : (b.1 == x) = false := by simpa using hb
        simp only [hb', Bool.false_eq_true, ite_false]
        refine ih x ?_
        rcases hx with hx | hx
        · left; simp only [List.map_cons, List.mem_cons] at hx
          rcases hx with hx | hx
          · exact absurd hx.symm hb
          · exact hx
        · exact Or.inr hx
  intro x hx
  have := gen bs.reverse x (by
    rcases h x hx with h | h
    · left; simpa using h
    · exact Or.inr ⟨h.1, h.2.1, h.2.2.1⟩)
  refine ⟨by simpa using this.1, by simpa using this.2.1, by simpa using this.2.2, fun hd r hf => ?_⟩
  rcases find_append_ref _ hf with hy | ⟨hn, hf'⟩
  · obtain ⟨b, hb, hxb, rfl⟩ : ∃ b ∈ bs, x = b.1 ∧ r = ⟨.ref b.2, sos, mt, false⟩ := by
      simp only [List.mem_map, List.mem_reverse, Prod.mk.injEq, W2.Entry.ref.injEq] at hy
      obtain ⟨b, hb, h1, h2⟩ := hy
      exact ⟨b, hb, h1.symm, h2.symm⟩
    cases hm : mt
    · rfl
    · exact absurd hd (hmt hm x (by rw [hxb]; exact List.mem_map_of_mem hb))
  · rcases h x hx with hb | ⟨-, -, -, h4⟩
    · obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hb
      exact absurd rfl (hn (b.1, .ref ⟨.ref b.2, sos, mt, false⟩)
        (List.mem_map.mpr ⟨b, List.mem_reverse.mpr hb', rfl⟩))
    · exact h4 hd r hf'

/-- Borrow binders over origins `sos` keep `AsgOK` where no assigned name's level is in `sos`. -/
theorem AsgOK.pushRefs {sos : List W2.Node} (bs : List (String × Ty)) {Γ : W2.Ctx} {e : Expr}
    (hb : Soundness.Ctx.Bnd Γ) (hsb : Soundness.OsBnd Γ.length sos)
    (hx : ∀ x ∈ asgs e, OsNoX Γ x sos) (h : AsgOK Γ e) : AsgOK (W2.pushRefs false sos bs Γ) e :=
  fun x hx' => ⟨NoMv.pushRefs false sos bs (h x hx').1,
    (NoBr.pushRefs false bs hb (h x hx').2 (hx x hx') hsb).2⟩

/-- One arm of `W2.armRefs` (shared, `mt = false`). -/
def armRef (p : Program) (C : W2.Cert) (Γ : W2.Ctx) (en : EnumDecl) (sos : List W2.Node) (pat : Pat)
    (body : Expr) : Option W2.Out :=
  match W2.armBinds en pat with
  | none => none
  | some bs =>
    match W2.chk p C (W2.pushRefs false sos bs Γ) body with
    | none => none
    | some ob =>
      match W2.popRefs bs.reverse ob.ctx with
      | none => none
      | some Γ' =>
        if W2.Ctx.reachesFrom Γ' Γ'.length (W2.tyOs ob.ty ob.os) then none
        else some ⟨ob.ty, W2.Ctx.prune Γ', ob.arr.map (adrop bs.length), W2.tyOs ob.ty ob.os⟩

theorem armRefs_cons {Γ : W2.Ctx} {en : EnumDecl} {sos : List W2.Node} {pat : Pat} {body : Expr}
    {pats : List Pat} {bodies : List Expr} :
    W2.armRefs p C Γ en false sos (pat :: pats) (body :: bodies) =
      (armRef p C Γ en sos pat body).bind fun o =>
        (W2.armRefs p C Γ en false sos pats bodies).map (o :: ·) := by
  simp only [W2.armRefs, armRef]
  cases W2.armBinds en pat with
  | none => rfl
  | some bs =>
    simp only
    cases W2.chk p C (W2.pushRefs false sos bs Γ) body with
    | none => rfl
    | some ob =>
      simp only
      cases W2.popRefs bs.reverse ob.ctx with
      | none => rfl
      | some Γ' =>
        simp only
        cases hc : W2.Ctx.reachesFrom Γ' Γ'.length (W2.tyOs ob.ty ob.os)
        · simp only [Bool.false_eq_true, ite_false, Option.bind_some]
          cases W2.armRefs p C Γ en false sos pats bodies <;> rfl
        · rfl

theorem armRefs_snoc {Γ : W2.Ctx} {en : EnumDecl} {sos : List W2.Node} {pat : Pat} {body : Expr} :
    ∀ (pats : List Pat) (bodies : List Expr), pats.length = bodies.length →
    W2.armRefs p C Γ en false sos (pats ++ [pat]) (bodies ++ [body]) =
      (W2.armRefs p C Γ en false sos pats bodies).bind fun os =>
        (armRef p C Γ en sos pat body).map (os ++ [·])
  | [], [], _ => by
    simp only [List.nil_append, armRefs_cons]
    simp only [W2.armRefs, Option.map_some, Option.bind_some]
    cases armRef p C Γ en sos pat body <;> rfl
  | q :: pats, b :: bodies, h => by
    simp only [List.cons_append, armRefs_cons]
    rw [armRefs_snoc pats bodies (by simpa using h)]
    cases armRef p C Γ en sos q b with
    | none => rfl
    | some o =>
      simp only [Option.bind_some]
      cases W2.armRefs p C Γ en false sos pats bodies with
      | none => rfl
      | some os =>
        simp only [Option.bind_some, Option.map_some]
        cases armRef p C Γ en sos pat body <;> rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h

end decls

/-! ## One arm, simulated -/

section arm
variable {p : Program} {C : W2.Cert} {n : Nat}

/-- `SosOK`'s origins name levels of the context. -/
theorem SosOK.bnd {s : St} {Γ : W2.Ctx} {sOs : List Nat} {sos : List W2.Node}
    (h : SosOK s Γ sOs sos) : Soundness.OsBnd Γ.length sos := fun o ho m hm => by
  have hv := h.1 o ho
  cases o with
  | loc k =>
    simp only [W2.Node.lvl, Option.some.injEq] at hm; subst hm
    obtain ⟨j, hj, -⟩ := h.2.2.2.1 _ (.inl ho); exact nuOf_lt hj
  | variant k v =>
    cases v with
    | none =>
      simp only [W2.Node.lvl, Option.some.injEq] at hm; subst hm
      obtain ⟨j, hj, -⟩ := h.2.2.2.1 _ (.inr ho); exact nuOf_lt hj
    | some _ => simp [ValNode] at hv
  | _ => first | (simp [W2.Node.lvl] at hm; done) | (simp [ValNode] at hv; done)

/-- Borrow binders over unmasked origins keep the mask closure (`MaskCl.push`, G2 (a)). -/
theorem maskCl_pushRefs {sos : List W2.Node} {mt : Bool} : ∀ (bs : List (String × Ty)) {Γ : W2.Ctx}
    {mk : List Bool}, MaskCl Γ mk → mk.length = Γ.length → ValCl mk sos →
    MaskCl (W2.pushRefs mt sos bs Γ) (List.replicate bs.length false ++ mk)
  | [], _, _, h, _, _ => by simpa [W2.pushRefs] using h
  | b :: bs, Γ, mk, h, hl, hv => by
    have := maskCl_pushRefs (mt := mt) bs (MaskCl.push (y := b.1) (e := .ref ⟨.ref b.2, sos, mt, false⟩) h hl
      (fun r hr => by cases hr; exact hv)) (by simp [hl])
      (fun m hm => by rw [maskAt_cons_false]; exact hv m hm)
    simp only [W2.pushRefs, List.foldl_cons, List.length_cons, List.replicate_succ',
      List.append_assoc, List.singleton_append] at this ⊢
    exact this

set_option maxHeartbeats 4000000 in
/-- One arm of `match &x` after `matchArmPat` accepted it, with no guard in force outside any
clause: its borrow binders, its body and the end of their scope simulate `armRef` from the arm's
start. -/
theorem armR_sim (hB : SimB p C n) (hGB : GoodB p C n) {cm : Int} {mk : List Bool} {Δ : W2.Ctx}
    {en : EnumDecl} {pat : Pat} {body : Expr} {vd : VariantDecl} {sOs : List Nat}
    {sos : List W2.Node} {sOwner : Check.Owner} {a : St} {β : Type}
    {K : Check.Info → List Nat → Check.M β} {P : β → St → Prop} (hK : ∀ bi os, Fr (K bi os))
    (hkb : 3 * wd body + 1 < n) (hwb : codeS1 body = true) (hsynb : synOK body = true)
    (habb : W4.argsIn (W4.sigOf p) body = true)
    (hself : ∀ b ∈ pat.binders, b.1 ≠ "self")
    (hvis : ∀ x ∈ W2.fv body, (x ∈ pat.binders.map (·.1) ∧ x ≠ "_") ∨
      (maskOf Δ mk x = false ∧ (∀ t, W2.Ctx.find Δ x ≠ some (.held t)) ∧
        (∀ T kd o, W2.Ctx.find Δ x ≠ some (.loc (.cont T kd) o)) ∧
        (x ∈ Check.nonDerefNames body → ∀ r, W2.Ctx.find Δ x = some (.ref r) → r.mu = false)))
    (hasg : AsgOK Δ body) (hox : ∀ y ∈ asgs body, OsNoX Δ y sos)
    (hgd : a.ctx.guards = []) (hmc : MaskCl Δ mk) (hvs : ValCl mk sos)
    (hcl : hasGuard body = true → a.ctx.clause = none)
    (hi : Inv p C a Δ cm mk) (hso : SosOK a Δ sOs sos)
    (hf : en.variants.find? (fun (v : VariantDecl) => v.name == pat.variant) = some vd)
    (hl : pat.binders.length = vd.payload.length)
    (hty : ∀ t ∈ vd.payload, W2.tyW2 t = true)
    (hcont : ∀ bi os sE o', os = bi.origins → armRef p C Δ en sos pat body = some o' →
      Post p C a Δ cm mk o' bi sE → bi.ty.hasErr = false →
      (noGuard body = true → SeqArrOk p a o'.arr) → QS (K bi os) sE P) :
    QS (do
      let ids ← Check.matchBinders (some false) (some vd) sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      K bi os) a P := by
  have hm := hi.mute
  obtain ⟨hrel, hnames⟩ := mbDeclsR_rel vd sOs hty pat.binders 0 (by simpa using hl)
  simp only [List.drop_zero] at hrel
  have hlen := UnitF2.length hrel
  refine qs_bind' (by fr_tac)
    (fun _ => fr_bind (fr_chkBlock _ _) fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono (qs_matchBindersR hm) fun ids s1 ⟨hs1, hids, hnd⟩ hm1 _ => ?_)
  generalize hds : mbDeclsR (some vd) sOs 0 pat.binders = ds at *
  generalize hbs : (pat.binders.zip vd.payload).filterMap
    (fun ((b, _), t) => if b = "_" then none else some (b, t)) = bs at *
  have hbs' : W2.armBinds en pat = some bs := by
    rw [← hbs]; exact armBinds_of hf hl (hnames ▸ hnd)
  have hx : ∀ d ∈ ds, d.1 ≠ "self" := by
    intro d hd
    have : d.1 ∈ ds.map (·.1) := List.mem_map_of_mem hd
    rw [hnames] at this
    obtain ⟨b, hb, he⟩ := List.mem_map.mp (List.mem_filter.mp this).1
    rw [← he]; exact hself b hb
  have hbD : binds (declsSt sOwner ds a).ctx = (declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx :=
    declsSt_binds sOwner ds a
  have hb1 : binds s1.ctx = binds (declsSt sOwner ds a).ctx := by
    rw [hs1, binds_withScopes_cons, hbD]; rfl
  obtain ⟨hsw, hscl, -⟩ := declsSt_same sOwner ds a
  obtain ⟨hiD, -⟩ := declsR_inv sOwner hrel a Δ mk hx hi hso
  have hi1 : Inv p C s1 (W2.pushRefs false sos bs Δ) cm (List.replicate bs.length false ++ mk) := by
    rw [hs1]; exact inv_withScopes (by rw [← hs1, hb1]) hiD (GStack.arm hi.winv.stack sOwner ds)
  have hvis1 : Vis (W2.pushRefs false sos bs Δ) (List.replicate bs.length false ++ mk) body := by
    refine vis_pushR (fun h => nomatch h) fun x hx' => ?_
    rcases hvis x hx' with ⟨h1, h2⟩ | h
    · left
      have : x ∈ ds.map (·.1) := by rw [hnames]; exact List.mem_filter.mpr ⟨h1, by simpa using h2⟩
      rwa [RDRel.names hrel] at this
    · exact Or.inr h
  have hm1' : s1.mute = 0 := hi1.mute
  have hg1 : s1.ctx.guards = [] := by
    rw [hs1]; exact (declsSt_misc sOwner ds a).2.2.2.2.trans hgd
  have hgi1 : GImm s1 (W2.pushRefs false sos bs Δ) (List.replicate bs.length false ++ mk)
      (hasGuard body) (bfree body) (Check.takesPayload body) := by
    refine ⟨maskCl_pushRefs bs hmc (CorrN.len hi.corr) hvs, fun ⟨h, hc⟩ => ?_, fun h => absurd hg1 h,
      fun h => NoSelfFin.pushRefs bs (hi.corr.noSelfFin (hcl (h.resolve_right fun h' => h' hg1)))⟩
    exfalso
    rcases h with h | h
    · exact hc (by rw [hs1]; exact hscl.trans (hcl h))
    · exact h hg1
  have hsb := hso.bnd
  refine qs_bind' (fr_chkBlock _ _) (fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono (qs_and (hB body hkb s1 _ cm _ hwb hsynb habb hvis1
        (AsgOK.pushRefs bs hi.corr.bnd hsb hox hasg) hgi1 hi1 (GH.nil hg1))
      (hGB body hkb s1 _ hwb hsynb hi1.winv ⟨hsynb, .inl hg1⟩ hi1.glob hi1.capScope hi1.bindTy))
      fun bi s7 ⟨⟨ob, hob, hpb, hab⟩, hnt⟩ hm7 _ => ?_)
  have hsc7 : s7.ctx.scopes = declsPs a.ctx.locals.size ds :: a.ctx.scopes := by
    rw [hpb.ctl.scopes, hs1]; rfl
  obtain ⟨hndps, -⟩ := declsPs_ids a.ctx.locals.size ds
  refine qs_bind' (by fr_tac) (fun _ => hK _ _)
    (qs_mono (qs_matchArmEnd_ok (hm7.trans hm1') hpb.winv.mutFree.muts hsc7 hndps)
      fun os sE ⟨hos, hsE, _, hval, hesc⟩ _ _ => ?_)
  -- the body's outcome, from the state of the declarations as `let`s
  have hpD : Post p C (declsSt sOwner ds a) (W2.pushRefs false sos bs Δ) cm
      (List.replicate bs.length false ++ mk) ob bi
      (withScopes s7 (declsSt sOwner ds a).ctx.scopes) := by
    have := post_withScopes (declsSt sOwner ds a).ctx.scopes hpb (by
      show binds (declsSt sOwner ds a).ctx = binds s1.ctx; exact hb1.symm)
      (GStack.back (sc := declsPs a.ctx.locals.size ds :: a.ctx.scopes) hiD.winv.stack
        (by rw [← hs1]; exact hpb.ctl))
      (fun g hg => absurd (show g ∈ s1.ctx.guards from hg) (by rw [hg1]; simp))
    rw [hs1] at this
    exact this
  obtain ⟨hgo, hga⟩ := Soundness.chk_gle' (p := p) (C := C) body hob
  have hgo' : Soundness.Ctx.GLe p ob.ctx
      (bs.reverse.map (fun b => (b.1, W2.Entry.ref ⟨.ref b.2, sos, false, false⟩)) ++ Δ) := by
    rw [← Soundness.pushRefs_eq]; exact hgo
  have hpop : W2.popRefs bs.reverse ob.ctx = some (ob.ctx.drop bs.length) := by
    have := popR_ok bs.reverse ob.ctx hgo'; rwa [List.length_reverse] at this
  have htos : ∀ {n : W2.Node}, n ∈ W2.tyOs ob.ty ob.os → n ∈ ob.os :=
    fun {n} hn => by unfold W2.tyOs at hn; split at hn <;> simp_all
  have hlenB : ((declsPs a.ctx.locals.size ds).reverse).length = bs.reverse.length := by
    simp [declsPs_length, hlen]
  have hnsB : ∀ b ∈ bs.reverse, b.1 ≠ "self" := fun b hb => by
    have : b.1 ∈ ds.map (·.1) := by
      rw [RDRel.names hrel]; exact List.mem_map_of_mem (List.mem_reverse.mp hb)
    obtain ⟨d, hd, he⟩ := List.mem_map.mp this
    rw [← he]; exact hx d hd
  have hlocB : ∀ b ∈ (declsPs a.ctx.locals.size ds).reverse, ∃ id, b.2 = .loc id := by
    have : ∀ (n : Nat) (ds : List MDecl), ∀ b ∈ declsPs n ds, ∃ id, b.2 = .loc id := by
      intro n ds
      induction ds generalizing n with
      | nil => intro b hb; cases hb
      | cons d ds ih =>
        intro b hb
        simp only [declsPs, List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact ⟨n, rfl⟩
        · exact ih _ b hb
    exact fun b hb => this _ _ b (List.mem_reverse.mp hb)
  have hidsB : ∀ j, j ∈ locIds (declsPs a.ctx.locals.size ds).reverse → j ∈ ids := fun j hj => by
    rw [unit_locIds_reverse] at hj; rw [hids]; exact List.mem_reverse.mp hj
  have hbB : binds s7.ctx = (declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx :=
    (binds_of_scopes hpb.ctl.scopes).trans (hb1.trans hbD)
  have hnd1 : (locIds ((declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx)).Nodup := by
    have := hi1.nodup; rwa [hb1, hbD] at this
  have hval' : ∀ j ∈ bi.origins, j ∉ ids := fun j hj hji => by
    have := List.any_eq_false.mp hval j hj
    simp [hji] at this
  have htail : ob.ty ≠ .never → ∃ G X, CorrN p (withScopes s7 (declsSt sOwner ds a).ctx.scopes)
      s7.flow G X (nuOf ((declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx) ob.ctx) cm
      (binds a.ctx) (ob.ctx.drop bs.length) mk := fun hn => by
    obtain ⟨c1, -⟩ := hpD.ok hn
    rw [hbD] at c1
    have c1' := popR_corrN bs.reverse _ ob.ctx hlenB hgo' (by rw [List.length_reverse]; exact c1)
    rw [List.length_reverse] at c1'
    exact ⟨_, _, c1'⟩
  -- the arm end's R-Escape (S1b): no borrow left, and not the value, names a binder's level
  have hrb : ob.ty ≠ .never → RefsBelow (ob.ctx.drop bs.length).length (ob.ctx.drop bs.length) := by
    intro hn e he r hr k hk
    obtain ⟨G, X, ht⟩ := htail hn
    obtain ⟨o, ho, hok⟩ : ∃ o ∈ r.os, o = .loc k ∨ o = .variant k none := by
      rcases hk with hk | hk
      · exact ⟨_, hk, .inl rfl⟩
      · exact ⟨_, hk, .inr rfl⟩
    obtain ⟨id, hid, j, hj, hjo⟩ := (ht.refHolds e he r hr o ho).2 k hok
    refine Nat.lt_of_not_le fun hge => ?_
    have hjB := nuOf_popR bs.reverse _ ob.ctx hlenB hgo' hnsB hlocB k j hj
      (by rw [List.length_reverse]; exact hge)
    have hidS : id ∈ scopeIds s7.ctx :=
      locIds_scopeIds (by rw [hbB, locIds_append]; exact List.mem_append_right _ hid)
    have hidn : ids.contains id = false := by
      cases hc : ids.contains id
      · rfl
      · exfalso
        rw [locIds_append, List.nodup_append] at hnd1
        have : id ∈ locIds (declsPs a.ctx.locals.size ds).reverse := by
          rw [unit_locIds_reverse, ← hids]; exact List.mem_reverse.mpr (by simpa using hc)
        exact hnd1.2.2 id this id hid rfl
    exact hesc id hidS hidn j (hidsB j hjB) hjo
  have hbb : ob.ty ≠ .never → ∀ k, LvIn k (W2.tyOs ob.ty ob.os) →
      k < (ob.ctx.drop bs.length).length := by
    intro hn k hk
    obtain ⟨-, -, -, -, c5⟩ := hpD.ok hn
    rw [hbD] at c5
    obtain ⟨j, hj, hjo⟩ := c5.2.2.1 k hk
    exact Nat.lt_of_not_le fun hge => hval' j hjo (hidsB j (nuOf_popR bs.reverse _ ob.ctx hlenB hgo'
      hnsB hlocB k j hj (by rw [List.length_reverse]; exact hge)))
  have hbnd : ob.ty ≠ .never → KW.Soundness.Ctx.Bnd (ob.ctx.drop bs.length) := fun hn => by
    obtain ⟨G, X, ht⟩ := htail hn
    refine ⟨fun m r hm o ho l hl => ?_, ht.instBnd⟩
    obtain ⟨y, hy⟩ := KW.Soundness.Ctx.ent_mem hm
    obtain ⟨hloc, -⟩ := ht.refHolds _ hy r rfl o ho
    cases o with
    | loc k =>
      simp only [W2.Node.lvl, Option.some.injEq] at hl
      subst hl; exact hrb hn _ hy r rfl _ (.inl ho)
    | variant k v =>
      cases v with
      | none =>
        simp only [W2.Node.lvl, Option.some.injEq] at hl
        subst hl; exact hrb hn _ hy r rfl _ (.inr ho)
      | some _ => simp [LocNode] at hloc
    | _ => first | (simp [W2.Node.lvl] at hl; done) | (simp [LocNode] at hloc; done)
  have hosb : ob.ty ≠ .never →
      KW.Soundness.OsBnd (ob.ctx.drop bs.length).length (W2.tyOs ob.ty ob.os) := fun hn o ho l hl => by
    obtain ⟨-, -, -, c4, -⟩ := hpD.ok hn
    have hv := c4.2 o (htos ho)
    cases o with
    | loc k =>
      simp only [W2.Node.lvl, Option.some.injEq] at hl
      subst hl; exact hbb hn _ (.inl ho)
    | variant k v =>
      cases v with
      | none =>
        simp only [W2.Node.lvl, Option.some.injEq] at hl
        subst hl; exact hbb hn _ (.inr ho)
      | some _ => simp [ValNode] at hv
    | _ => first | (simp [W2.Node.lvl] at hl; done) | (simp [ValNode] at hv; done)
  have hreach : W2.Ctx.reachesFrom (ob.ctx.drop bs.length) (ob.ctx.drop bs.length).length
      (W2.tyOs ob.ty ob.os) = false := by
    unfold W2.Ctx.reachesFrom
    rw [List.any_eq_false]
    intro o ho
    by_cases hn : ob.ty = .never
    · have h0 : W2.tyOs ob.ty ob.os = [] := by simp [W2.tyOs, W2.isRefTy, hn]
      rw [h0] at ho
      exact (KW.Soundness.Ctx.reachF_ind (fun _ => False) (fun _ _ h => h.elim) _ []
        (fun _ h => absurd h List.not_mem_nil) o ho).elim
    · have hb := KW.Soundness.OsBnd.reach (hbnd hn) (hosb hn) o ho
      cases hl' : o.lvl with
      | none => simp
      | some m =>
        have := hb m hl'
        simp at this ⊢
        omega
  have hao : armRef p C Δ en sos pat body =
      some ⟨ob.ty, W2.Ctx.prune (ob.ctx.drop bs.length), ob.arr.map (adrop bs.length),
        W2.tyOs ob.ty ob.os⟩ := by
    simp only [armRef, hbs', hob, hpop, hreach, Bool.false_eq_true, ite_false]
  -- the abort points through the declarations popped one at a time, at type `!`; the value
  -- and the final context related directly
  let i0 : Check.Info := ⟨if s7.flow.dead = true then .never else
    if ob.ty = .never then .unit else CTy.of ob.ty, bi.eff, bi.origins, bi.owner⟩
  have hp0 : Post p C (declsSt sOwner ds a) (W2.pushRefs false sos bs Δ) cm
      (List.replicate bs.length false ++ mk) ⟨.never, ob.ctx, ob.arr, ob.os⟩ i0
      (withScopes s7 (declsSt sOwner ds a).ctx.scopes) :=
    hpD.retype rfl rfl (fun h => absurd rfl h) (EffLe.refl _)
  have hd0 : i0.ty = .never → (withScopes s7 (declsSt sOwner ds a).ctx.scopes).flow.dead = true := by
    show (if s7.flow.dead = true then _ else _) = _ → s7.flow.dead = true
    cases s7.flow.dead
    · intro h
      simp only [Bool.false_eq_true, ite_false] at h
      split at h
      · cases h
      · rename_i hn; exact absurd (seq_of_never h) hn
    · intro _; rfl
  have hP0 := declsR_popN sOwner (ie := bi.eff) (bos := W2.tyOs ob.ty ob.os) hrel a Δ mk _
    ⟨.never, ob.ctx, ob.arr, ob.os⟩ i0 _ hx hi hso hp0 rfl hd0 hpop hga (EffLe.refl _)
  have hsE' : sE = endSt a ds.length (withScopes s7 (declsSt sOwner ds a).ctx.scopes) := by
    rw [hsE]; simp only [endSt, ← endFlow_declsPs]; rfl
  rw [← hsE'] at hP0
  have hP := hP0.setOk (o' := ⟨ob.ty, W2.Ctx.prune (ob.ctx.drop bs.length),
      ob.arr.map (adrop bs.length), W2.tyOs ob.ty ob.os⟩) rfl (fun hn => by
    have hn' : ob.ty ≠ .never := hn
    obtain ⟨c1, c2, -, c4, c5⟩ := hpD.ok hn'
    rw [hbD] at c1 c5
    have hag : ∀ k < (ob.ctx.drop bs.length).length, nuOf (binds a.ctx) (ob.ctx.drop bs.length) k =
        nuOf ((declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx) ob.ctx k := fun k hk => by
      have := nuOf_popR_lt (R := binds a.ctx) bs.reverse _ ob.ctx hlenB hgo' hnsB k
        (by rw [List.length_reverse]; exact hk)
      rw [List.length_reverse] at this; exact this.symm
    have hc : CorrN p (withScopes s7 (declsSt sOwner ds a).ctx.scopes) s7.flow
        (Guarded (withScopes s7 (declsSt sOwner ds a).ctx.scopes))
        (DeadH p (withScopes s7 (declsSt sOwner ds a).ctx.scopes) s7.flow)
        (nuOf (binds a.ctx) (ob.ctx.drop bs.length)) cm (binds a.ctx) (ob.ctx.drop bs.length) mk := by
      have c1' := popR_corrN bs.reverse _ ob.ctx hlenB hgo' (by rw [List.length_reverse]; exact c1)
      rw [List.length_reverse] at c1'
      exact CorrN.X_mono (fun _ h => h.elim (fun e => by simp [Ex] at e) id) (c1'.narrow (hrb hn') hag)
    have hdE : sE.flow.dead = s7.flow.dead := by rw [hsE']; exact endFl_dead _ _ _
    show CorrX p sE sE.flow (Guarded sE) (Ex [] sE sE.flow) cm (binds a.ctx)
        (W2.Ctx.prune (ob.ctx.drop bs.length)) mk ∧ sE.flow.dead = false ∧ _ ∧ _ ∧
      PhiVal sE (nuOf (binds a.ctx) (W2.Ctx.prune (ob.ctx.drop bs.length))) bi.origins ob.ty
        (W2.tyOs ob.ty ob.os)
    rw [prune_bnd (hbnd hn')]
    refine ⟨?_, by rw [hdE]; exact c2, ?_, ⟨c4.1, fun m hm => c4.2 m (htos hm)⟩, ?_⟩
    · rw [hsE']
      have h2 := corr_ctx (s := withScopes s7 (declsSt sOwner ds a).ctx.scopes)
        (s' := endSt a ds.length (withScopes s7 (declsSt sOwner ds a).ctx.scopes)) rfl rfl rfl hc
      have h3 := corr_flow_other h2
        (f' := (endSt a ds.length (withScopes s7 (declsSt sOwner ds a).ctx.scopes)).flow)
        (fun j hj => endFl_get_lt _ _ _ _ (hi.winv.bindSz j hj))
        (fun j m _ h => by rw [show (endSt a ds.length _).flow = endFl _ _ _ from rfl, endFl_orig]; exact h)
        (fun _ _ h => h.lose (endFl_lose _ _ _))
      exact CorrN.X_mono (X := DeadH p (withScopes s7 (declsSt sOwner ds a).ctx.scopes) s7.flow)
        (fun _ h => Or.inr (DeadH.of_locals (s := withScopes s7 (declsSt sOwner ds a).ctx.scopes)
          (deadH_endFl h _ _) (fun _ hj => ⟨hj, rfl⟩) fun _ _ hj hj' => hj (by
            change _ ∈ locIds (binds (declsSt sOwner ds a).ctx)
            rw [hbD, locIds_append]; exact List.mem_append_right _ hj')))
        (corr_G (G := Guarded (withScopes s7 (declsSt sOwner ds a).ctx.scopes)) (fun _ h => h) h3)
    · have c2' : s7.flow.dead = false := c2
      have c2'' : (withScopes s7 (declsSt sOwner ds a).ctx.scopes).flow.dead = false := c2
      simp [i0, hn', c2', c2'']
    · rw [hsE']
      exact (((c5.of_sub fun _ h => htos h).nu fun k hk =>
        hag k (hbb hn' k (hk.sub fun _ h => tyOs_sub h))).of_ctx rfl rfl))
  refine hcont bi os sE _ hos hao (hP.retype rfl rfl (fun hn => ?_) (EffLe.refl _)) hnt
    fun hg r hr t ht hwt => ?_
  · obtain ⟨-, -, c3, c4, -⟩ := hpb.ok hn
    exact ⟨hn, c3, ⟨c4.1, fun n hn => c4.2 n (htos hn)⟩, (hP.ok hn).2.2.2.2⟩
  · -- the arm's abort points, through the binders popped (as a by-value arm's)
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    have hb1' : binds s1.ctx = (declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx := hb1.trans hbD
    have hcl1 : s1.ctx.clause = a.ctx.clause := by rw [hs1]; exact hscl
    have hw1 : s1.ctx.withs = a.ctx.withs := by rw [hs1]; exact hsw
    obtain ⟨t', ht', -⟩ := hpb.eff r' hr'
    have hnot := nameLv_not_decl hb1' hx ht'
    exact abortFree_drop _ _ (hab hg r' hr' t ((aLv_decls hb1' hcl1 hnot).2 ht)
      (by rw [hw1]; exact hwt))

/-- `match &x`'s arm loop simulation invariant, from the state `s1` after the scrutinee, in the
context `Δ` before it: `W2.armRefs` of the arms done joins (`W2.joinArms`) to an outcome weir's
joined flow `jf`, type `t` and gathered origins realise (`LoopS`'s borrow form), whose abort
points owe nothing unguarded where the arms hold no guard (`ng`). -/
def LoopSR (p : Program) (C : W2.Cert) (en : EnumDecl) (Δ : W2.Ctx) (sos : List W2.Node) (cm : Int)
    (mk : List Bool) (s1 : St) (e0 : Check.Eff) (ng : Prop) (done : List (Pat × Expr))
    (r : Check.Eff × Option (CTy × Check.Owner) × Option Flow × List Nat) (st : St) : Prop :=
  ∃ os, W2.armRefs p C Δ en false sos (done.map (·.1)) (done.map (·.2)) = some os ∧ EffLe e0 r.1 ∧
    ((os = [] ∧ r.2.2.1 = none ∧ r.2.1 = none ∧ st = s1) ∨
     (∃ o os' J t ow jf, os = o :: os' ∧ W2.joinArms p o os' = some J ∧ r.2.1 = some (t, ow) ∧
       r.2.2.1 = some jf ∧ t.hasErr = false ∧
       Post p C s1 Δ cm mk J ⟨t, r.1, r.2.2.2, ow⟩ (seqReset st jf) ∧ (ng → SeqArrOk p s1 J.arr)))

theorem LoopSR.pre {en : EnumDecl} {Δ : W2.Ctx} {sos : List W2.Node} {cm : Int} {mk : List Bool}
    {s1 : St} {e0 : Check.Eff} {ng : Prop} {done : List (Pat × Expr)}
    {r : Check.Eff × Option (CTy × Check.Owner) × Option Flow × List Nat} {st : St}
    (h : LoopSR p C en Δ sos cm mk s1 e0 ng done r st) : ArmPre p s1 r st := by
  obtain ⟨_, _, _, h⟩ := h
  rcases h with ⟨-, h1, h2, h3⟩ | ⟨_, _, _, _, _, jf, -, -, -, hjf, -, hpJ, -⟩
  · exact .inl ⟨h1, h2, h3⟩
  · exact .inr ⟨jf, hjf, hpJ.ctl, hpJ.winv⟩

theorem SosOK.binds {s s' : St} {Γ : W2.Ctx} {sOs : List Nat} {sos : List W2.Node}
    (h : SosOK s Γ sOs sos) (hb : binds s'.ctx = binds s.ctx)
    (hcl : s'.ctx.clause = s.ctx.clause) : SosOK s' Γ sOs sos := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun k hk => ?_, fun hm => ?_⟩
  · rw [hb]; exact h.2.2.2.1 k hk
  · obtain ⟨cl, h1, h2⟩ := h.2.2.2.2 hm
    exact ⟨cl, hcl.trans h1, h2⟩

set_option maxHeartbeats 8000000 in
/-- One step of `match &x`'s arm loop, simulated. -/
theorem stepR_sim (hB : SimB p C n) (hGB : GoodB p C n) {l : Nat} {sty : CTy} {en : EnumDecl}
    {sOs : List Nat} {sos : List W2.Node} {sOwner : Check.Owner} {pat : Pat} {body : Expr}
    {s1 : St} {Δ : W2.Ctx} {cm : Int} {mk : List Bool} {e0 : Check.Eff} {ng : Prop}
    {done : List (Pat × Expr)} {eff : Check.Eff} {joined : Option (CTy × Check.Owner)}
    {jflow : Option Flow} {jos : List Nat} {st : St}
    (hi1 : Inv p C s1 Δ cm mk) (hso : SosOK s1 Δ sOs sos)
    (hgd : s1.ctx.guards = []) (hmc : MaskCl Δ mk) (hvs : ValCl mk sos)
    (hcl : hasGuard body = true → s1.ctx.clause = none)
    (hngg : ng → noGuard body = true)
    (hkb : 3 * wd body + 1 < n) (hwb : codeS1 body = true) (hsynb : synOK body = true)
    (habb : W4.argsIn (W4.sigOf p) body = true)
    (hself : ∀ b ∈ pat.binders, b.1 ≠ "self")
    (hvis : ∀ x ∈ W2.fv body, (x ∈ pat.binders.map (·.1) ∧ x ≠ "_") ∨
      (maskOf Δ mk x = false ∧ (∀ t, W2.Ctx.find Δ x ≠ some (.held t)) ∧
        (∀ T kd o, W2.Ctx.find Δ x ≠ some (.loc (.cont T kd) o)) ∧
        (x ∈ Check.nonDerefNames body → ∀ r, W2.Ctx.find Δ x = some (.ref r) → r.mu = false)))
    (hasg : AsgOK Δ body) (hox : ∀ y ∈ asgs body, OsNoX Δ y sos)
    (hty : ∀ vd ∈ en.variants, ∀ t ∈ vd.payload, W2.tyW2 t = true)
    (hI : LoopSR p C en Δ sos cm mk s1 e0 ng done (eff, joined, jflow, jos) st)
    (hF : LoopFr s1 (eff, joined, jflow, jos) st) :
    QS (do
      let vd? ← Check.matchArmPat sty (some en) (some false) false pat
      Check.modifyFlow fun _ => s1.flow
      let ids ← Check.matchBinders (some false) vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      let fl ← Check.getFlow
      let jflow' ← Check.matchFlow l jflow fl
      let joined' ← Check.matchJoin l joined bi
      pure (ForInStep.yield (eff.join bi.eff, joined', jflow', jos ++ os))) st
      fun r st' => ∃ b', r = .yield b' ∧
        LoopSR p C en Δ sos cm mk s1 e0 ng (done ++ [(pat, body)]) b' st' := by
  obtain ⟨os0, hos0, he0, hI⟩ := hI
  have hpre : st.mute = 0 ∧ Inv p C (seqReset st s1.flow) Δ cm mk ∧ Ctl p s1 (seqReset st s1.flow) := by
    rcases hI with ⟨-, -, -, rfl⟩ | ⟨o, os', J, t, ow, jf, -, -, -, hjf, -, hpJ, -⟩
    · exact ⟨hi1.mute, hi1, Ctl.refl p _⟩
    · exact ⟨hpJ.winv.mute, seq_inv_reset (s4 := seqReset st jf) hi1 hpJ.ctl hpJ.winv
          fun h => FrLive.reset (s4 := seqReset st jf) hpJ.ctl.frame h (hF jf hjf h),
        seq_reset_ctl (s4 := seqReset st jf) hpJ.ctl⟩
  obtain ⟨hmst, hia, hca⟩ := hpre
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchArmPat_ref hmst) fun vd? st1 ⟨hst1, hvd, hsome, hlen⟩ _ _ => ?_)
  subst st1
  obtain ⟨vd, hvd'⟩ := Option.isSome_iff_exists.mp (hsome (Or.inl rfl))
  subst hvd'
  have hf : en.variants.find? (fun (v : VariantDecl) => v.name == pat.variant) = some vd := hvd.symm
  qs_bindc; apply qs_modifyFlow; intro _ _
  have hdone : (done ++ [(pat, body)]).map (·.1) = done.map (·.1) ++ [pat] ∧
      (done ++ [(pat, body)]).map (·.2) = done.map (·.2) ++ [body] := by simp
  refine armR_sim (a := seqReset st s1.flow) (Δ := Δ) hB hGB (fun _ _ => by fr_tac) hkb hwb hsynb
    habb hself hvis hasg hox (hca.guards.trans hgd)
    hmc hvs (fun h => hca.clause.trans (hcl h)) hia (hso.binds (seq_ctl_binds hca) hca.clause) hf (hlen vd rfl)
    (hty vd (List.mem_of_find?_eq_some hf)) fun bi os sE o' hos hao hpa hnt harr => ?_
  subst hos
  have hos1 : W2.armRefs p C Δ en false sos ((done ++ [(pat, body)]).map (·.1))
      ((done ++ [(pat, body)]).map (·.2)) = some (os0 ++ [o']) := by
    rw [hdone.1, hdone.2, armRefs_snoc _ _ (by simp), hos0, Option.bind_some, hao]; rfl
  have hharr : ng → SeqArrOk p (seqReset st s1.flow) o'.arr := fun h => harr (hngg h)
  qs_bindc; apply qs_getFlow; intro _ _
  rcases hI with ⟨rfl, rfl, rfl, rfl⟩ | ⟨o, os', J, t, ow, jf, rfl, hJ, rfl, rfl, ht, hpJ, hJarr⟩
  · refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_matchFlow_none fun _ _ => ?_)
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_matchJoin_none fun _ _ => ?_)
    refine qs_pure ⟨_, rfl, _, hos1, he0.trans (effLe_join_left _ _), Or.inr
      ⟨o', [], o', _, bi.owner, sE.flow, rfl, rfl, rfl, rfl, armTy_hasErr hnt, ?_, hharr⟩⟩
    exact hpa.retype rfl rfl (fun hn => ⟨hn, by rw [armTy_live (hpa.ok hn).2.1]; exact (hpa.ok hn).2.2.1,
      (hpa.ok hn).2.2.2.1, (hpa.ok hn).2.2.2.2.mono fun _ h => List.mem_append_right _ h⟩)
      (effLe_join_right _ _)
  · have hmE : sE.mute = 0 := hpa.winv.mute
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
      (qs_mono (qs_matchFlow_some hmE) fun r sE' ⟨hsE', j, hr, hj⟩ _ _ => ?_)
    subst sE' hr
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
      (qs_mono (qs_matchJoin_some hmE) fun r sE' ⟨hsE', t', ow', ht', hr⟩ _ _ => ?_)
    subst sE' hr
    have hgall := Soundness.armRefs_gle' (p := p) (C := C) _ _ hos1
    have hgJ' := Soundness.joinArms_gle (p := p) hJ fun x hx => hgall x (List.mem_append_left _ hx)
    have hgJ : Soundness.Ctx.GLe p J.ctx Δ := hgJ'.1
    have hgo : Soundness.Ctx.GLe p o'.ctx Δ := (hgall o' (by simp)).1
    obtain ⟨J', hJ', harr', hok⟩ := join_step (s4 := seqReset st jf) hpJ hpa.deadTy hj hgJ hgo
      (CTy.ne_err_of_hasErr ht) (CTy.ne_err_of_hasErr (armTy_hasErr hnt)) ht' hi1.decl.fieldsMd
    have hpJ' := seq_if_post (i := ⟨t', eff.join bi.eff, jos ++ bi.origins, ow'⟩) hi1.winv hpJ hpa.deadTy hj
      harr' hok
      (effLe_join_left _ _) (effLe_join_right _ _)
    refine qs_pure ⟨_, rfl, o :: (os' ++ [o']), by rw [hos1]; rfl,
      he0.trans (effLe_join_left _ _), Or.inr
      ⟨o, os' ++ [o'], J', t', ow', j, rfl, by rw [joinArms_snoc, hJ, Option.bind_some, hJ'], rfl, rfl,
        ?_, hpJ', fun h => ?_⟩⟩
    · have := CTy.join_hasErr _ _ ht (armTy_hasErr (f := sE.flow) hnt)
      rw [ht'] at this; exact this
    · rw [harr']
      exact seq_arrOk_cat (hJarr h) hca (hharr h)

end arm

end KW.Refine
