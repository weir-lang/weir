/-
What a record of an abort to a `with` level `t` makes of the locals above `t` its holders link to
(G2 (c), `RecDeadL`): the abort's `unwind` leaves each of them unowned, and one that is a copy
`.var` local held by a local at or below `t` makes the edge check's `unwoundHolders` report, so
on a quiet path each is dead on the record (`DeadF`).
-/
module

public import KW.Refine.GuardCut

@[expose] public section

namespace KW.Refine
open KW.Check (St Flow Local Binding)

/-- The level map names only bound locals. -/
theorem rd_nuOf_mem : ∀ {bs : List (String × Binding)} {Γ : W2.Ctx} {n j : Nat},
    nuOf bs Γ n = some j → j ∈ locIds bs
  | _, [], _, _, h => by simp [nuOf] at h
  | bs, (y, _) :: Γ, n, j, h => by
    by_cases hy : y = "self"
    · simp only [nuOf, hy, ite_true] at h
      split at h
      · cases h
      · exact rd_nuOf_mem h
    · cases bs with
      | nil => simp [nuOf, hy] at h
      | cons b bs =>
        rcases b with ⟨_, i | _⟩
        · simp only [nuOf, hy, ite_false] at h
          split at h
          · cases h; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (rd_nuOf_mem h)
        · simp only [nuOf, hy, ite_false] at h
          split at h
          · cases h
          · exact rd_nuOf_mem (bs := bs) h

/-- `Corr`'s bound locals are variables. -/
theorem CorrN.rd_kindVar {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) : ∀ j ∈ locIds bs, (s.ctx.locals.getD j default).kind = .var := by
  induction h with
  | nil => intro j hj; simp [locIds] at hj
  | loc hl _ _ _ _ _ ih | masked hl _ _ ih | held hl _ _ _ ih =>
    intro j hj
    simp only [locIds, List.mem_cons] at hj
    rcases hj with rfl | hj
    · exact hl.getD.2
    · exact ih j hj
  | ref hl _ _ _ _ ih =>
    intro j hj
    simp only [locIds, List.mem_cons] at hj
    rcases hj with rfl | hj
    · exact hl.kind
    · exact ih j hj
  | cap _ _ _ _ ih | inst _ _ _ _ _ _ _ ih => simpa [locIds] using ih
  | self _ _ _ ih | selfS _ _ _ _ ih => exact ih


/-- Every borrow entry of a related context has φ through `ν` (`CorrN.refPhi`, SimCallSim). -/
theorem CorrN.rd_refPhi {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {n j : Nat}
    {r : W2.RefE} (h : CorrN p s f G X ν cm bs Γ mk) (hns : ∀ b ∈ bs, b.1 ≠ "self")
    (hn : Γ.ent n = some (.ref r)) (hj : nuOf bs Γ n = some j) : ∃ b, PhiRef s f X ν j b r.os := by
  induction h with
  | nil => simp [W2.Ctx.ent] at hn
  | @loc _ y id t o bs' Γ' mk' _ _ _ _ _ _ ih | @masked _ y id t bs' Γ' mk' _ _ _ ih
  | @held _ y id t bs' Γ' mk' _ _ _ _ ih =>
    have hy : y ≠ "self" := hns _ (List.mem_cons_self ..)
    have hns' : ∀ b ∈ bs', b.1 ≠ "self" := fun b hb => hns b (List.mem_cons_of_mem _ hb)
    rcases Nat.lt_or_ge n Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_cons_lt hy hlt] at hj
      exact ih hns' hn hj
    · have := ent_lt hn
      obtain rfl : n = Γ'.length := by simp at this; omega
      rw [ent_cons_top] at hn; cases hn
  | @cap _ _ y ci _ bs' Γ' mk' _ _ _ _ ih | @inst _ _ y ci _ bs' Γ' mk' _ _ _ _ _ _ _ ih =>
    have hy : y ≠ "self" := hns _ (List.mem_cons_self ..)
    have hns' : ∀ b ∈ bs', b.1 ≠ "self" := fun b hb => hns b (List.mem_cons_of_mem _ hb)
    rcases Nat.lt_or_ge n Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_cons_lt hy hlt] at hj
      exact ih hns' hn hj
    · have := ent_lt hn
      obtain rfl : n = Γ'.length := by simp at this; omega
      rw [ent_cons_top] at hn; cases hn
  | @self _ _ bs' Γ' mk' _ _ _ ih | @selfS _ _ _ _ bs' Γ' mk' _ _ _ _ ih =>
    rcases Nat.lt_or_ge n Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_self_lt hlt] at hj
      exact ih hns hn hj
    · have := ent_lt hn
      obtain rfl : n = Γ'.length := by simp at this; omega
      rw [ent_cons_top] at hn; cases hn
  | @ref _ y id r' b bs' Γ' mk' _ _ _ hφ _ ih =>
    have hy : y ≠ "self" := hns _ (List.mem_cons_self ..)
    have hns' : ∀ b ∈ bs', b.1 ≠ "self" := fun b hb => hns b (List.mem_cons_of_mem _ hb)
    rcases Nat.lt_or_ge n Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_cons_lt hy hlt] at hj
      exact ih hns' hn hj
    · have := ent_lt hn
      obtain rfl : n = Γ'.length := by simp at this; omega
      rw [ent_cons_top] at hn; rw [nuOf_top hy] at hj
      cases hn; cases hj
      exact ⟨b, hφ⟩

/-- The record `F` of an abort to `t` from `s` leaves dead every bound `.var` local above `t` that a
bound local at or below `t` holds on `s`'s flow (`unwind` unowns it; a copy one `unwoundHolders`
reports). -/
def UnwDead (p : Program) (s : St) (t : Int) (F : Flow) : Prop :=
  ∀ id ∈ locIds (binds s.ctx), lvlOf s id ≤ t → ∀ j ∈ locIds (binds s.ctx), j ∈ s.flow.orig id →
    t < lvlOf s j → (s.ctx.locals.getD j default).kind = .var → DeadF p s F j = true

/-- `DeadF` on a flow owning no more. -/
theorem DeadF.mono {p : Program} {s : St} {F F' : Flow} {j : Nat} (h : DeadF p s F j = true)
    (hF : ∀ id, F'.get id = true → F.get id = true) : DeadF p s F' j = true := by
  unfold DeadF at h ⊢
  cases e : F'.get j
  · simp only [Bool.not_false, Bool.true_and]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.2
  · rw [hF j e] at h; simp at h

/-- `UnwDead` of a record owning no more. -/
theorem UnwDead.mono {p : Program} {s : St} {t : Int} {F F' : Flow} (h : UnwDead p s t F)
    (hF : ∀ id, F'.get id = true → F.get id = true) : UnwDead p s t F' :=
  fun id hid hlv j hj ho hlt hk => DeadF.mono (h id hid hlv j hj ho hlt hk) hF

/-- `DeadF` at a state whose locals extend `s`'s. -/
theorem DeadF.ext {p : Program} {s s' : St} {F : Flow} {j : Nat} (hl : LocExt s s')
    (hj : j < s.ctx.locals.size) : DeadF p s' F j = DeadF p s F j := by
  unfold DeadF; rw [hl.getD hj]

/-- `RecDeadL` from a relation whose borrows link (`PhiRef`'s `.loc` clause) on flow `f` to locals
of `bs`, each such link from a local at or below `t` to one above `t` dead on the record. -/
theorem recDeadL_edge {p : Program} {s s0 : St} {F f : Flow} {t cm : Int} {G X : Nat → Prop}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s0 f G X (nuOf bs Γ) cm bs Γ mk) (hns : ∀ b ∈ bs, b.1 ≠ "self")
    (hU : ∀ id ∈ locIds bs, lvlOf s id ≤ t → ∀ j ∈ locIds bs, j ∈ f.orig id → t < lvlOf s j →
      (s0.ctx.locals.getD j default).kind = .var → j < s.ctx.locals.size ∧ DeadF p s F j = true) :
    RecDeadL p s F t bs Γ (nuOf bs Γ) := by
  intro m r hm id hid hlv n hn j hj hlt
  obtain ⟨b, hφ⟩ := h.rd_refPhi hns hm hid
  obtain ⟨j', hj', ho⟩ := hφ.2.2.1 n hn
  rw [hj] at hj'; cases hj'
  have hjb := rd_nuOf_mem hj
  exact hU id (rd_nuOf_mem hid) hlv j hjb ho hlt (h.rd_kindVar j hjb)

/-- `RecDeadL` at the abort point `s` from its relation and the record's `UnwDead` (`EdgeSim.rcd`). -/
theorem recDeadL_of_unwDead {p : Program} {s : St} {F : Flow} {t cm : Int} {G X : Nat → Prop}
    {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s s.flow G X (nuOf (binds s.ctx) Γ) cm (binds s.ctx) Γ mk) (hw : WInv p s)
    (hns : ∀ b ∈ binds s.ctx, b.1 ≠ "self") (hU : UnwDead p s t F) :
    RecDeadL p s F t (binds s.ctx) Γ (nuOf (binds s.ctx) Γ) :=
  recDeadL_edge h hns fun id hid hlv j hj ho hlt hk =>
    ⟨hw.bindSz j hj, hU id hid hlv j hj ho hlt hk⟩

/-- `RecDeadL` across states whose locals extend `s`'s, every bound local one of `s`'s. -/
theorem RecDeadL.ext {p : Program} {s s' : St} {F : Flow} {t : Int} {bs : List (String × Binding)}
    {Γ : W2.Ctx} (h : RecDeadL p s F t bs Γ (nuOf bs Γ)) (hl : LocExt s s')
    (hsz : ∀ id ∈ locIds bs, id < s.ctx.locals.size) : RecDeadL p s' F t bs Γ (nuOf bs Γ) := by
  intro m r hm id hid hlv n hn j hj hlt
  have hi := hsz id (rd_nuOf_mem hid)
  have hjs := hsz j (rd_nuOf_mem hj)
  rw [hl.lvl hi] at hlv; rw [hl.lvl hjs] at hlt
  obtain ⟨-, hd⟩ := h m r hm id hid hlv n hn j hj hlt
  exact ⟨Nat.lt_of_lt_of_le hjs hl.size, by rw [DeadF.ext hl hjs]; exact hd⟩

/-- `RecDeadL` of a record owning no more. -/
theorem RecDeadL.mono {p : Program} {s : St} {F F' : Flow} {t : Int} {bs : List (String × Binding)}
    {Γ : W2.Ctx} {ν : Nat → Option Nat} (h : RecDeadL p s F t bs Γ ν)
    (hF : ∀ id, F'.get id = true → F.get id = true) : RecDeadL p s F' t bs Γ ν :=
  fun m r hm id hid hlv n hn j hj hlt =>
    let ⟨h1, h2⟩ := h m r hm id hid hlv n hn j hj hlt
    ⟨h1, DeadF.mono h2 hF⟩

/-! ## The edge check's side: `unwind` unowns above `t`, `unwoundHolders` quiet -/

/-- A loop whose steps all continue from `s` keeping it, each giving `Q` of its element. -/
theorem qs_forIn_unit {γ : Type} {xs : List γ} {f : γ → PUnit → Check.M (ForInStep PUnit)} {s : St}
    (hfr : ∀ a b, Fr (f a b)) (Q : γ → Prop)
    (h : ∀ a ∈ xs, QS (f a ⟨⟩) s fun r s' => r = .yield ⟨⟩ ∧ s' = s ∧ Q a) :
    QS (forIn xs ⟨⟩ f) s fun _ s' => s' = s ∧ ∀ a ∈ xs, Q a := by
  induction xs with
  | nil => exact qs_pure ⟨rfl, fun _ h => nomatch h⟩
  | cons a xs ih =>
    rw [List.forIn_cons]
    refine qs_bind (hfr a ⟨⟩) (fun r => ?_) (qs_mono (h a List.mem_cons_self) fun r s1 ⟨hr, hs, hq⟩ _ => ?_)
    · cases r with
      | done => exact fr_pure _
      | yield => exact fr_forIn hfr
    · subst hr hs
      exact qs_mono (ih fun b hb => h b (List.mem_cons_of_mem _ hb)) fun _ s' ⟨h1, h2⟩ =>
        ⟨h1, fun c hc => (List.mem_cons.mp hc).elim (fun e => e ▸ hq) (h2 c)⟩

set_option maxHeartbeats 4000000 in
/-- A quiet `unwind` to `t` that crosses no guard: its path owns no local above `t` (`unwind`'s last
loop, as in `qs_unwind`). -/
theorem qs_unwind_hiLe {blk : Expr → Check.M Check.Info} (fr_blk : ∀ e, Fr (blk e)) {t : Int}
    {s : St} (hnc : GuardsLe s t) :
    QS (Check.unwind blk t) s fun r _ => ∀ st e, r = .ok (st, e) →
      ∀ id, id < s.ctx.locals.size → t < (s.ctx.locals.getD id default).level → st.get id = false := by
  have hnil : s.ctx.guards.zipIdx.filter (fun a => decide (a.1.level > t)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    have := hnc a.1 (List.fst_mem_of_mem_zipIdx ha)
    simp only [decide_eq_true_eq, gt_iff_lt, Int.not_lt]
    exact this
  unfold Check.unwind
  qs_bindc
  apply qs_getFlow
  intro _ _
  qs_bindc
  apply qs_getCtx
  intro _ _
  qs_bindc
  qs_noopc
  intro _ _
  simp only [hnil, List.forIn_nil, pure_bind]
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  apply qs_getCtx
  intro _ _
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_mono (qs_killAbove_hi (sc := scopeIds s.ctx) _ []) fun r s1 ⟨hs1, hk⟩ _ _ => ?_
  subst s1
  refine qs_pure fun st e h => ?_
  cases h
  exact hk

/-- A quiet `unwoundHolders`: no local in scope at or below `t` holds a copy `.var` local in scope
above `t`; with no `&mut` parameter in force, its `referentEnd` judges nothing (decision 3664). -/
theorem qs_unwoundHolders {st : Flow} {t : Int} {line : Nat} {s : St} (hm : s.mute = 0)
    (hmf : s.ctx.muts = []) :
    QS (Check.unwoundHolders st t line) s fun _ s' => s' = s ∧
      ∀ id ∈ scopeIds s.ctx, (s.ctx.locals.getD id default).level ≤ t →
      ∀ x ∈ scopeIds s.ctx, t < (s.ctx.locals.getD x default).level →
        (s.ctx.locals.getD x default).kind = .var →
        Check.isCopy s.prog (s.ctx.locals.getD x default).ty = true → x ∉ st.orig id := by
  unfold Check.unwoundHolders
  qs_bindc
  qs_noopc
  intro _ _
  have hsc : (StateT.run Check.inScope s).fst = scopeIds s.ctx := rfl
  simp only [hsc]
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  let C : Nat → Prop := fun x => t < (s.ctx.locals.getD x default).level ∧
    (s.ctx.locals.getD x default).kind = .var ∧ Check.isCopy s.prog (s.ctx.locals.getD x default).ty = true
  refine qs_mono (qs_forIn_pre (fun pre (b : List Nat) => ∀ x ∈ pre, C x → x ∈ b)
    (fun _ _ => by no_tac) _ [] [] (fun _ h => nomatch h) ?_) fun ended s1 ⟨hI, hs1⟩ _ _ => ?_
  · intro x _ pre b hb
    qs_bindc
    apply qs_local
    intro _ _
    qs_bindc
    apply qs_prog
    intro _ _
    refine qs_ite (fun hc => qs_pure ⟨_, rfl, fun y hy hcy => ?_⟩)
      (fun hc => qs_pure ⟨_, rfl, fun y hy hcy => ?_⟩)
    · rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_append_left _ (hb y hy hcy)
      · rw [List.mem_singleton.mp hy]; exact List.mem_append_right _ (List.mem_singleton_self _)
    · rcases List.mem_append.mp hy with hy | hy
      · exact hb y hy hcy
      · rw [List.mem_singleton.mp hy] at hcy
        obtain ⟨h1, h2, h3⟩ := hcy
        exfalso; apply hc
        rw [h2, h3]
        simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h1, rfl⟩
  subst s1
  simp only [List.nil_append] at hI
  refine qs_ite (fun he => qs_pure ⟨rfl, fun id _ _ x hx h1 h2 h3 _ => ?_⟩) (fun he => ?_)
  · have := hI x hx ⟨h1, h2, h3⟩
    rw [List.isEmpty_iff] at he; rw [he] at this; exact absurd this List.not_mem_nil
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_mono (qs_forIn_unit (fun _ _ => by fr_tac)
    (fun id => (s.ctx.locals.getD id default).level ≤ t → ∀ x ∈ st.orig id, x ∉ ended)
    fun id _ => ?_) fun _ s1 ⟨hs1, hQ⟩ _ _ => ?_
  · qs_bindc
    apply qs_local
    intro _ _
    refine qs_ite (fun hle => ?_) (fun hle => qs_pure ⟨rfl, rfl, fun h => absurd h hle⟩)
    split
    · exact qs_err_bind hm fun _ => fr_pure _
    · rename_i hf
      refine qs_pure ⟨rfl, rfl, fun _ x hxo hxe => ?_⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
        ((List.find?_isSome (p := ended.contains)).mpr ⟨x, hxo, List.contains_iff_mem.mpr hxe⟩)
      exact hf y hy
  · subst s1
    qs_bindc; apply qs_getCtx; intro _ _
    rw [hmf]
    refine qs_bind (fr_referentEnd _ _ _ _ _) (fun _ => fr_pure _)
      (qs_referentEnd_nil (P := fun _ s2 => Keeps s s2 → QS (pure ()) s2 _) fun _ => ?_)
    exact qs_pure ⟨rfl, fun id hid hle x hx h1 h2 h3 hxo => hQ id hid hle x hxo (hI x hx ⟨h1, h2, h3⟩)⟩

end KW.Refine
