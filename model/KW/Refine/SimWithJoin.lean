/-
The `with`'s join, pruned (G2 (c)): check₂ joins the body's exit with the contexts its aborts to the
`with` arrive with and prunes the result (`Ctx.prune`), so a borrow that reaches a level the body
popped dies. Each joined context is related at its own level map (an abort record's keeps the weir
locals of the levels the body popped, `RecRel`). Pruning each part over the join (`CorrN.pruneAt`)
brings them all to the alignment's level map; what a pruned holder reaches through the joined
borrows is a local above the `with`'s level the record names, dead on the merged flow (`RecDead`),
so the holder is exempt (`DeadH`, `wj_deadH`). The join of the pruned parts holds every borrow the
pruned join holds, and `.stale` where the pruned join killed one (`WjT`), so the pruned join is
related too (`wj_pruneJoin`).
-/
module

public import KW.Refine.SimWithMainBase

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

section
variable {p : Program}

/-- `RefLocM` reads only a borrow's type and `mu` bit. -/
theorem wj_refLocM {s : St} {id : Nat} {r r' : W2.RefE} (h : RefLocM s id r) (ht : r'.ty = r.ty)
    (hm : r'.mu = r.mu) : RefLocM s id r' := by
  obtain ⟨t, o, m, hd⟩ := r
  obtain ⟨t', o', m', hd'⟩ := r'
  simp only at ht hm; subst ht hm; exact h

/-- `prune` over `R` kills borrow `r`. -/
def wjK (R : W2.Ctx) (r : W2.RefE) : Bool := R.reachesFrom R.length r.os && !r.held

theorem wj_reachesFrom_union {R : W2.Ctx} {n : Nat} {x y : List W2.Node} :
    R.reachesFrom n (x ++ y).eraseDups = (R.reachesFrom n x || R.reachesFrom n y) := by
  unfold W2.Ctx.reachesFrom
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨o, ho, hl⟩
    have ho' : o ∈ R.reach (x ++ y) :=
      KW.Soundness.Ctx.reach_mono (by intro z hz; exact List.mem_eraseDups.mp hz) ho
    rcases KW.Soundness.Ctx.reach_append_mem ho' with h | h
    · exact .inl ⟨o, h, hl⟩
    · exact .inr ⟨o, h, hl⟩
  · rintro (⟨o, ho, hl⟩ | ⟨o, ho, hl⟩)
    · exact ⟨o, KW.Soundness.Ctx.reach_mono
        (by intro z hz; exact List.mem_eraseDups.mpr (List.mem_append_left _ hz)) ho, hl⟩
    · exact ⟨o, KW.Soundness.Ctx.reach_mono
        (by intro z hz; exact List.mem_eraseDups.mpr (List.mem_append_right _ hz)) ho, hl⟩

theorem wjK_join {R : W2.Ctx} {ra rb : W2.RefE} (hh : ra.held = rb.held) :
    wjK R { ra with os := (ra.os ++ rb.os).eraseDups } = (wjK R ra || wjK R rb) := by
  unfold wjK
  rw [wj_reachesFrom_union]
  show ((R.reachesFrom R.length ra.os || R.reachesFrom R.length rb.os) && !ra.held) = _
  rw [hh]
  cases R.reachesFrom R.length ra.os <;> cases R.reachesFrom R.length rb.os <;> cases rb.held <;> rfl

theorem wj_join_refL {ra : W2.RefE} {b e : W2.Entry} (h : W2.Entry.join p (.ref ra) b = some e) :
    ∃ rb, b = .ref rb ∧ ra.ty = rb.ty ∧ ra.mu = rb.mu ∧ ra.held = rb.held ∧
      e = .ref { ra with os := (ra.os ++ rb.os).eraseDups } := by
  cases b with
  | ref rb =>
    simp only [W2.Entry.join] at h
    split at h
    · rename_i hc; cases h; exact ⟨rb, rfl, hc.1, hc.2.1, hc.2.2, rfl⟩
    · cases h
  | _ => simp [W2.Entry.join] at h

theorem wj_join_refR {rb : W2.RefE} {a e : W2.Entry} (h : W2.Entry.join p a (.ref rb) = some e) :
    ∃ ra, a = .ref ra := by
  cases a with
  | ref ra => exact ⟨ra, rfl⟩
  | _ => simp [W2.Entry.join] at h

/-- A joined part's entry against the join's: the same where the prune over `R` keeps the join's
borrow, else a borrow of its type holding `.stale`. -/
def WjT (R : W2.Ctx) (e' e : W2.Entry) : Prop :=
  (e' = e ∧ ∀ r, e = .ref r → wjK R r = false) ∨
  ∃ r r', e = .ref r ∧ e' = .ref r' ∧ wjK R r = true ∧ r'.ty = r.ty ∧ r'.mu = r.mu ∧
    r'.held = r.held ∧ W2.Node.stale ∈ r'.os

theorem WjT.ref_of {R : W2.Ctx} {e' : W2.Entry} {r : W2.RefE} (h : WjT R e' (.ref r)) :
    ∃ r', e' = .ref r' ∧ r'.ty = r.ty ∧ r'.mu = r.mu ∧ r'.held = r.held ∧
      (wjK R r = false → r' = r) ∧ (wjK R r = true → W2.Node.stale ∈ r'.os) := by
  rcases h with ⟨rfl, hk⟩ | ⟨r0, r', h0, rfl, hk, h1, h2, h3, h4⟩
  · exact ⟨r, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => (by rw [hk r rfl] at h; cases h)⟩
  · cases h0
    exact ⟨r', rfl, h1, h2, h3, fun h => (by rw [hk] at h; cases h), fun _ => h4⟩

theorem WjT.nonref {R : W2.Ctx} {e' e : W2.Entry} (h : WjT R e' e) (he : ∀ r, e ≠ .ref r) : e' = e := by
  rcases h with ⟨rfl, -⟩ | ⟨r, -, h0, -⟩
  · rfl
  · exact absurd h0 (he r)

theorem wj_T_entJoin {R : W2.Ctx} {a b e a' b' e' : W2.Entry} (h : W2.Entry.join p a b = some e)
    (h' : W2.Entry.join p a' b' = some e') (ha : WjT R a' a) (hb : WjT R b' b) : WjT R e' e := by
  by_cases har : ∃ ra, a = .ref ra
  · obtain ⟨ra, rfl⟩ := har
    obtain ⟨rb, rfl, -, -, h3, rfl⟩ := wj_join_refL h
    obtain ⟨ra', rfl, a1, a2, a3, a4, a5⟩ := ha.ref_of
    obtain ⟨rb', rfl, -, -, -, b4, b5⟩ := hb.ref_of
    obtain ⟨rb'', hrb, -, -, -, rfl⟩ := wj_join_refL h'
    cases hrb
    cases hk : wjK R { ra with os := (ra.os ++ rb.os).eraseDups } with
    | false =>
      have hk' := hk
      rw [wjK_join h3, Bool.or_eq_false_iff] at hk'
      obtain rfl := a4 hk'.1
      obtain rfl := b4 hk'.2
      exact .inl ⟨rfl, fun r hr => by cases hr; exact hk⟩
    | true =>
      refine .inr ⟨_, _, rfl, rfl, hk, a1, a2, a3, ?_⟩
      have hk' := hk
      rw [wjK_join h3, Bool.or_eq_true] at hk'
      rcases hk' with hka | hkb
      · exact List.mem_eraseDups.mpr (List.mem_append_left _ (a5 hka))
      · exact List.mem_eraseDups.mpr (List.mem_append_right _ (b5 hkb))
  · have hna : ∀ r, a ≠ .ref r := fun r e => har ⟨r, e⟩
    obtain rfl := ha.nonref hna
    have hnb : ∀ r, b ≠ .ref r := fun r e => by
      subst e; obtain ⟨ra, rfl⟩ := wj_join_refR h; exact har ⟨ra, rfl⟩
    obtain rfl := hb.nonref hnb
    rw [h] at h'; cases h'
    refine .inl ⟨rfl, fun r hr => ?_⟩
    subst hr
    obtain ⟨ra, -, h1, -⟩ := join_ref h
    exact absurd h1 (hna ra)

theorem wj_join_cons {x y : String} {a b : W2.Entry} {A B J : W2.Ctx}
    (h : W2.Ctx.join p ((x, a) :: A) ((y, b) :: B) = some J) :
    ∃ e J0, x = y ∧ W2.Entry.join p a b = some e ∧ W2.Ctx.join p A B = some J0 ∧ J = (x, e) :: J0 := by
  by_cases hxy : x = y
  · subst hxy
    cases he : W2.Entry.join p a b with
    | none => simp [W2.Ctx.join, he] at h
    | some e =>
      cases hJ0 : W2.Ctx.join p A B with
      | none => simp [W2.Ctx.join, he, hJ0] at h
      | some J0 =>
        simp only [W2.Ctx.join, beq_self_eq_true, ↓reduceIte, he, hJ0, Option.some.injEq] at h
        exact ⟨e, J0, rfl, rfl, rfl, h.symm⟩
  · simp [W2.Ctx.join, hxy] at h

theorem wj_T_ctxJoin {R : W2.Ctx} : ∀ {A B J A' B' J' : W2.Ctx}, W2.Ctx.join p A B = some J →
    W2.Ctx.join p A' B' = some J' → KW.Soundness.Ctx.Pw (WjT R) A' A →
    KW.Soundness.Ctx.Pw (WjT R) B' B → KW.Soundness.Ctx.Pw (WjT R) J' J
  | [], [], J, [], [], J', h, h', _, _ => by
    simp only [W2.Ctx.join, Option.some.injEq] at h h'; subst h h'; trivial
  | (x, a) :: A, (y, b) :: B, J, (x', a') :: A', (y', b') :: B', J', h, h', ⟨hx, ha, hA⟩,
      ⟨_, hb, hB⟩ => by
    obtain ⟨e, J0, rfl, he, hJ0, rfl⟩ := wj_join_cons h
    obtain ⟨e', J0', rfl, he', hJ0', rfl⟩ := wj_join_cons h'
    exact ⟨hx, wj_T_entJoin he he' ha hb, wj_T_ctxJoin hJ0 hJ0' hA hB⟩
  | [], _ :: _, _, _, _, _, h, _, _, _ | _ :: _, [], _, _, _, _, h, _, _, _ => by
    simp [W2.Ctx.join] at h
  | [], [], _, _ :: _, _, _, _, _, hA, _ => absurd hA id
  | [], [], _, [], _ :: _, _, _, _, _, hB => absurd hB id
  | _ :: _, _ :: _, _, [], _, _, _, _, hA, _ => absurd hA id
  | _ :: _, _ :: _, _, _ :: _, [], _, _, _, _, hB => absurd hB id

theorem wj_T_pruneF (R : W2.Ctx) : ∀ K : W2.Ctx,
    KW.Soundness.Ctx.Pw (WjT R) (K.map (pruneF R)) K
  | [] => trivial
  | (y, e) :: K => by
    cases e with
    | ref r =>
      rw [List.map_cons]
      by_cases hk : wjK R r = true
      · have he : pruneF R (y, .ref r) = (y, .ref r.kill) := by
          simp only [wjK] at hk; simp only [pruneF, hk, ↓reduceIte]
        rw [he]
        exact ⟨rfl, .inr ⟨r, r.kill, rfl, rfl, hk, rfl, rfl, rfl, by simp [W2.RefE.kill]⟩,
          wj_T_pruneF R K⟩
      · have he : pruneF R (y, .ref r) = (y, .ref r) := by
          simp only [wjK] at hk; simp [pruneF, hk]
        rw [he]
        exact ⟨rfl, .inl ⟨rfl, fun r' h => by cases h; simpa using hk⟩, wj_T_pruneF R K⟩
    | _ => exact ⟨rfl, .inl ⟨rfl, fun r h => nomatch h⟩, wj_T_pruneF R K⟩

theorem wj_T_joinAll {R : W2.Ctx} : ∀ {A A' J J' : W2.Ctx} {Ls : List W2.Ctx},
    W2.joinAll p A Ls = some J → W2.joinAll p A' (Ls.map (·.map (pruneF R))) = some J' →
    KW.Soundness.Ctx.Pw (WjT R) A' A → KW.Soundness.Ctx.Pw (WjT R) J' J
  | A, A', J, J', [], h, h', hA => by
    simp only [W2.joinAll, List.map_nil, Option.some.injEq] at h h'; subst h h'; exact hA
  | A, A', J, J', L :: Ls, h, h', hA => by
    simp only [W2.joinAll, List.map_cons] at h h'
    cases hj : W2.Ctx.join p A L with
    | none => simp [hj] at h
    | some J1 =>
      cases hj' : W2.Ctx.join p A' (L.map (pruneF R)) with
      | none => simp [hj'] at h'
      | some J1' =>
        rw [hj] at h; rw [hj'] at h'
        exact wj_T_joinAll h h' (wj_T_ctxJoin hj hj' hA (wj_T_pruneF R L))

/-- An entry with no more borrowed than another's, of the same kind. -/
def WjSub (a b : W2.Entry) : Prop :=
  b = a ∨ ∃ ra rb, a = .ref ra ∧ b = .ref rb ∧ rb.ty = ra.ty ∧ rb.mu = ra.mu ∧ rb.held = ra.held ∧
    ∀ o ∈ rb.os, o ∈ ra.os

theorem wj_T_sub {R : W2.Ctx} : ∀ {J' J : W2.Ctx}, KW.Soundness.Ctx.Pw (WjT R) J' J →
    KW.Soundness.Ctx.Pw WjSub J' (J.map (pruneF R))
  | [], [], _ => trivial
  | (x', e') :: J', (x, e) :: J, ⟨hx, hT, hJ⟩ => by
    rcases hT with ⟨rfl, hk⟩ | ⟨r, r', rfl, rfl, hk, h1, h2, h3, h4⟩
    · cases e' with
      | ref r =>
        have hk' := hk r rfl
        have he : pruneF R (x, .ref r) = (x, .ref r) := by
          simp only [wjK] at hk'; simp [pruneF, hk']
        rw [List.map_cons, he]; exact ⟨hx, .inl rfl, wj_T_sub hJ⟩
      | _ => exact ⟨hx, .inl rfl, wj_T_sub hJ⟩
    · have he : pruneF R (x, .ref r) = (x, .ref r.kill) := by
        simp only [wjK] at hk; simp only [pruneF, hk, ↓reduceIte]
      rw [List.map_cons, he]
      refine ⟨hx, .inr ⟨r', r.kill, rfl, rfl, h1.symm, h2.symm, h3.symm, fun o ho => ?_⟩, wj_T_sub hJ⟩
      simp only [W2.RefE.kill, List.mem_singleton] at ho; subst ho; exact h4
  | [], _ :: _, h | _ :: _, [], h => absurd h id

theorem wj_pw_names {R : W2.Entry → W2.Entry → Prop} : ∀ {Γ Δ : W2.Ctx}, KW.Soundness.Ctx.Pw R Γ Δ →
    Δ.map (·.1) = Γ.map (·.1)
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, ⟨h1, _, h3⟩ => by simp [h1, wj_pw_names h3]
  | [], _ :: _, h | _ :: _, [], h => absurd h id

/-- The relation of a context whose borrows hold no more (`WjSub`). -/
theorem CorrN.ofSub {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat} {cm : Int}
    {bs : List (String × Binding)} {A : W2.Ctx} {mk : List Bool} (h : CorrN p s f G X ν cm bs A mk) :
    ∀ {B : W2.Ctx}, KW.Soundness.Ctx.Pw WjSub A B → CorrN p s f G X ν cm bs B mk := by
  induction h with
  | nil => intro B hB; cases B with
    | nil => exact .nil _
    | cons => exact absurd hB id
  | loc h1 h2 h3 h4 h5 _ ih =>
    intro B hB
    rcases B with _ | ⟨⟨y, b⟩, B'⟩
    · exact absurd hB id
    obtain ⟨rfl, hs, hB'⟩ := hB
    rcases hs with rfl | ⟨ra, rb, h, -⟩
    · exact .loc h1 h2 h3 h4 h5 (ih hB')
    · cases h
  | masked h1 h2 _ ih =>
    intro B hB
    rcases B with _ | ⟨⟨y, b⟩, B'⟩
    · exact absurd hB id
    obtain ⟨rfl, hs, hB'⟩ := hB
    rcases hs with rfl | ⟨ra, rb, h, -⟩
    · exact .masked h1 h2 (ih hB')
    · cases h
  | held h1 h2 h3 _ ih =>
    intro B hB
    rcases B with _ | ⟨⟨y, b⟩, B'⟩
    · exact absurd hB id
    obtain ⟨rfl, hs, hB'⟩ := hB
    rcases hs with rfl | ⟨ra, rb, h, -⟩
    · exact .held h1 h2 h3 (ih hB')
    · cases h
  | cap h1 h2 h3 _ ih =>
    intro B hB
    rcases B with _ | ⟨⟨y, b⟩, B'⟩
    · exact absurd hB id
    obtain ⟨rfl, hs, hB'⟩ := hB
    rcases hs with rfl | ⟨ra, rb, h, -⟩
    · exact .cap h1 h2 h3 (ih hB')
    · cases h
  | inst h1 h2 h3 h4 h5 h6 _ ih =>
    intro B hB
    rcases B with _ | ⟨⟨y, b⟩, B'⟩
    · exact absurd hB id
    obtain ⟨rfl, hs, hB'⟩ := hB
    rcases hs with rfl | ⟨ra, rb, h, -⟩
    · exact .inst h1 h2 h3 h4 (instReach_names (wj_pw_names hB') h5) (h6.names (wj_pw_names hB'))
        (ih hB')
    · cases h
  | self h1 h2 _ ih =>
    intro B hB
    rcases B with _ | ⟨⟨y, b⟩, B'⟩
    · exact absurd hB id
    obtain ⟨rfl, hs, hB'⟩ := hB
    rcases hs with rfl | ⟨ra, rb, h, -⟩
    · exact .self h1 h2 (ih hB')
    · cases h
  | selfS h1 h2 h3 _ ih =>
    intro B hB
    rcases B with _ | ⟨⟨y, b⟩, B'⟩
    · exact absurd hB id
    obtain ⟨rfl, hs, hB'⟩ := hB
    rcases hs with rfl | ⟨ra, rb, h, -⟩
    · exact .selfS h1 h2 h3 (ih hB')
    · cases h
  | @ref _ x id r b0 _ _ _ h1 h2 h3 h4 _ ih =>
    intro B hB
    rcases B with _ | ⟨⟨y, b⟩, B'⟩
    · exact absurd hB _root_.id
    obtain ⟨rfl, hs, hB'⟩ := hB
    rcases hs with rfl | ⟨ra, rb, hra, rfl, ht, hm, hh, hos⟩
    · exact .ref h1 h2 h3 h4 (ih hB')
    · cases hra
      exact .ref (r := rb) (wj_refLocM h1 ht hm) h2
        ⟨fun n hn => h3.1 n (hos n hn), by rw [hh]; exact h3.2⟩
        (h4.sub hos) (ih hB')

/-- `CorrN.pruneMap` with the level of each killed borrow: a killed borrow is exempt (`hK`, given
its entry and its local), a kept one names only levels below `R`'s length. -/
theorem CorrN.pruneAt {s : St} {f : Flow} {G X X' : Nat → Prop} {ν ν' : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {R : W2.Ctx}
    (h : CorrN p s f G X ν cm bs Γ mk) (hns : ∀ b ∈ bs, b.1 ≠ "self")
    (hag : ∀ n < R.length, ν' n = ν n) (hX : ∀ j, X j → X' j)
    (hK : ∀ m r j, Γ.ent m = some (.ref r) → nuOf bs Γ m = some j → wjK R r = true → X' j) :
    CorrN p s f G X' ν' cm bs (Γ.map (pruneF R)) mk := by
  induction h with
  | nil => exact .nil _
  | @loc _ x _ _ _ bs' Γ' _ h1 h2 h3 h4 h5 _ ih =>
    have hy : x ≠ "self" := hns _ List.mem_cons_self
    exact .loc h1 h2 h3 h4 h5 (ih (fun b hb => hns b (List.mem_cons_of_mem _ hb))
      fun m r j hm hj => hK m r j (by rw [ent_cons_lt (ent_lt hm)]; exact hm)
        (by rw [nuOf_cons_lt hy (ent_lt hm)]; exact hj))
  | @masked _ x _ _ bs' Γ' _ h1 h2 _ ih =>
    have hy : x ≠ "self" := hns _ List.mem_cons_self
    exact .masked h1 h2 (ih (fun b hb => hns b (List.mem_cons_of_mem _ hb))
      fun m r j hm hj => hK m r j (by rw [ent_cons_lt (ent_lt hm)]; exact hm)
        (by rw [nuOf_cons_lt hy (ent_lt hm)]; exact hj))
  | @held _ x _ _ bs' Γ' _ h1 h2 h3 _ ih =>
    have hy : x ≠ "self" := hns _ List.mem_cons_self
    exact .held h1 h2 h3 (ih (fun b hb => hns b (List.mem_cons_of_mem _ hb))
      fun m r j hm hj => hK m r j (by rw [ent_cons_lt (ent_lt hm)]; exact hm)
        (by rw [nuOf_cons_lt hy (ent_lt hm)]; exact hj))
  | @cap _ _ x _ _ bs' Γ' _ h1 h2 h3 _ ih =>
    have hy : x ≠ "self" := hns _ List.mem_cons_self
    exact .cap h1 h2 h3 (ih (fun b hb => hns b (List.mem_cons_of_mem _ hb))
      fun m r j hm hj => hK m r j (by rw [ent_cons_lt (ent_lt hm)]; exact hm)
        (by rw [nuOf_cons_lt hy (ent_lt hm)]; exact hj))
  | @inst _ _ x _ _ bs' Γ' _ h1 h2 h3 h4 h5 h6 _ ih =>
    have hy : x ≠ "self" := hns _ List.mem_cons_self
    have hnm : (Γ'.map (pruneF R)).map (·.1) = Γ'.map (·.1) := by
      rw [List.map_map]; exact List.map_congr_left fun ye _ => pruneF_fst R ye
    exact .inst h1 h2 h3 h4 (instReach_names hnm h5) (h6.names hnm)
      (ih (fun b hb => hns b (List.mem_cons_of_mem _ hb))
        fun m r j hm hj => hK m r j (by rw [ent_cons_lt (ent_lt hm)]; exact hm)
          (by rw [nuOf_cons_lt hy (ent_lt hm)]; exact hj))
  | @self _ _ bs' Γ' _ h1 h2 _ ih =>
    exact .self h1 h2 (ih hns fun m r j hm hj => hK m r j (by rw [ent_cons_lt (ent_lt hm)]; exact hm)
      (by rw [nuOf_self_lt (ent_lt hm)]; exact hj))
  | @selfS _ _ _ _ bs' Γ' _ h1 h2 h3 _ ih =>
    exact .selfS h1 h2 h3 (ih hns fun m r j hm hj => hK m r j (by rw [ent_cons_lt (ent_lt hm)]; exact hm)
      (by rw [nuOf_self_lt (ent_lt hm)]; exact hj))
  | @ref _ x id r b bs' Γ' _ h1 h2 h3 h4 _ ih =>
    have hy : x ≠ "self" := hns _ List.mem_cons_self
    have ih' := ih (fun b hb => hns b (List.mem_cons_of_mem _ hb))
      fun m r' j hm hj => hK m r' j (by rw [ent_cons_lt (ent_lt hm)]; exact hm)
        (by rw [nuOf_cons_lt hy (ent_lt hm)]; exact hj)
    by_cases hk : wjK R r = true
    · have he : pruneF R (x, .ref r) = (x, .ref r.kill) := by
        have hk' := hk; simp only [wjK] at hk'; simp only [pruneF, hk', ↓reduceIte]
      rw [List.map_cons, he]
      exact .ref (r := r.kill) h1 h2
        ⟨fun n hn => by simp only [W2.RefE.kill, List.mem_singleton] at hn; subst hn; trivial,
          h3.2⟩
        (PhiRef.kill r fun _ => hK Γ'.length r id (ent_cons_top _ _) (nuOf_top hy) hk) ih'
    · have he : pruneF R (x, .ref r) = (x, .ref r) := by
        have hk' := hk; simp only [wjK] at hk'; simp [pruneF, hk']
      rw [List.map_cons, he]
      have hrf : R.reachesFrom R.length r.os = false := by
        cases hh : R.reachesFrom R.length r.os
        · rfl
        · exact absurd (by simp [wjK, hh, h3.2]) hk
      have hos := W2.Ctx.osFrom_eq_false.1 (W2.Ctx.osFrom_of_reachesFrom hrf)
      exact .ref h1 h2 h3 ⟨h4.1, h4.2.1, fun n hn =>
        let ⟨j, hj, ho⟩ := h4.2.2.1 n hn
        ⟨j, by rw [hag n (by rcases hn with hn | hn <;> exact hos _ hn n rfl)]; exact hj, ho⟩,
        fun hb hs => hX id (h4.2.2.2.1 hb hs), h4.2.2.2.2⟩ ih'

/-- Pruning kills borrows only. -/
theorem wj_gle_pruneF (R : W2.Ctx) : ∀ K : W2.Ctx, KW.Soundness.Ctx.GLe p (K.map (pruneF R)) K
  | [] => trivial
  | (y, e) :: K => by
    cases e with
    | ref r =>
      rw [List.map_cons]
      by_cases hk : (R.reachesFrom R.length r.os && !r.held) = true
      · rw [show pruneF R (y, .ref r) = (y, .ref r.kill) by simp only [pruneF, hk, ↓reduceIte]]
        exact ⟨rfl, ⟨rfl, rfl, rfl⟩, wj_gle_pruneF R K⟩
      · rw [show pruneF R (y, .ref r) = (y, .ref r) by simp [pruneF, hk]]
        exact ⟨rfl, ⟨rfl, rfl, rfl⟩, wj_gle_pruneF R K⟩
    | _ => exact ⟨rfl, KW.Soundness.Entry.GLe.refl _, wj_gle_pruneF R K⟩

theorem wj_join_len : ∀ {A B J : W2.Ctx}, W2.Ctx.join p A B = some J →
    J.length = A.length ∧ J.length = B.length
  | [], [], J, h => by simp only [W2.Ctx.join, Option.some.injEq] at h; subst h; simp
  | (x, a) :: A, (y, b) :: B, J, h => by
    obtain ⟨e, J0, -, -, hJ0, rfl⟩ := wj_join_cons h
    have := wj_join_len hJ0
    simp only [List.length_cons]; omega
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [W2.Ctx.join] at h

/-- A borrow of a join holds what a borrow of one of its parts holds at its level. -/
theorem wj_join_ent : ∀ {A B J : W2.Ctx}, W2.Ctx.join p A B = some J → ∀ {m : Nat} {rj : W2.RefE},
    J.ent m = some (.ref rj) → ∀ o ∈ rj.os,
      (∃ ra, A.ent m = some (.ref ra) ∧ o ∈ ra.os) ∨ ∃ rb, B.ent m = some (.ref rb) ∧ o ∈ rb.os
  | [], [], J, h, m, rj, hm => by
    simp only [W2.Ctx.join, Option.some.injEq] at h; subst h; simp [W2.Ctx.ent] at hm
  | (x, a) :: A, (y, b) :: B, J, h, m, rj, hm => by
    obtain ⟨e, J0, -, he, hJ0, rfl⟩ := wj_join_cons h
    obtain ⟨hl1, hl2⟩ := wj_join_len hJ0
    intro o ho
    rcases Nat.lt_or_ge m J0.length with hlt | hge
    · rw [ent_cons_lt hlt] at hm
      rcases wj_join_ent hJ0 hm o ho with ⟨ra, h1, h2⟩ | ⟨rb, h1, h2⟩
      · exact .inl ⟨ra, by rw [ent_cons_lt (by omega)]; exact h1, h2⟩
      · exact .inr ⟨rb, by rw [ent_cons_lt (by omega)]; exact h1, h2⟩
    · have := ent_lt hm
      simp only [List.length_cons] at this
      obtain rfl : m = J0.length := by omega
      rw [ent_cons_top] at hm
      cases hm
      obtain ⟨ra, rb, rfl, rfl, hab⟩ := join_ref he
      rcases hab o ho with h1 | h1
      · exact .inl ⟨ra, by rw [hl1, ent_cons_top], h1⟩
      · exact .inr ⟨rb, by rw [hl2, ent_cons_top], h1⟩
  | [], _ :: _, _, h, _, _, _ | _ :: _, [], _, h, _, _, _ => by simp [W2.Ctx.join] at h

theorem wj_joinAll_ent : ∀ {A J : W2.Ctx} {Ls : List W2.Ctx}, W2.joinAll p A Ls = some J →
    ∀ {m : Nat} {rj : W2.RefE}, J.ent m = some (.ref rj) → ∀ o ∈ rj.os,
      ∃ K ∈ A :: Ls, ∃ rK, K.ent m = some (.ref rK) ∧ o ∈ rK.os
  | A, J, [], h, m, rj, hm, o, ho => by
    simp only [W2.joinAll, Option.some.injEq] at h; subst h
    exact ⟨A, List.mem_cons_self, rj, hm, ho⟩
  | A, J, L :: Ls, h, m, rj, hm, o, ho => by
    simp only [W2.joinAll] at h
    cases hj : W2.Ctx.join p A L with
    | none => simp [hj] at h
    | some J1 =>
      rw [hj] at h
      obtain ⟨K, hK, rK, h1, h2⟩ := wj_joinAll_ent h hm o ho
      rcases List.mem_cons.mp hK with rfl | hK
      · rcases wj_join_ent hj h1 o h2 with ⟨ra, h3, h4⟩ | ⟨rb, h3, h4⟩
        · exact ⟨A, List.mem_cons_self, ra, h3, h4⟩
        · exact ⟨L, List.mem_cons_of_mem _ List.mem_cons_self, rb, h3, h4⟩
      · exact ⟨K, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hK), rK, h1, h2⟩

theorem wj_joinAll_gle {Γ0 : W2.Ctx} : ∀ {J Ja : W2.Ctx} {Ls : List W2.Ctx}, W2.joinAll p J Ls = some Ja →
    Soundness.Ctx.GLe p J Γ0 → Soundness.Ctx.GLe p Ja Γ0
  | J, Ja, [], h, hg => by simp only [W2.joinAll, Option.some.injEq] at h; subst h; exact hg
  | J, Ja, L :: Ls, h, hg => by
    simp only [W2.joinAll] at h
    cases hj : W2.Ctx.join p J L with
    | none => simp [hj] at h
    | some J1 =>
      rw [hj] at h
      exact wj_joinAll_gle h ((Soundness.Ctx.GLe.join hj).trans hg)

/-- Joins of relations at one flow and level map. -/
theorem wj_joinAllN {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat} {cm : Int}
    {bs : List (String × Binding)} {mk : List Bool} (hnm : NoMdFields p) (Γ0 : W2.Ctx) :
    ∀ (Ls : List W2.Ctx) (J : W2.Ctx), CorrN p s f G X ν cm bs J mk →
      (∀ L ∈ Ls, CorrN p s f G X ν cm bs L mk) → Soundness.Ctx.GLe p J Γ0 →
      (∀ L ∈ Ls, Soundness.Ctx.GLe p L Γ0) →
      ∃ Ja, W2.joinAll p J Ls = some Ja ∧ CorrN p s f G X ν cm bs Ja mk
  | [], J, hJ, _, _, _ => ⟨J, rfl, hJ⟩
  | L :: Ls, J, hJ, hL, hg, hgL => by
    obtain ⟨J1, hJ1, hc1⟩ := seq_corrN_join (p := p) (s := s) (f1 := f) (f2 := f) (j := f) (G := G)
      (X := X) (ν := ν) (fun _ _ _ _ => rfl) (fun id => (Bool.and_self _).symm)
      (fun _ _ h => h.elim id id) hnm J L Γ0 bs mk cm cm hJ (hL L List.mem_cons_self) hg
      (hgL L List.mem_cons_self)
    rw [Int.max_self] at hc1
    obtain ⟨Ja, hJa, hca⟩ := wj_joinAllN hnm Γ0 Ls J1 hc1 (fun L' h => hL L' (List.mem_cons_of_mem _ h))
      ((Soundness.Ctx.GLe.join hJ1).trans hg) (fun L' h => hgL L' (List.mem_cons_of_mem _ h))
    exact ⟨Ja, by simp only [W2.joinAll, hJ1, hJa], hca⟩

/-- A dead holder from a dead `let` local among its origins (the one place `DeadH`'s shape is
read here). -/
theorem wj_mkDeadH {s : St} {f : Flow} {id j : Nat} (hj : j ∈ f.orig id) (hne : j ≠ id)
    (hlt : j < s.ctx.locals.size) (_hnb : j ∉ locIds (binds s.ctx))
    (_hk : (s.ctx.locals.getD j default).kind = .var) (hd : DeadF p s f j = true) : DeadH p s f id :=
  ⟨j, hj, hne, hlt, _hnb, _hk, hd⟩

/-- A holder the prune over the join kills, naming a level above the part's length directly, is a
dead holder: the part names it through its level map as a `let` local above `t` (`RecDead`), among
the holder's origins (`PhiRef`), dead on `f`. -/
theorem wj_deadH {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat} {cm t : Int}
    {bs : List (String × Binding)} {K : W2.Ctx} {mk : List Bool} (hns : ∀ b ∈ bs, b.1 ≠ "self")
    (hc : CorrN p s f G X ν cm bs K mk) (hR : RecDead p s f t bs K ν)
    (hbind : ∀ j ∈ locIds bs, lvlOf s j ≤ t) (hbS : ∀ j ∈ locIds (binds s.ctx), lvlOf s j ≤ t)
    {m : Nat} {r : W2.RefE} {id : Nat} (he : K.ent m = some (.ref r)) (hid : nuOf bs K m = some id)
    {x : W2.Node} {n : Nat} (hx : x ∈ r.os) (hn : x.lvl = some n) (hN : K.length ≤ n) :
    DeadH p s f id := by
  obtain ⟨j', b, hj', hrok, hφ⟩ := hc.entRef hns he
  rw [hid] at hj'
  cases hj'
  have hloc := hrok.1 x hx
  have hL : LvIn n r.os := by
    cases x with
    | loc k => simp only [W2.Node.lvl, Option.some.injEq] at hn; subst hn; exact .inl hx
    | variant k g =>
      cases g with
      | none => simp only [W2.Node.lvl, Option.some.injEq] at hn; subst hn; exact .inr hx
      | some _ => simp [LocNode] at hloc
    | _ => simp_all [LocNode, W2.Node.lvl]
  obtain ⟨k, hk, hko⟩ := hφ.2.2.1 n hL
  obtain ⟨hks, hkt, hkv⟩ := hR.1 n k hN hk
  have hlid := hbind id (seq_nuOf_locIds hid)
  obtain ⟨-, hkd⟩ := hR.2 m r he id hid hlid n hL k hk hkt
  exact wj_mkDeadH hko (fun e => by subst e; omega) hks (fun hm => by have := hbS k hm; omega) hkv hkd

/-- What a borrow of a part reaches in the join through outer borrows stays below `N` when no
part names a level its body assigns (`hN`), the parts' borrows at the levels it does not assign
only shrink from the start's (`hU`), and the start's borrows name only levels below `N` it does not
assign (`hΓ0`): a borrow the prune over the join kills names a level at or above `N` directly. -/
theorem wj_hdir {Γ0 A Γj : W2.Ctx} {Ls : List W2.Ctx} {N : Nat} (Asg : Nat → Prop)
    (hj : W2.joinAll p A Ls = some Γj)
    (hU : ∀ K ∈ A :: Ls, ∀ k < N, ¬ Asg k → ∀ r', K.ent k = some (.ref r') → ∀ x ∈ r'.os,
      x = .stale ∨ ∃ r0, Γ0.ent k = some (.ref r0) ∧ x ∈ r0.os)
    (hN : ∀ K ∈ A :: Ls, ∀ k, Asg k → ∀ m r, K.ent m = some (.ref r) → ¬ LvIn k r.os)
    (hΓ0 : ∀ k r0, Γ0.ent k = some (.ref r0) → ∀ x ∈ r0.os,
      (∀ n, x.lvl = some n → n < N) ∧ ∀ k', x = .loc k' → ¬ Asg k') :
    ∀ K ∈ A :: Ls, ∀ m r, K.ent m = some (.ref r) → Γj.reachesFrom N r.os = true →
      ∃ x ∈ r.os, ∃ n, x.lvl = some n ∧ N ≤ n := by
  intro K hK m r he hr
  refine Classical.byContradiction fun hno => ?_
  have hno' : ∀ x ∈ r.os, ∀ n, x.lvl = some n → n < N := fun x hx n hn =>
    Nat.lt_of_not_le fun hge => hno ⟨x, hx, n, hn, hge⟩
  let Q : W2.Node → Prop := fun o => (∀ n, o.lvl = some n → n < N) ∧ ∀ k, o = .loc k → ¬ Asg k
  have hbase : ∀ o ∈ r.os, Q o := fun o ho =>
    ⟨fun n hn => hno' o ho n hn, fun k hk h => hN K hK k h m r he (.inl (by rw [← hk]; exact ho))⟩
  have hstep : ∀ m' r', Q (.loc m') → Γj.ent m' = some (.ref r') → ∀ o ∈ r'.os, Q o := by
    intro m' r' hm he' o ho
    obtain ⟨K', hK', rK, heK, hoK⟩ := wj_joinAll_ent hj he' o ho
    rcases hU K' hK' m' (hm.1 m' rfl) (hm.2 m' rfl) rK heK o hoK with rfl | ⟨r0, h0, ho0⟩
    · exact ⟨fun n hn => by simp [W2.Node.lvl] at hn, fun k hk => by cases hk⟩
    · exact hΓ0 m' r0 h0 o ho0
  unfold W2.Ctx.reachesFrom at hr
  obtain ⟨o, ho, hl⟩ := List.any_eq_true.mp hr
  have hq := KW.Soundness.Ctx.reachF_ind (Γ := Γj) Q hstep Γj.length r.os hbase o ho
  cases hlv : o.lvl with
  | none => simp [hlv] at hl
  | some n => have := hq.1 n hlv; simp [hlv] at hl; omega

/-! ### The join exists: the parts with every borrow killed join as the parts do -/

/-- Every borrow killed. -/
def wjKE : W2.Entry → W2.Entry
  | .ref r => .ref r.kill
  | e => e

def wjKM (ye : String × W2.Entry) : String × W2.Entry := (ye.1, wjKE ye.2)

theorem wjKE_nonref {e : W2.Entry} (h : ∀ r, e ≠ .ref r) : wjKE e = e := by
  cases e <;> first | rfl | exact absurd rfl (h _)

theorem wj_kill_entJoin (a b : W2.Entry) :
    W2.Entry.join p (wjKE a) (wjKE b) = (W2.Entry.join p a b).map wjKE := by
  by_cases ha : ∃ ra, a = .ref ra
  · obtain ⟨ra, rfl⟩ := ha
    cases b with
    | ref rb =>
      simp only [wjKE, W2.Entry.join]
      by_cases hc : ra.ty = rb.ty ∧ ra.mu = rb.mu ∧ ra.held = rb.held
      · rw [if_pos (by simpa [W2.RefE.kill] using hc), if_pos hc]
        have he : ([W2.Node.stale] ++ [W2.Node.stale]).eraseDups = [W2.Node.stale] := by decide
        simp only [W2.RefE.kill, Option.map_some, wjKE, he]
      · rw [if_neg (by simpa [W2.RefE.kill] using hc), if_neg hc]; rfl
    | _ => simp [wjKE, W2.Entry.join]
  · have hna : ∀ r, a ≠ .ref r := fun r e => ha ⟨r, e⟩
    rw [wjKE_nonref hna]
    by_cases hb : ∃ rb, b = .ref rb
    · obtain ⟨rb, rfl⟩ := hb
      cases a <;> simp_all [wjKE, W2.Entry.join]
    · rw [wjKE_nonref fun r e => hb ⟨r, e⟩]
      cases hj : W2.Entry.join p a b with
      | none => rfl
      | some e =>
        have hne : ∀ r, e ≠ .ref r := fun r her => by
          subst her; obtain ⟨ra, -, h1, -⟩ := join_ref hj; exact hna ra h1
        simp [wjKE_nonref hne]

theorem wj_kill_ctxJoin : ∀ (A B : W2.Ctx),
    W2.Ctx.join p (A.map wjKM) (B.map wjKM) = (W2.Ctx.join p A B).map (·.map wjKM)
  | [], [] => rfl
  | (x, a) :: A, (y, b) :: B => by
    simp only [List.map_cons, wjKM, W2.Ctx.join]
    split
    · rw [wj_kill_entJoin a b]
      have ih := wj_kill_ctxJoin A B
      rw [ih]
      cases W2.Entry.join p a b <;> cases W2.Ctx.join p A B <;> rfl
    · rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

theorem wj_kill_joinAll : ∀ (A : W2.Ctx) (Ls : List W2.Ctx),
    W2.joinAll p (A.map wjKM) (Ls.map (·.map wjKM)) = (W2.joinAll p A Ls).map (·.map wjKM)
  | A, [] => rfl
  | A, L :: Ls => by
    simp only [List.map_cons, W2.joinAll, wj_kill_ctxJoin]
    cases W2.Ctx.join p A L with
    | none => rfl
    | some J => exact wj_kill_joinAll J Ls

/-- Killing every borrow keeps a relation, every killed holder exempt. -/
theorem CorrN.killAll {s : St} {f : Flow} {G X : Nat → Prop} {ν ν' : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) : CorrN p s f G (fun _ => True) ν' cm bs (Γ.map wjKM) mk := by
  induction h with
  | nil => exact .nil _
  | loc h1 h2 h3 h4 h5 _ ih => exact .loc h1 h2 h3 h4 h5 ih
  | masked h1 h2 _ ih => exact .masked h1 h2 ih
  | held h1 h2 h3 _ ih => exact .held h1 h2 h3 ih
  | cap h1 h2 h3 _ ih => exact .cap h1 h2 h3 ih
  | inst h1 h2 h3 h4 h5 h6 _ ih =>
    exact .inst h1 h2 h3 h4 (instReach_names (by rw [List.map_map]; rfl) h5)
      (h6.names (by rw [List.map_map]; rfl)) ih
  | self h1 h2 _ ih => exact .self h1 h2 ih
  | selfS h1 h2 h3 _ ih => exact .selfS h1 h2 h3 ih
  | @ref _ x id r b _ _ _ h1 h2 h3 h4 _ ih =>
    exact .ref (r := r.kill) h1 h2
      ⟨fun n hn => by simp only [W2.RefE.kill, List.mem_singleton] at hn; subst hn; trivial,
        h3.2⟩
      (PhiRef.kill r fun _ => trivial) ih

theorem wj_gle_kill : ∀ K : W2.Ctx, KW.Soundness.Ctx.GLe p (K.map wjKM) K
  | [] => trivial
  | (y, e) :: K => by
    cases e with
    | ref r => exact ⟨rfl, ⟨rfl, rfl, rfl⟩, wj_gle_kill K⟩
    | _ => exact ⟨rfl, KW.Soundness.Entry.GLe.refl _, wj_gle_kill K⟩

/-- Parts related on one flow (each at its own level map) refining one context join. -/
theorem wj_join_exists {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {mk : List Bool} {Γ0 A : W2.Ctx} {Ls : List W2.Ctx} (hnm : NoMdFields p)
    (hg : ∀ K ∈ A :: Ls, Soundness.Ctx.GLe p K Γ0)
    (hC : ∀ K ∈ A :: Ls, ∃ (X : Nat → Prop) (ν : Nat → Option Nat), CorrN p s f G X ν cm bs K mk) :
    ∃ Γj, W2.joinAll p A Ls = some Γj := by
  have hk : ∀ K ∈ A :: Ls, CorrN p s f G (fun _ => True) (nuOf bs Γ0) cm bs (K.map wjKM) mk :=
    fun K hK => let ⟨_, _, h⟩ := hC K hK; h.killAll
  obtain ⟨J', hJ', -⟩ := wj_joinAllN hnm Γ0 (Ls.map (·.map wjKM)) (A.map wjKM) (hk A List.mem_cons_self)
    (fun L hL => by
      obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hL
      exact hk K (List.mem_cons_of_mem _ hK))
    ((wj_gle_kill A).trans (hg A List.mem_cons_self))
    (fun L hL => by
      obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hL
      exact (wj_gle_kill K).trans (hg K (List.mem_cons_of_mem _ hK)))
  rw [wj_kill_joinAll] at hJ'
  cases hj : W2.joinAll p A Ls with
  | none => rw [hj] at hJ'; cases hJ'
  | some J => exact ⟨J, rfl⟩

/-- A relation at the alignment's level map exempts its part as a record (nothing popped). -/
theorem RecDead.of_nuOf {s : St} {F : Flow} {t : Int} {bs : List (String × Binding)} {K : W2.Ctx}
    (hbind : ∀ j ∈ locIds bs, lvlOf s j ≤ t) : RecDead p s F t bs K (nuOf bs K) :=
  ⟨fun _ _ hn hj => absurd (nuOf_lt hj) (by omega),
    fun _ _ _ _ _ _ _ _ j hj hjt => absurd (hbind j (seq_nuOf_locIds hj)) (by omega)⟩

/-- **The `with`'s pruned join** (G2 (c)): parts related at their own level maps (agreeing with the
alignment below their length), each exempting the holders of what it names above `t` (`RecDead`,
dead on `f`), joined, then pruned: the pruned join is related at the alignment's level map, the
holders the prune killed exempt as dead holders. A borrow the prune kills names a level above the
join directly (`hdir`: what it reaches through outer borrows stays below, `ReachDirect`). -/
theorem wj_pruneJoin {s : St} {f : Flow} {G : Nat → Prop} {cm t : Int} {bs : List (String × Binding)}
    {mk : List Bool} {Γ0 A Γj : W2.Ctx} {Ls : List W2.Ctx} (hnm : NoMdFields p) (hns : ∀ b ∈ bs, b.1 ≠ "self")
    (hbind : ∀ j ∈ locIds bs, lvlOf s j ≤ t) (hbS : ∀ j ∈ locIds (binds s.ctx), lvlOf s j ≤ t)
    (hj : W2.joinAll p A Ls = some Γj) (hg : ∀ K ∈ A :: Ls, Soundness.Ctx.GLe p K Γ0)
    (hC : ∀ K ∈ A :: Ls, ∃ ν, (∀ n < K.length, ν n = nuOf bs K n) ∧
      CorrN p s f G (DeadH p s f) ν cm bs K mk ∧ RecDead p s f t bs K ν)
    (hdir : ∀ K ∈ A :: Ls, ∀ m r, K.ent m = some (.ref r) → Γj.reachesFrom Γj.length r.os = true →
      ∃ x ∈ r.os, ∃ n, x.lvl = some n ∧ Γj.length ≤ n) :
    CorrN p s f G (DeadH p s f) (nuOf bs Γj.prune) cm bs Γj.prune mk := by
  have hgj : Soundness.Ctx.GLe p Γj Γ0 := wj_joinAll_gle hj (hg A List.mem_cons_self)
  have hlen : ∀ K ∈ A :: Ls, K.length = Γj.length := fun K hK =>
    (hg K hK).length.trans hgj.length.symm
  have hnu : ∀ K ∈ A :: Ls, nuOf bs K = nuOf bs Γj := fun K hK =>
    nuOf_names bs ((Soundness.Ctx.GLe.names (hg K hK)).trans (Soundness.Ctx.GLe.names hgj).symm)
  have hP : ∀ K ∈ A :: Ls, CorrN p s f G (DeadH p s f) (nuOf bs Γj) cm bs (K.map (pruneF Γj)) mk := by
    intro K hK
    obtain ⟨ν, hag, hc, hR⟩ := hC K hK
    refine CorrN.pruneAt hc hns (fun n hn => ?_) (fun _ h => h) fun m r j hm hjm hk => ?_
    · rw [← hnu K hK]; exact (hag n (by rw [hlen K hK]; exact hn)).symm
    · simp only [wjK, Bool.and_eq_true] at hk
      obtain ⟨x, hx, n, hn, hN⟩ := hdir K hK m r hm hk.1
      exact wj_deadH hns hc hR hbind hbS hm hjm hx hn (by rw [hlen K hK]; exact hN)
  obtain ⟨J', hJ', hcJ'⟩ := wj_joinAllN hnm Γ0 (Ls.map (·.map (pruneF Γj))) (A.map (pruneF Γj))
    (hP A List.mem_cons_self)
    (fun L hL => by
      obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hL
      exact hP K (List.mem_cons_of_mem _ hK))
    ((wj_gle_pruneF Γj A).trans (hg A List.mem_cons_self))
    (fun L hL => by
      obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hL
      exact (wj_gle_pruneF Γj K).trans (hg K (List.mem_cons_of_mem _ hK)))
  have hS := wj_T_sub (wj_T_joinAll hj hJ' (wj_T_pruneF Γj A))
  rw [nuOf_prune, prune_eq_map]
  exact hcJ'.ofSub hS

end

end KW.Refine
