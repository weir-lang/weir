/-
R-Edge under quietness: what a quiet `edgeCheck`/`pointCheck` establishes (every owned,
unguarded must-destroy local in scope above an abort level is reported; the unwind path to a
`with` of this unit is joined into `aborted`), and what that gives of the W₂ context
(`abortFreeTo`, and the relation of the recorded path to the abort point's context).
-/
module

public import KW.Refine.SimCommon

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy Eff)

/-- The locals `Check.inScope` lists. -/
def scopeIds (c : Check.Ctx) : List Nat :=
  (c.selfFields.getD []).map (·.2) ++ c.scopes.reverse.flatMap (fun s => s.filterMap fun (_, b) =>
    match b with | .loc id => some id | _ => none) ++ c.pending.reverse


/-- `F` is (a join of) the path an abort to `t` leaves from context `c` and flow `f`: it owns
only what `f` owns, and every must-destroy local `f` owns at or below `t` that no crossed guard
consumes, and it holds `f`'s origins (decision 2482). -/
def UnwFlow (p : Program) (c : Check.Ctx) (f : Flow) (t : Int) (F : Flow) : Prop :=
  (∀ id, F.get id = true → f.get id = true) ∧
  (∀ (id : Nat) (l : Local), c.locals[id]? = some l → Check.mustDestroy p l.ty = true →
    f.get id = true → l.level ≤ t → ¬ Crossed c t id → F.get id = true) ∧
  ∀ id x, x ∈ f.orig id → x ∈ F.orig id

theorem UnwFlow.mono {p : Program} {c : Check.Ctx} {f F F' : Flow} {t : Int}
    (h : UnwFlow p c f t F) (h1 : ∀ id, F'.get id = true → F.get id = true)
    (h2 : (∀ (id : Nat) (l : Local), c.locals[id]? = some l → Check.mustDestroy p l.ty = true →
      F'.get id = F.get id) ∧ ∀ id x, x ∈ F.orig id → x ∈ F'.orig id) : UnwFlow p c f t F' :=
  ⟨fun id hF => h.1 id (h1 id hF), fun id l hl hmd hf hlv hc => by
    rw [h2.1 id l hl hmd]; exact h.2.1 id l hl hmd hf hlv hc, fun id x hx => h2.2 id x (h.2.2 id x hx)⟩

theorem mem_locIds {id : Nat} : ∀ {bs : List (String × Binding)}, id ∈ locIds bs →
    ∃ x, (x, Binding.loc id) ∈ bs
  | [], h => by simp [locIds] at h
  | (x, .loc j) :: bs, h => by
    simp only [locIds, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨x, List.mem_cons_self⟩
    · obtain ⟨y, hy⟩ := mem_locIds h; exact ⟨y, List.mem_cons_of_mem _ hy⟩
  | (_, .cap _) :: bs, h => by
    simp only [locIds] at h
    obtain ⟨y, hy⟩ := mem_locIds h; exact ⟨y, List.mem_cons_of_mem _ hy⟩

theorem locIds_scopeIds {c : Check.Ctx} {id : Nat} (h : id ∈ locIds (binds c)) :
    id ∈ scopeIds c := by
  obtain ⟨x, hx⟩ := mem_locIds h
  simp only [binds, List.mem_flatMap, List.mem_reverse] at hx
  obtain ⟨sc, hsc, hx⟩ := hx
  simp only [scopeIds, List.mem_append, List.mem_flatMap, List.mem_reverse, List.mem_filterMap]
  exact .inl (.inr ⟨sc, hsc, (x, .loc id), hx, rfl⟩)

theorem pend_scopeIds {c : Check.Ctx} {id : Nat} (h : id ∈ c.pending) : id ∈ scopeIds c := by
  simp [scopeIds, h]

/-- The abort target `c` at level `t`: a capability weir binds, or a clause's `self` (`.other`, or
`.selfS _ none` of a handler with fields, slice B: `SelfTgt`). -/
def AbTarget (s : St) (bs : List (String × Binding)) (Γ : W2.Ctx) (c : String) (t : Int) : Prop :=
  (∃ ci, (bs.find? (·.1 == c)).map (·.2) = some (.cap ci) ∧ ci.level = t) ∨
    (SelfTgt (W2.Ctx.find Γ c) ∧ ∃ cl, s.ctx.clause = some cl ∧ t = cl.base - 1)

theorem AbTarget.tail {s : St} {bs : List (String × Binding)} {Γ : W2.Ctx} {c y : String} {t : Int}
    {b : Binding} {e : W2.Entry} (hy : (y == c) = false) (h : AbTarget s ((y, b) :: bs) ((y, e) :: Γ) c t) :
    AbTarget s bs Γ c t := by
  rcases h with ⟨ci, h, h2⟩ | ⟨h, h2⟩
  · exact Or.inl ⟨ci, by simpa [List.find?_cons, hy] using h, h2⟩
  · exact Or.inr ⟨by simpa [W2.Ctx.find, hy] using h, h2⟩

theorem AbTarget.loc_ne {s : St} {bs : List (String × Binding)} {Γ : W2.Ctx} {c y : String} {t : Int}
    {id : Nat} {e : W2.Entry} (he : ¬ SelfTgt (some e)) (h : AbTarget s ((y, .loc id) :: bs) ((y, e) :: Γ) c t) :
    (y == c) = false := by
  cases hy : (y == c)
  · rfl
  · rcases h with ⟨_, h, _⟩ | ⟨h, _⟩
    · simp [hy] at h
    · simp [W2.Ctx.find, hy] at h; exact absurd h he

/-- R-Edge's `guarded` of `self`: with no must-destroy field it owes nothing. -/
theorem selfS_guarded {p : Program} (hmd : NoMdFields p) (hn : String)
    (own : Option (List (String × Bool))) : W2.Entry.guarded p (.selfS hn own) = true := by
  cases own <;> simp [W2.Entry.guarded, selfOwes_false hmd]

/-- `selfS_guarded` for a refinement `a` of a `.selfS` entry (`GLe`: `a` is one). -/
theorem gle_selfS_guarded {p : Program} (hmd : NoMdFields p) {hn : String}
    {own : Option (List (String × Bool))} {a : W2.Entry}
    (ha : KW.Soundness.Entry.GLe p a (.selfS hn own)) : W2.Entry.guarded p a = true := by
  cases a <;> first | exact absurd ha _root_.id | exact selfS_guarded hmd _ _

/-- Quiet R-Edge for an abort to `t` (a capability's level, or a clause's `self`): W₂'s
`abortFreeTo` holds of the related context. -/
theorem corr_abortFreeTo {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {c : String} {t : Int}
    (h : Corr p s f G cm bs Γ mk) (hc : AbTarget s bs Γ c t)
    (hrep : ∀ id ∈ locIds bs, t < lvlOf s id → f.get id = true → ¬ G id →
      Check.mustDestroy p (s.ctx.locals.getD id default).ty = false) (hmd : NoMdFields p) :
    t ≤ cm ∧ W2.Ctx.abortFreeTo p Γ c = true := by
  unfold Corr at h
  generalize nuOf bs Γ = ν at h
  induction h with
  | nil => rcases hc with ⟨_, h, _⟩ | ⟨h, _⟩ <;> simp [W2.Ctx.find, SelfTgt] at h
  | @loc _ y id t' o _ _ _ hl hlv ho hg _ _ ih =>
    have hy := hc.loc_ne (by simp [SelfTgt])
    obtain ⟨htc, hrest⟩ := ih (hc.tail hy) fun j hj => hrep j (by simp [locIds, hj])
    refine ⟨htc, ?_⟩
    simp only [W2.Ctx.abortFreeTo, hy, Bool.false_eq_true, ite_false, hrest, Bool.and_true]
    cases o
    · simp [W2.Entry.guarded]
    · cases hmd : W2.md p t'
      · simp [W2.Entry.guarded, hmd]
      · exfalso
        have hown := ho.2 hmd rfl
        have := hrep id (by simp [locIds]) (by omega) hown hg
        obtain ⟨hlt, _⟩ := LocOK.getD hl
        rw [hlt, ← md_of p t' hl.choose_spec.2.2.2, hmd] at this
        exact Bool.noConfusion this
  | @masked _ y id t' _ _ _ hl hlv _ ih =>
    have hy := hc.loc_ne (by simp [SelfTgt])
    obtain ⟨htc, hrest⟩ := ih (hc.tail hy) fun j hj => hrep j (by simp [locIds, hj])
    exact ⟨htc, by simp [W2.Ctx.abortFreeTo, hy, hrest, W2.Entry.guarded]⟩
  | @held _ y id t' _ _ _ hl hlv _ _ ih =>
    have hy := hc.loc_ne (by simp [SelfTgt])
    obtain ⟨htc, hrest⟩ := ih (hc.tail hy) fun j hj => hrep j (by simp [locIds, hj])
    exact ⟨htc, by simp [W2.Ctx.abortFreeTo, hy, hrest, W2.Entry.guarded]⟩
  | @ref _ y id _ _ _ _ _ _ _ _ _ _ ih =>
    have hy := hc.loc_ne (by simp [SelfTgt])
    obtain ⟨htc, hrest⟩ := ih (hc.tail hy) fun j hj => hrep j (by simp [locIds, hj])
    exact ⟨htc, by simp [W2.Ctx.abortFreeTo, hy, hrest, W2.Entry.guarded]⟩
  | @cap _ cm' y ci' _ _ _ _ h1 h2 _ _ ih | @inst _ cm' y ci' _ _ _ _ h1 h2 _ _ _ _ _ ih =>
    by_cases hy : (y == c) = true
    · refine ⟨?_, by simp [W2.Ctx.abortFreeTo, hy]⟩
      rcases hc with ⟨ci, h, h3⟩ | ⟨h, _⟩
      · simp only [List.find?_cons, hy, Option.map_some] at h
        cases h; omega
      · simp [W2.Ctx.find, hy, SelfTgt] at h
    · have hy' : (y == c) = false := by simpa using hy
      obtain ⟨htc, hrest⟩ := ih (hc.tail hy') fun j hj => hrep j (by simpa [locIds] using hj)
      exact ⟨by omega, by simp [W2.Ctx.abortFreeTo, hy', hrest, W2.Entry.guarded]⟩
  | @self _ cm' bs0 Γ0 _ h1 h2 _ ih =>
    by_cases hy : ("self" == c) = true
    · refine ⟨?_, by simp [W2.Ctx.abortFreeTo, hy]⟩
      rcases hc with ⟨ci, h, h3⟩ | ⟨_, cl, hcl, ht⟩
      · exact Int.le_trans (ih (.inl ⟨ci, h, h3⟩) hrep).1 h1
      · rw [ht]; exact h2 cl hcl
    · have hy' : ("self" == c) = false := by simpa using hy
      have hc' : AbTarget s bs0 Γ0 c t := by
        rcases hc with ⟨ci, h, h3⟩ | ⟨h, h3⟩
        · exact Or.inl ⟨ci, h, h3⟩
        · exact Or.inr ⟨by simpa [W2.Ctx.find, hy'] using h, h3⟩
      obtain ⟨htc, hrest⟩ := ih hc' hrep
      exact ⟨Int.le_trans htc h1, by simp [W2.Ctx.abortFreeTo, hy', hrest, W2.Entry.guarded]⟩
  | @selfS _ cm' hn own bs0 Γ0 _ h1 h2 h3 _ ih =>
    by_cases hy : ("self" == c) = true
    · refine ⟨?_, by simp [W2.Ctx.abortFreeTo, hy]⟩
      rcases hc with ⟨ci, h, h3⟩ | ⟨_, cl, hcl, ht⟩
      · exact Int.le_trans (ih (.inl ⟨ci, h, h3⟩) hrep).1 h1
      · rw [ht]; exact h2 cl hcl
    · have hy' : ("self" == c) = false := by simpa using hy
      have hc' : AbTarget s bs0 Γ0 c t := by
        rcases hc with ⟨ci, h, h3⟩ | ⟨h, h3⟩
        · exact Or.inl ⟨ci, h, h3⟩
        · exact Or.inr ⟨by simpa [W2.Ctx.find, hy'] using h, h3⟩
      obtain ⟨htc, hrest⟩ := ih hc' hrep
      exact ⟨Int.le_trans htc h1, by
        simp [W2.Ctx.abortFreeTo, hy', hrest, selfS_guarded hmd]⟩

/-- R-Edge at `t` on the flow `Corr` reads: every local an unmasked entry of the related context
owns and must destroy sits at or below `t` (`Post.afT` at an abort point, decision 819). -/
theorem corr_af {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {t : Int}
    (h : Corr p s f G cm bs Γ mk)
    (hrep : ∀ id ∈ locIds bs, t < lvlOf s id → f.get id = true → ¬ G id →
      Check.mustDestroy p (s.ctx.locals.getD id default).ty = false) :
    ∀ id ∈ mdOwnIds p bs Γ mk, lvlOf s id ≤ t := by
  unfold Corr at h
  generalize nuOf bs Γ = ν at h
  induction h with
  | nil => intro id hid; simp [mdOwnIds] at hid
  | @loc _ y j t' o _ _ _ hl _ ho hg _ _ ih =>
    intro id hid
    rw [mdOwnIds_cons_ne (by simp)] at hid
    rcases List.mem_append.mp hid with hid | hid
    · simp only [mdHere] at hid
      split at hid
      · rename_i hc
        simp only [List.mem_singleton] at hid; subst hid
        refine Int.not_lt.mp fun hlt => ?_
        have := hrep id (by simp [locIds]) hlt (ho.2 hc.2.2 hc.1) hg
        obtain ⟨hty, _⟩ := LocOK.getD hl
        rw [hty, ← md_of p t' hl.choose_spec.2.2.2, hc.2.2] at this
        cases this
      · cases hid
    · exact ih (fun k hk => hrep k (by simp [locIds, hk])) id hid
  | masked _ _ _ ih =>
    intro id hid
    rw [mdOwnIds_cons_ne (by simp)] at hid
    simp only [mdHere, Bool.false_eq_true, false_and, ↓reduceIte, List.nil_append] at hid
    exact ih (fun k hk => hrep k (by simp [locIds, hk])) id hid
  | held _ _ _ _ ih =>
    intro id hid
    rw [mdOwnIds_cons_ne (by simp)] at hid
    simp only [mdHere, List.nil_append] at hid
    exact ih (fun k hk => hrep k (by simp [locIds, hk])) id hid
  | ref _ _ _ _ _ ih =>
    intro id hid
    rw [mdOwnIds_cons_ne (by simp)] at hid
    simp only [mdHere, List.nil_append] at hid
    exact ih (fun k hk => hrep k (by simp [locIds, hk])) id hid
  | cap _ _ _ _ ih | inst _ _ _ _ _ _ _ ih =>
    intro id hid
    rw [mdOwnIds_cons_ne (by simp)] at hid
    simp only [mdHere, List.nil_append] at hid
    exact ih (fun k hk => hrep k (by simpa [locIds] using hk)) id hid
  | self _ _ _ ih => intro id hid; rw [mdOwnIds_other] at hid; exact ih hrep id hid
  | selfS _ _ _ _ ih => intro id hid; rw [mdOwnIds_selfS] at hid; exact ih hrep id hid

/-- A refinement `L` of a context `Corr` relates owes nothing down to the target `c` at `t` when
every local an unmasked entry of `L` owns and must destroy sits at or below `t`: the locals above
`c`'s entry sit above its level (`Corr`'s bound `cm`; decision 819). -/
theorem corr_gle_abortFreeTo {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {c : String} {t : Int}
    (h : Corr p s f G cm bs Γ mk) (hc : AbTarget s bs Γ c t) (hmd : NoMdFields p) :
    ∀ {L : W2.Ctx}, KW.Soundness.Ctx.GLe p L Γ → (∀ id ∈ mdOwnIds p bs L mk, lvlOf s id ≤ t) →
    t ≤ cm ∧ W2.Ctx.abortFreeTo p L c = true := by
  unfold Corr at h
  generalize nuOf bs Γ = ν at h
  induction h with
  | nil => rcases hc with ⟨_, h, _⟩ | ⟨h, _⟩ <;> simp [W2.Ctx.find, SelfTgt] at h
  | @loc _ y id t' o _ _ _ _ hlv _ _ _ _ ih =>
    intro L hL haf
    have hy := hc.loc_ne (by simp [SelfTgt])
    obtain ⟨⟨z, a⟩, L', rfl⟩ : ∃ q L', L = q :: L' := by
      cases L with
      | nil => exact absurd hL _root_.id
      | cons q L' => exact ⟨q, L', rfl⟩
    obtain ⟨rfl, ha, hL'⟩ := hL
    cases a with
    | loc u o' =>
      obtain ⟨rfl, -⟩ := ha
      obtain ⟨htc, hrest⟩ := ih (hc.tail hy) hL' fun j hj =>
        haf j (by rw [mdOwnIds_cons_ne (by simp)]; exact List.mem_append_right _ hj)
      refine ⟨htc, ?_⟩
      simp only [W2.Ctx.abortFreeTo, hy, Bool.false_eq_true, ite_false, hrest, Bool.and_true]
      cases o'
      · simp [W2.Entry.guarded]
      · cases hmd : W2.md p u
        · simp [W2.Entry.guarded, hmd]
        · exfalso
          have := haf id (by rw [mdOwnIds_cons_ne (by simp)]; simp [mdHere, hmd])
          omega
    | _ => exact absurd ha _root_.id
  | @masked _ y id t' _ _ _ _ _ _ ih =>
    intro L hL haf
    have hy := hc.loc_ne (by simp [SelfTgt])
    obtain ⟨⟨z, a⟩, L', rfl⟩ : ∃ q L', L = q :: L' := by
      cases L with
      | nil => exact absurd hL _root_.id
      | cons q L' => exact ⟨q, L', rfl⟩
    obtain ⟨rfl, ha, hL'⟩ := hL
    cases a with
    | loc u o' =>
      obtain ⟨rfl, ho⟩ := ha
      obtain ⟨htc, hrest⟩ := ih (hc.tail hy) hL' fun j hj =>
        haf j (by rw [mdOwnIds_cons_ne (by simp)]; exact List.mem_append_right _ hj)
      refine ⟨htc, ?_⟩
      simp only [W2.Ctx.abortFreeTo, hy, Bool.false_eq_true, ite_false, hrest, Bool.and_true]
      cases o' <;> simp_all [W2.Entry.guarded]
    | _ => exact absurd ha _root_.id
  | @held _ y id t' _ _ _ _ _ _ _ ih =>
    intro L hL haf
    have hy := hc.loc_ne (by simp [SelfTgt])
    obtain ⟨⟨z, a⟩, L', rfl⟩ : ∃ q L', L = q :: L' := by
      cases L with
      | nil => exact absurd hL _root_.id
      | cons q L' => exact ⟨q, L', rfl⟩
    obtain ⟨rfl, ha, hL'⟩ := hL
    cases a with
    | held u =>
      obtain ⟨htc, hrest⟩ := ih (hc.tail hy) hL' fun j hj =>
        haf j (by rw [mdOwnIds_cons_ne (by simp)]; exact List.mem_append_right _ hj)
      exact ⟨htc, by simp [W2.Ctx.abortFreeTo, hy, hrest, W2.Entry.guarded]⟩
    | _ => exact absurd ha _root_.id
  | @ref _ y id _ _ _ _ _ _ _ _ _ _ ih =>
    intro L hL haf
    have hy := hc.loc_ne (by simp [SelfTgt])
    obtain ⟨⟨z, a⟩, L', rfl⟩ : ∃ q L', L = q :: L' := by
      cases L with
      | nil => exact absurd hL _root_.id
      | cons q L' => exact ⟨q, L', rfl⟩
    obtain ⟨rfl, ha, hL'⟩ := hL
    cases a with
    | ref r' =>
      obtain ⟨htc, hrest⟩ := ih (hc.tail hy) hL' fun j hj =>
        haf j (by rw [mdOwnIds_cons_ne (by simp)]; exact List.mem_append_right _ hj)
      exact ⟨htc, by simp [W2.Ctx.abortFreeTo, hy, hrest, W2.Entry.guarded]⟩
    | _ => exact absurd ha _root_.id
  | @cap _ cm' y ci' _ _ _ _ h1 h2 _ _ ih =>
    intro L hL haf
    obtain ⟨⟨z, a⟩, L', rfl⟩ : ∃ q L', L = q :: L' := by
      cases L with
      | nil => exact absurd hL _root_.id
      | cons q L' => exact ⟨q, L', rfl⟩
    obtain ⟨rfl, ha, hL'⟩ := hL
    cases a with
    | cap sg' =>
      by_cases hy : (z == c) = true
      · refine ⟨?_, by simp [W2.Ctx.abortFreeTo, hy]⟩
        rcases hc with ⟨ci, h, h3⟩ | ⟨h, _⟩
        · simp only [List.find?_cons, hy, Option.map_some] at h
          cases h; omega
        · simp [W2.Ctx.find, hy, SelfTgt] at h
      · have hy' : (z == c) = false := by simpa using hy
        obtain ⟨htc, hrest⟩ := ih (hc.tail hy') hL' fun j hj =>
          haf j (by rw [mdOwnIds_cons_ne (by simp)]; exact List.mem_append_right _ hj)
        exact ⟨by omega, by simp [W2.Ctx.abortFreeTo, hy', hrest, W2.Entry.guarded]⟩
    | _ => exact absurd ha _root_.id
  | @inst _ cm' y ci' _ _ _ _ h1 h2 _ _ _ _ _ ih =>
    intro L hL haf
    obtain ⟨⟨z, a⟩, L', rfl⟩ : ∃ q L', L = q :: L' := by
      cases L with
      | nil => exact absurd hL _root_.id
      | cons q L' => exact ⟨q, L', rfl⟩
    obtain ⟨rfl, ha, hL'⟩ := hL
    cases a with
    | inst i' =>
      by_cases hy : (z == c) = true
      · refine ⟨?_, by simp [W2.Ctx.abortFreeTo, hy]⟩
        rcases hc with ⟨ci, h, h3⟩ | ⟨h, _⟩
        · simp only [List.find?_cons, hy, Option.map_some] at h
          cases h; omega
        · simp [W2.Ctx.find, hy, SelfTgt] at h
      · have hy' : (z == c) = false := by simpa using hy
        obtain ⟨htc, hrest⟩ := ih (hc.tail hy') hL' fun j hj =>
          haf j (by rw [mdOwnIds_cons_ne (by simp)]; exact List.mem_append_right _ hj)
        exact ⟨by omega, by simp [W2.Ctx.abortFreeTo, hy', hrest, W2.Entry.guarded]⟩
    | _ => exact absurd ha _root_.id
  | @self _ cm' bs0 Γ0 _ h1 h2 _ ih =>
    intro L hL haf
    obtain ⟨⟨z, a⟩, L', rfl⟩ : ∃ q L', L = q :: L' := by
      cases L with
      | nil => exact absurd hL _root_.id
      | cons q L' => exact ⟨q, L', rfl⟩
    obtain ⟨rfl, ha, hL'⟩ := hL
    cases a with
    | other =>
      have haf' : ∀ j ∈ mdOwnIds p bs0 L' _, lvlOf s j ≤ t := fun j hj =>
        haf j (by rw [mdOwnIds_other]; exact hj)
      by_cases hy : ("self" == c) = true
      · refine ⟨?_, by simp [W2.Ctx.abortFreeTo, hy]⟩
        rcases hc with ⟨ci, h, h3⟩ | ⟨_, cl, hcl, ht⟩
        · exact Int.le_trans (ih (.inl ⟨ci, h, h3⟩) hL' haf').1 h1
        · rw [ht]; exact h2 cl hcl
      · have hy' : ("self" == c) = false := by simpa using hy
        have hc' : AbTarget s bs0 Γ0 c t := by
          rcases hc with ⟨ci, h, h3⟩ | ⟨h, h3⟩
          · exact Or.inl ⟨ci, h, h3⟩
          · exact Or.inr ⟨by simpa [W2.Ctx.find, hy'] using h, h3⟩
        obtain ⟨htc, hrest⟩ := ih hc' hL' haf'
        exact ⟨Int.le_trans htc h1, by simp [W2.Ctx.abortFreeTo, hy', hrest, W2.Entry.guarded]⟩
    | _ => exact absurd ha _root_.id
  | @selfS _ cm' hn own bs0 Γ0 _ h1 h2 h3 _ ih =>
    intro L hL haf
    obtain ⟨⟨z, a⟩, L', rfl⟩ : ∃ q L', L = q :: L' := by
      cases L with
      | nil => exact absurd hL _root_.id
      | cons q L' => exact ⟨q, L', rfl⟩
    obtain ⟨rfl, ha, hL'⟩ := hL
    obtain ⟨hn', own', rfl⟩ : ∃ hn' own', a = .selfS hn' own' := by
      cases a <;> first | exact absurd ha _root_.id | exact ⟨_, _, rfl⟩
    have haf' : ∀ j ∈ mdOwnIds p bs0 L' _, lvlOf s j ≤ t := fun j hj =>
      haf j (by rw [mdOwnIds_selfS]; exact hj)
    by_cases hy : ("self" == c) = true
    · refine ⟨?_, by simp [W2.Ctx.abortFreeTo, hy]⟩
      rcases hc with ⟨ci, h, h3⟩ | ⟨_, cl, hcl, ht⟩
      · exact Int.le_trans (ih (.inl ⟨ci, h, h3⟩) hL' haf').1 h1
      · rw [ht]; exact h2 cl hcl
    · have hy' : ("self" == c) = false := by simpa using hy
      have hc' : AbTarget s bs0 Γ0 c t := by
        rcases hc with ⟨ci, h, h3⟩ | ⟨h, h3⟩
        · exact Or.inl ⟨ci, h, h3⟩
        · exact Or.inr ⟨by simpa [W2.Ctx.find, hy'] using h, h3⟩
      obtain ⟨htc, hrest⟩ := ih hc' hL' haf'
      exact ⟨Int.le_trans htc h1, by
        simp [W2.Ctx.abortFreeTo, hy', hrest, gle_selfS_guarded hmd ha]⟩

/-- `corr_gle_abortFreeTo` with no target: a refinement of a related context whose unmasked
entries own no must-destroy local owes nothing (`abortFree`). -/
theorem corr_gle_abortFree {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : Corr p s f G cm bs Γ mk) (hmd : NoMdFields p) :
    ∀ {L : W2.Ctx}, KW.Soundness.Ctx.GLe p L Γ → (∀ id ∈ mdOwnIds p bs L mk, False) →
    W2.Ctx.abortFree p L = true := by
  unfold Corr at h
  generalize nuOf bs Γ = ν at h
  induction h with
  | nil =>
    intro L hL _
    cases L with
    | nil => rfl
    | cons => exact absurd hL _root_.id
  | @loc _ y id t' o _ _ _ _ _ _ _ _ _ ih | @masked _ y id t' _ _ _ _ _ _ ih
  | @held _ y id t' _ _ _ _ _ _ _ ih | @cap _ _ y _ _ _ _ _ _ _ _ _ ih
  | @inst _ _ y _ _ _ _ _ _ _ _ _ _ _ _ ih
  | @ref _ y id _ _ _ _ _ _ _ _ _ _ ih =>
    intro L hL haf
    obtain ⟨⟨z, a⟩, L', rfl⟩ : ∃ q L', L = q :: L' := by
      cases L with
      | nil => exact absurd hL _root_.id
      | cons q L' => exact ⟨q, L', rfl⟩
    obtain ⟨rfl, ha, hL'⟩ := hL
    have hne : a ≠ .other := by rintro rfl; exact absurd ha _root_.id
    have hns : ∀ hn o, a ≠ .selfS hn o := by rintro _ _ rfl; exact absurd ha _root_.id
    have hrest := ih hL' fun j hj =>
      haf j (by rw [mdOwnIds_cons_ne hne hns]; exact List.mem_append_right _ hj)
    simp only [W2.Ctx.abortFree, List.all_cons, Bool.and_eq_true] at hrest ⊢
    refine ⟨?_, hrest⟩
    cases a with
    | loc u o' =>
      cases o'
      · simp [W2.Entry.guarded]
      · cases hmd : W2.md p u
        · simp [W2.Entry.guarded, hmd]
        · first
            | exact absurd ha _root_.id
            | (obtain ⟨rfl, ho⟩ := ha; simp [hmd] at ho; done)
            | exact (haf id (by rw [mdOwnIds_cons_ne (by simp)]; simp [mdHere, hmd])).elim
    | _ => first | (simp [W2.Entry.guarded]; done) | exact absurd ha _root_.id
  | self _ _ _ ih =>
    intro L hL haf
    obtain ⟨⟨z, a⟩, L', rfl⟩ : ∃ q L', L = q :: L' := by
      cases L with
      | nil => exact absurd hL _root_.id
      | cons q L' => exact ⟨q, L', rfl⟩
    obtain ⟨rfl, ha, hL'⟩ := hL
    cases a with
    | other =>
      have hrest := ih hL' fun j hj => haf j (by rw [mdOwnIds_other]; exact hj)
      simp only [W2.Ctx.abortFree, List.all_cons, Bool.and_eq_true] at hrest ⊢
      exact ⟨by simp [W2.Entry.guarded], hrest⟩
    | _ => exact absurd ha _root_.id
  | selfS _ _ h3 _ ih =>
    intro L hL haf
    obtain ⟨⟨z, a⟩, L', rfl⟩ : ∃ q L', L = q :: L' := by
      cases L with
      | nil => exact absurd hL _root_.id
      | cons q L' => exact ⟨q, L', rfl⟩
    obtain ⟨rfl, ha, hL'⟩ := hL
    obtain ⟨hn', own', rfl⟩ : ∃ hn' own', a = .selfS hn' own' := by
      cases a <;> first | exact absurd ha _root_.id | exact ⟨_, _, rfl⟩
    have hrest := ih hL' fun j hj => haf j (by rw [mdOwnIds_selfS]; exact hj)
    simp only [W2.Ctx.abortFree, List.all_cons, Bool.and_eq_true] at hrest ⊢
    exact ⟨gle_selfS_guarded hmd ha, hrest⟩

/-- The path recorded for an abort to `t` realises the abort point's context, when every
guarded local of it sits at or below `t` and the abort crosses no guard whose run may change
one (no `on_abort` inside the `with`'s body). -/
theorem corr_unw {p : Program} {s : St} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx}
    {mk : List Bool} {t : Int} {F : Flow}
    (h : Corr p s s.flow (Guarded s) cm bs Γ mk) (hF : UnwFlow p s.ctx s.flow t F)
    (hrep : ∀ id ∈ locIds bs, t < lvlOf s id → s.flow.get id = true → ¬ Guarded s id →
      Check.mustDestroy p (s.ctx.locals.getD id default).ty = false)
    (hgd : ∀ id ∈ locIds bs, (Guarded s id → lvlOf s id ≤ t) ∧ ¬ Crossed s.ctx t id) :
    Corr p s F (fun _ => False) cm bs Γ mk := by
  -- An owned must-destroy local the abort does not report survives in the path.
  have keep : ∀ id t', LocOK s id t' → W2.md p t' = true → s.flow.get id = true →
      (lvlOf s id ≤ t ∧ ¬ Crossed s.ctx t id) → F.get id = true := by
    intro id t' hl hmd hown ⟨hlv, hcr⟩
    obtain ⟨l, hl0, _, hlt, ht⟩ := hl
    have hlv' : l.level ≤ t := by
      simpa [lvlOf, Array.getD_eq_getD_getElem?, hl0] using hlv
    exact hF.2.1 id l hl0 (by rw [hlt, ← md_of p t' ht]; exact hmd) hown hlv' hcr
  have unr : ∀ id t', LocOK s id t' → W2.md p t' = true → s.flow.get id = true → ¬ Guarded s id →
      id ∈ locIds bs → lvlOf s id ≤ t ∧ ¬ Crossed s.ctx t id := by
    intro id t' hl hmd hown hg hid
    refine ⟨Int.not_lt.mp fun hlt => ?_, (hgd id hid).2⟩
    have := hrep id hid (by omega) hown hg
    obtain ⟨hty, _⟩ := LocOK.getD hl
    rw [hty, ← md_of p t' hl.choose_spec.2.2.2, hmd] at this
    exact Bool.noConfusion this
  -- Dead holders stay dead: the path owns less and keeps every origin (G2 (c)).
  have h' := h.X_mono fun _ hd => hd.keep (fun k _ j hj => hF.2.2 k j hj)
    fun j _ hj => Bool.eq_false_iff.mpr fun ht => by rw [hF.1 j ht] at hj; cases hj
  clear h
  unfold Corr
  generalize nuOf bs Γ = ν at h' ⊢
  induction h' with
  | nil => exact .nil _
  | @loc _ x id t' o bs0 _ _ hl hlv ho hg hcp _ ih =>
    have hid : id ∈ locIds ((x, Binding.loc id) :: bs0) := by simp [locIds]
    refine .loc hl hlv ⟨fun hw => ho.1 (hF.1 id hw), fun hmd ho' => ?_⟩ (fun h => h) hcp
      (ih (fun j hj => hrep j (by simp [locIds, hj])) (fun j hj => hgd j (by simp [locIds, hj]))
        fun j t'' a b c d e => unr j t'' a b c d (by simp [locIds, e]))
    have hown := ho.2 hmd ho'
    exact keep id t' hl hmd hown (unr id t' hl hmd hown hg hid)
  | masked hl hlv _ ih =>
    exact .masked hl hlv (ih (fun j hj => hrep j (by simp [locIds, hj]))
      (fun j hj => hgd j (by simp [locIds, hj])) fun j t'' a b c d e => unr j t'' a b c d (by simp [locIds, e]))
  | ref hl hlv hr hφ _ ih =>
    exact .ref hl hlv hr (hφ.keep hl.lt fun id j _ h => hF.2.2 id j h)
      (ih (fun j hj => hrep j (by simp [locIds, hj]))
      (fun j hj => hgd j (by simp [locIds, hj])) fun j t'' a b c d e => unr j t'' a b c d (by simp [locIds, e]))
  | @held _ x id t' bs0 _ _ hl hlv hfo _ ih =>
    have hid : id ∈ locIds ((x, Binding.loc id) :: bs0) := by simp [locIds]
    refine .held hl hlv (fun hmd => ?_)
      (ih (fun j hj => hrep j (by simp [locIds, hj])) (fun j hj => hgd j (by simp [locIds, hj]))
        fun j t'' a b c d e => unr j t'' a b c d (by simp [locIds, e]))
    have hown := hfo hmd
    by_cases hg : Guarded s id
    · exact keep id t' hl hmd hown ⟨(hgd id hid).1 hg, (hgd id hid).2⟩
    · exact keep id t' hl hmd hown (unr id t' hl hmd hown hg hid)
  | cap h1 h2 h3 _ ih =>
    exact .cap h1 h2 h3 (ih (fun j hj => hrep j (by simpa [locIds] using hj))
      (fun j hj => hgd j (by simpa [locIds] using hj)) fun j t'' a b c d e => unr j t'' a b c d (by simpa [locIds] using e))
  | inst h1 h2 h3 h4 h5 h6 _ ih =>
    exact .inst h1 h2 h3 h4 h5 h6 (ih (fun j hj => hrep j (by simpa [locIds] using hj))
      (fun j hj => hgd j (by simpa [locIds] using hj)) fun j t'' a b c d e => unr j t'' a b c d (by simpa [locIds] using e))
  | self h1 h2 _ ih => exact .self h1 h2 (ih hrep hgd unr)
  | selfS h1 h2 h3 _ ih => exact .selfS h1 h2 (h3.lose hF.1) (ih hrep hgd unr)

/-! ## Loops of actions that change nothing unless they report -/

theorem qs_noop_eq {α} {m : Check.M α} {s : St} (hm : NoOp m) : QS m s fun _ s' => s' = s :=
  fun hq => (hm s).2 hq

/-- A loop of no-op steps, each of which keeps the invariant `I` of the accumulator. -/
theorem qs_forIn_inv {γ β : Type} {xs : List γ} {b : β} {f : γ → β → Check.M (ForInStep β)}
    (I : β → Prop) {s : St} (hn : ∀ a b, NoOp (f a b))
    (hf : ∀ a ∈ xs, ∀ b, I b → QS (f a b) s fun r _ => I r.value) (hb : I b) :
    QS (forIn xs b f) s fun r s' => I r ∧ s' = s := by
  induction xs generalizing b with
  | nil => exact qs_pure ⟨hb, rfl⟩
  | cons a xs ih =>
    rw [List.forIn_cons]
    refine qs_bind' (hn a b s).1 (fun r => ?_) (qs_mono (qs_and (hf a List.mem_cons_self b hb)
      (qs_noop_eq (hn a b))) fun r s1 ⟨hI, hs⟩ _ _ => ?_)
    · cases r with
      | done => exact fr_pure _
      | yield => exact (noop_forIn fun a b => hn a b) s |>.1
    · subst hs
      cases r with
      | done b' => exact qs_pure ⟨hI, rfl⟩
      | yield b' => exact ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)) hI

/-- A loop of no-op steps over `PUnit` that all continue, each establishing `Q` of its element. -/
theorem qs_forIn_each {γ : Type} {xs : List γ} {f : γ → PUnit → Check.M (ForInStep PUnit)}
    (Q : γ → Prop) {s : St} (hn : ∀ a b, NoOp (f a b))
    (hf : ∀ a ∈ xs, QS (f a ⟨⟩) s fun r _ => r = .yield ⟨⟩ ∧ Q a) :
    QS (forIn xs ⟨⟩ f) s fun _ s' => (∀ a ∈ xs, Q a) ∧ s' = s := by
  induction xs with
  | nil => exact qs_pure ⟨fun _ h => by simp at h, rfl⟩
  | cons a xs ih =>
    rw [List.forIn_cons]
    refine qs_bind' (hn a ⟨⟩ s).1 (fun r => ?_) (qs_mono (qs_and (hf a List.mem_cons_self)
      (qs_noop_eq (hn a ⟨⟩))) fun r s1 ⟨⟨hr, hQ⟩, hs⟩ _ _ => ?_)
    · cases r with
      | done => exact fr_pure _
      | yield => exact (noop_forIn fun a b => hn a b) s |>.1
    · subst hs hr
      exact qs_mono (ih fun a ha => hf a (List.mem_cons_of_mem _ ha)) fun _ _ ⟨h1, h2⟩ =>
        ⟨fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hQ
          · exact h1 x hx, h2⟩

/-! ## `unwind` -/

/-- The flow an abort to `t` leaves from `c` and `f`: it owns only what `f` owns, and all of it
for a local at or below `t` whose ownership no crossed guard's run may change; it is no longer
than the locals if `f` is and the guards consume only locals; its origins are `f`'s. -/
def UnwState (c : Check.Ctx) (f : Flow) (t : Int) (st : Flow) : Prop :=
  (∀ id, st.get id = true → f.get id = true) ∧
  (∀ id, ¬ Crossed c t id → (∀ l, c.locals[id]? = some l → l.level ≤ t) → st.get id = f.get id) ∧
  st.dead = false ∧
  (f.owned.size ≤ c.locals.size → (∀ g ∈ c.guards, ∀ id ∈ g.consumed, id < c.locals.size) →
    st.owned.size ≤ c.locals.size) ∧ st.origins = f.origins

theorem unwState_set {c : Check.Ctx} {f st : Flow} {t : Int} {id : Nat} (h : UnwState c f t st)
    (hid : ∃ l, c.locals[id]? = some l ∧ t < l.level) :
    UnwState c f t (st.set id false) := by
  obtain ⟨l, hl, hlt⟩ := hid
  refine ⟨fun j hj => ?_, fun j hc hl' => ?_, h.2.2.1, fun hf hg =>
    setAt_size_le _ _ _ _ _ (h.2.2.2.1 hf hg) (Array.getElem?_eq_some_iff.mp hl).1, h.2.2.2.2⟩
  · rw [Flow.get_set] at hj
    split at hj
    · exact Bool.noConfusion hj
    · exact h.1 j hj
  · rw [Flow.get_set]
    split
    · subst j
      have := hl' l hl; omega
    · exact h.2.1 j hc hl'

/-- An abort's flow keeps a dead frame node: it only unowns, origins as they are. -/
theorem unwState_stale {c : Check.Ctx} {f st : Flow} {t : Int} {fr id : Nat} (h : UnwState c f t st)
    (hs : StaleF f fr id) : StaleF st fr id := by
  refine ⟨?_, ?_⟩
  · cases e : st.get fr
    · rfl
    · have := h.1 fr e; rw [hs.1] at this; cases this
  · show fr ∈ st.origins.getD id []
    rw [h.2.2.2.2]; exact hs.2

/-- A loop of no-op steps that all continue, each extending the invariant `I` of the elements
done so far. -/
theorem qs_forIn_pre {γ β : Type} {f : γ → β → Check.M (ForInStep β)} (I : List γ → β → Prop)
    {s : St} (hn : ∀ a b, NoOp (f a b)) :
    ∀ (xs pre : List γ) (b : β), I pre b →
      (∀ a ∈ xs, ∀ pre' b, I pre' b → QS (f a b) s fun r _ => ∃ b', r = .yield b' ∧ I (pre' ++ [a]) b') →
      QS (forIn xs b f) s fun r s' => I (pre ++ xs) r ∧ s' = s
  | [], pre, b, hb, _ => by simpa using qs_pure (s := s) (P := fun r s' => I pre r ∧ s' = s) ⟨hb, rfl⟩
  | a :: xs, pre, b, hb, hf => by
    rw [List.forIn_cons]
    refine qs_bind' (hn a b s).1 (fun r => ?_) (qs_mono (qs_and (hf a List.mem_cons_self pre b hb)
      (qs_noop_eq (hn a b))) fun r s1 ⟨⟨b', hr, hI⟩, hs⟩ _ _ => ?_)
    · cases r with
      | done => exact fr_pure _
      | yield => exact (noop_forIn fun a b => hn a b) s |>.1
    · subst hs hr
      simpa using qs_forIn_pre I hn xs (pre ++ [a]) b' hI fun a' ha => hf a' (List.mem_cons_of_mem _ ha)

theorem qs_owes {l : Local} {s : St} {P : Bool → St → Prop}
    (h : P (Check.mustDestroy s.prog l.ty) s) : QS (Check.owes l) s P := fun _ => h

/-- A local past the context's locals reads as the default, which need not be destroyed. -/
theorem md_default (p : Program) : Check.mustDestroy p (default : Local).ty = false := by
  show Check.mustDestroy p .unit = false
  simp [Check.mustDestroy, Check.isLinear, Check.needsDrop, Check.mayBox, Check.destr]

/-- `st` is `f` with the locals (of `ls`) above `t` unowned (`unwind`'s last loop), its origins
`f`'s. -/
def KillAbove (ls : Array Check.Local) (t : Int) (f st : Flow) : Prop :=
  (∀ id, st.get id = true → f.get id = true) ∧
  (∀ id, (∀ l, ls[id]? = some l → l.level ≤ t) → st.get id = f.get id) ∧
  st.dead = f.dead ∧
  (f.owned.size ≤ ls.size → st.owned.size ≤ ls.size) ∧ st.origins = f.origins

theorem KillAbove.refl (ls : Array Check.Local) (t : Int) (f : Flow) : KillAbove ls t f f :=
  ⟨fun _ h => h, fun _ _ => rfl, rfl, fun h => h, rfl⟩

theorem KillAbove.set {ls : Array Check.Local} {t : Int} {f st : Flow} {id : Nat}
    (h : KillAbove ls t f st) {l : Check.Local} (hl : ls[id]? = some l) (hlt : t < l.level) :
    KillAbove ls t f (st.set id false) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, h.2.2.1, fun hf => ?_, h.2.2.2.2⟩
  · rw [Flow.get_set] at hj
    split at hj
    · exact Bool.noConfusion hj
    · exact h.1 j hj
  · rw [Flow.get_set]
    split
    · subst j; have := hj l hl; omega
    · exact h.2.1 j hj
  · exact setAt_size_le _ _ _ _ _ (h.2.2.2.1 hf) (Array.getElem?_eq_some_iff.mp hl).1

/-- A dead frame node `KillAbove` keeps dead, in the same origins. -/
theorem KillAbove.stale {ls : Array Check.Local} {t : Int} {f st : Flow} {fr id : Nat}
    (h : KillAbove ls t f st) (hs : StaleF f fr id) : StaleF st fr id := by
  refine ⟨?_, ?_⟩
  · cases e : st.get fr
    · rfl
    · have := h.1 fr e; rw [hs.1] at this; cases this
  · show fr ∈ st.origins.getD id []
    rw [h.2.2.2.2]; exact hs.2

set_option maxHeartbeats 4000000 in
/-- `unwind`'s last loop, from `s` on the path `f` with the locals `e0` listed: the locals above
`t` are unowned (`KillAbove`), and each one in `sc` that `f` owns and must be destroyed is listed. -/
theorem qs_killAbove {t : Int} {sc : List Nat} {s : St} (f : Flow) (e0 : List Nat) :
    QS (forIn (List.range s.ctx.locals.size) (f, e0) fun id (b : Flow × List Nat) => do
        let c ← Check.getCtx
        if (c.locals.getD id default).level > t then do
          let l ← Check.local_ id
          let o ← Check.owes l
          if (sc.contains id && b.1.get id && o) = true then
            pure (ForInStep.yield (b.1.set id false, b.2 ++ [id]))
          else pure (ForInStep.yield (b.1.set id false, b.2))
        else pure (ForInStep.yield (b.1, b.2))) s fun r s' =>
      s' = s ∧ KillAbove s.ctx.locals t f r.1 ∧ (∀ x ∈ e0, x ∈ r.2) ∧
      ∀ id ∈ sc, t < lvlOf s id → f.get id = true →
        Check.mustDestroy s.prog (s.ctx.locals.getD id default).ty = true → id ∈ r.2 := by
  let I : List Nat → Flow × List Nat → Prop := fun pre b =>
    KillAbove s.ctx.locals t f b.1 ∧ (∀ x ∈ e0, x ∈ b.2) ∧ ∀ id ∈ sc, t < lvlOf s id → f.get id = true →
      Check.mustDestroy s.prog (s.ctx.locals.getD id default).ty = true →
        id ∈ b.2 ∨ (id ∉ pre ∧ b.1.get id = true)
  refine qs_mono (qs_forIn_pre I (fun _ _ => by no_tac) _ [] _ ?_ ?_) fun r s1 ⟨⟨hk, h0, he⟩, hs1⟩ =>
    ⟨hs1, hk, h0, fun id hid hlt hown hmd => ?_⟩
  · exact ⟨KillAbove.refl _ t f, fun _ h => h, fun id _ _ hown _ => .inr ⟨List.not_mem_nil, hown⟩⟩
  · intro id hid pre b ⟨hk, h0, he⟩
    have hsz : id < s.ctx.locals.size := List.mem_range.mp hid
    qs_bindc
    apply qs_getCtx
    intro _ _
    refine qs_ite (fun hlt => ?_) (fun hlt => ?_)
    · have hset : KillAbove s.ctx.locals t f (b.1.set id false) :=
        hk.set (l := s.ctx.locals[id]) (by simp [hsz])
          (by simpa [Array.getD_eq_getD_getElem?, hsz] using hlt)
      qs_bindc
      apply qs_local
      intro _ _
      qs_bindc
      apply qs_owes
      intro _ _
      refine qs_ite (fun hc => ?_) (fun hc => ?_)
      · apply qs_pure
        refine ⟨_, rfl, hset, fun x hx => List.mem_append_left _ (h0 x hx), fun j hj hlj hown hmd => ?_⟩
        rcases he j hj hlj hown hmd with h | ⟨hn, hg⟩
        · exact .inl (List.mem_append_left _ h)
        · by_cases hji : j = id
          · subst hji; exact .inl (List.mem_append_right _ (List.mem_singleton_self _))
          · refine .inr ⟨by simp [hn, hji], ?_⟩
            rw [Flow.get_set, ite_eq_right hji]; exact hg
      · apply qs_pure
        refine ⟨_, rfl, hset, h0, fun j hj hlj hown hmd => ?_⟩
        rcases he j hj hlj hown hmd with h | ⟨hn, hg⟩
        · exact .inl h
        · by_cases hji : j = id
          · subst hji
            exfalso; apply hc
            simp only [Bool.and_eq_true, List.contains_iff_mem]
            exact ⟨⟨hj, hg⟩, hmd⟩
          · refine .inr ⟨by simp [hn, hji], ?_⟩
            rw [Flow.get_set, ite_eq_right hji]; exact hg
    · apply qs_pure
      refine ⟨_, rfl, hk, h0, fun j hj hlj hown hmd => ?_⟩
      rcases he j hj hlj hown hmd with h | ⟨hn, hg⟩
      · exact .inl h
      · by_cases hji : j = id
        · subst hji; exact absurd hlj hlt
        · exact .inr ⟨by simp [hn, hji], hg⟩
  · rcases he id hid hlt hown hmd with h | ⟨hn, _⟩
    · exact h
    · exfalso
      have hsz : s.ctx.locals.size ≤ id := by simpa using hn
      have : s.ctx.locals.getD id default = default := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hsz]
      rw [this, md_default] at hmd; cases hmd

set_option maxHeartbeats 4000000 in
/-- A quiet `unwind` that crosses no guard changes no state; its path is the flow with the
locals above `t` unowned (`UnwState`), and lists each local in scope above `t` the flow owns that
must be destroyed (the path ends it owed: R-Edge). -/
theorem qs_unwind {blk : Expr → Check.M Check.Info} (fr_blk : ∀ e, Fr (blk e)) {t : Int} {s : St}
    (hnc : GuardsLe s t) :
    QS (Check.unwind blk t) s fun r s' => s' = s ∧ ∀ st e, r = .ok (st, e) →
      UnwState s.ctx s.flow t st ∧
      ∀ id ∈ scopeIds s.ctx, t < lvlOf s id → s.flow.get id = true →
        Check.mustDestroy s.prog (s.ctx.locals.getD id default).ty = true → id ∈ e := by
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
  refine qs_mono (qs_killAbove (sc := scopeIds s.ctx) _ []) fun r s1 ⟨hs1, hk, _, he⟩ _ _ => ?_
  subst s1
  refine qs_pure ⟨rfl, fun st e h => ?_⟩
  cases h
  exact ⟨⟨hk.1, fun id _ hl => hk.2.1 id hl, hk.2.2.1, fun hf _ => hk.2.2.2.1 hf, hk.2.2.2.2⟩, he⟩

theorem Flow.get_ge {f : Flow} {id : Nat} (h : f.owned.size ≤ id) : f.get id = false := by
  simp [Flow.get, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

set_option maxHeartbeats 4000000 in
/-- A quiet join of two live paths is no longer than the longer one. -/
theorem qs_mergeSize {a b : Flow} {line : Nat} {s : St} (hm : s.mute = 0) (ha : a.dead = false)
    (hb : b.dead = false) :
    QS (Check.mergePaths a b line) s fun j _ => j.owned.size ≤ max a.owned.size b.owned.size := by
  unfold Check.mergePaths
  simp only [ha, hb, Bool.false_eq_true, ite_false]
  qs_bindc
  apply qs_getCtx
  intro _ _
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_mono (qs_forIn_inv (fun (o : Flow) => o.owned.size ≤ max a.owned.size b.owned.size)
    (fun _ _ => by no_tac) (fun id hid o ho => ?_) (by simp)) fun r s1 ⟨hr, hs⟩ _ _ => ?_
  · have hlt : id < max a.owned.size b.owned.size := List.mem_range.mp hid
    have hset : (o.set id (a.get id && b.get id)).owned.size ≤ max a.owned.size b.owned.size :=
      setAt_size_le _ _ _ _ _ ho hlt
    try dsimp only
    split
    · qs_bindc
      refine qs_noop (by no_tac) ?_
      intro _ _
      split
      · qs_bindc
        apply qs_prog
        intro _ _
        qs_bindc
        · exact qs_errBlamed hm
      · exact qs_pure hset
    · exact qs_pure hset
  · subst s1
    qs_bind0
    · fr_tac
    · intro _; fr_tac
    refine qs_mono (qs_forIn_inv (fun (o : Flow) => o.owned.size ≤ max a.owned.size b.owned.size)
      (fun _ _ => by no_tac) (fun id _ o ho => by
        try dsimp only
        split
        · exact qs_pure ho
        · exact qs_pure ho) hr) fun r' s2 ⟨hr', _⟩ _ _ => ?_
    exact qs_pure hr'

theorem noop_mergeAborted (xs ys : List (Int × Flow)) (line : Nat) :
    NoOp (Check.mergeAborted xs ys line) := by
  unfold Check.mergeAborted; no_tac <;> (try intro _) <;> exact noop_pure _

set_option maxHeartbeats 4000000 in
/-- A quiet join of two live paths: ownership is the meet, and equal for must-destroy locals. -/
theorem qs_mergePaths {a b : Flow} {line : Nat} {s : St} (hm : s.mute = 0) (ha : a.dead = false)
    (hb : b.dead = false) :
    QS (Check.mergePaths a b line) s fun j s' => s' = s ∧ j.dead = false ∧
      (∀ id, j.get id = (a.get id && b.get id)) ∧
      ∀ (id : Nat) (l : Local), s.ctx.locals[id]? = some l → Check.mustDestroy s.prog l.ty = true →
        a.get id = b.get id := by
  refine qs_mono (qs_and (qs_noop_eq (noop_mergePaths a b line)) ?_) fun _ _ h => h
  unfold Check.mergePaths
  simp only [ha, hb, Bool.false_eq_true, ite_false]
  qs_bindc
  apply qs_getCtx
  intro _ _
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_mono (qs_forIn_pre (fun pre (o : Flow) => o.dead = false ∧
      (∀ id, o.get id = if id ∈ pre then (a.get id && b.get id) else false) ∧
      ∀ id ∈ pre, id < s.ctx.locals.size →
        Check.mustDestroy s.prog (s.ctx.locals.getD id default).ty = true → a.get id = b.get id)
      (fun _ _ => by no_tac) _ [] _ ⟨rfl, fun id => by simp [Flow.get], fun _ h => by simp at h⟩ ?_)
    fun r s1 ⟨⟨hd, hg, hmd⟩, hs⟩ _ _ => ?_
  · intro id _ pre o ⟨hd, hg, hmd⟩
    have step : (Check.mustDestroy s.prog (s.ctx.locals.getD id default).ty = true →
        id < s.ctx.locals.size → a.get id = b.get id) →
        ∃ b', ForInStep.yield (o.set id (a.get id && b.get id)) = .yield b' ∧
          b'.dead = false ∧
          (∀ j, b'.get j = if j ∈ pre ++ [id] then (a.get j && b.get j) else false) ∧
          ∀ j ∈ pre ++ [id], j < s.ctx.locals.size →
            Check.mustDestroy s.prog (s.ctx.locals.getD j default).ty = true → a.get j = b.get j := by
      intro hid
      refine ⟨_, rfl, hd, fun j => ?_, fun j hj hl hmdj => ?_⟩
      · rw [Flow.get_set]
        by_cases e : j = id
        · subst e; simp
        · rw [ite_eq_right e, hg j]; simp [e]
      · rcases List.mem_append.mp hj with hj | hj
        · exact hmd j hj hl hmdj
        · simp at hj; subst hj; exact hid hmdj hl
    try dsimp only
    split
    · qs_bindc
      refine qs_noop (by no_tac) ?_
      intro _ _
      split
      · qs_bindc
        apply qs_prog
        intro _ _
        qs_bindc
        · exact qs_errBlamed hm
      · rename_i hno
        refine qs_pure (step fun hmd' _ => absurd hmd' ?_)
        change ¬Check.mustDestroy s.prog (s.ctx.locals.getD id default).ty = true at hno
        exact hno
    · refine qs_pure (step fun _ hl => ?_)
      have := ‹¬_›
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_and] at this
      by_cases e : a.get id = b.get id
      · exact e
      · exact absurd hl (fun h => e (Decidable.byContradiction fun e' => absurd (this e') (by omega)))
  · subst s1
    qs_bind0
    · fr_tac
    · intro _; fr_tac
    refine qs_mono (qs_forIn_inv (fun (o : Flow) => o.dead = false ∧ ∀ id, o.get id = (a.get id && b.get id))
      (fun _ _ => by no_tac) (fun id _ o ⟨h1, h2⟩ => by
        try dsimp only
        split
        · exact qs_pure ⟨h1, fun id => (Flow.get_setOrig _ _ _ _).trans (h2 id)⟩
        · exact qs_pure ⟨h1, h2⟩) ⟨hd, fun id => ?_⟩) fun r' s2 ⟨⟨hd', hg'⟩, hs'⟩ _ _ => ?_
    · rw [hg id]
      split
      · rfl
      · rename_i hn
        simp only [List.nil_append, List.mem_range, Nat.not_lt] at hn
        rw [Flow.get_ge (Nat.max_le.mp hn).1]; rfl
    · subst s2
      exact qs_pure ⟨hd', hg', fun id l hl hmdl => by
        have hlt : id < s.ctx.locals.size := (Array.getElem?_eq_some_iff.mp hl).1
        have hgd : s.ctx.locals.getD id default = l := by
          simp [Array.getD_eq_getD_getElem?, hl]
        by_cases hin : id ∈ List.range (max a.owned.size b.owned.size)
        · exact hmd id (by simpa using hin) hlt (by rw [hgd]; exact hmdl)
        · simp only [List.mem_range, Nat.not_lt] at hin
          rw [Flow.get_ge (Nat.max_le.mp hin).1, Flow.get_ge (Nat.max_le.mp hin).2]⟩

set_option maxHeartbeats 4000000 in
/-- A quiet join of two live paths keeps what the first side's origins hold. -/
theorem qs_mergeOrig {a b : Flow} {line : Nat} {s : St} (hm : s.mute = 0) (ha : a.dead = false)
    (hb : b.dead = false) :
    QS (Check.mergePaths a b line) s fun j _ => ∀ id x, x ∈ a.orig id ∨ x ∈ b.orig id → x ∈ j.orig id := by
  unfold Check.mergePaths
  simp only [ha, hb, Bool.false_eq_true, ite_false]
  qs_bindc
  apply qs_getCtx
  intro _ _
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_mono (qs_forIn_inv (fun (_ : Flow) => True)
    (fun _ _ => by no_tac) (fun id _ o _ => ?_) trivial) fun r s1 ⟨_, hs⟩ _ _ => ?_
  · try dsimp only
    split
    · qs_bindc
      refine qs_noop (by no_tac) ?_
      intro _ _
      split
      · qs_bindc
        apply qs_prog
        intro _ _
        qs_bindc
        · exact qs_errBlamed hm
      · exact qs_pure trivial
    · exact qs_pure trivial
  · subst s1
    qs_bind0
    · fr_tac
    · intro _; fr_tac
    refine qs_mono (qs_forIn_pre (fun pre (o : Flow) => ∀ id ∈ pre, ∀ x, x ∈ a.orig id ∨ x ∈ b.orig id →
        x ∈ o.orig id)
      (fun _ _ => by no_tac) _ [] r (fun _ h => by simp at h) ?_) fun r' s2 ⟨hr', _⟩ _ _ => ?_
    · intro id _ pre o ho
      try dsimp only
      split
      · rename_i hne
        refine qs_pure ⟨_, rfl, fun id' hid' x hx => ?_⟩
        rw [Flow.orig_setOrig]
        split
        · rename_i e; subst e
          exact List.mem_eraseDups.mpr (List.mem_append.mpr hx)
        · rcases List.mem_append.mp hid' with h | h
          · exact ho id' h x hx
          · simp at h; contradiction
      · rename_i he
        refine qs_pure ⟨_, rfl, fun id' hid' x hx => ?_⟩
        rcases List.mem_append.mp hid' with h | h
        · exact ho id' h x hx
        · simp at h; subst h
          have : Check.uniq (a.orig id' ++ b.orig id') = [] := by simpa using he
          have hx' := List.mem_eraseDups.mpr (List.mem_append.mpr hx)
          unfold Check.uniq at this; rw [this] at hx'; cases hx'
    · refine qs_pure fun id x hx => ?_
      by_cases hin : id < max a.origins.size b.origins.size
      · exact hr' id (by simpa using hin) x hx
      · have ha0 : a.orig id = [] := by
          simp only [Check.Flow.orig, Array.getD_eq_getD_getElem?]
          rw [Array.getElem?_eq_none (by omega)]; rfl
        have hb0 : b.orig id = [] := by
          simp only [Check.Flow.orig, Array.getD_eq_getD_getElem?]
          rw [Array.getElem?_eq_none (by omega)]; rfl
        rw [ha0, hb0] at hx; simp at hx

theorem lookup_repl {g : Int × Flow → Int × Flow} {t : Int} {j : Flow}
    (hg : ∀ p : Int × Flow, g p = if p.1 = t then (t, j) else p) :
    ∀ (xs : List (Int × Flow)) (u : Int),
      (xs.map g).lookup u = if u = t then (xs.lookup t).map (fun _ => j) else xs.lookup u
  | [], u => by simp
  | (k, f) :: xs, u => by
    have ih := lookup_repl hg xs u
    rw [List.map_cons, hg]
    by_cases hk : k = t
    · subst hk
      simp only [ite_true]
      by_cases hu : u = k
      · subst hu; simp
      · have e : (u == k) = false := by simpa using hu
        rw [List.lookup_cons, List.lookup_cons, e, ih]; simp only [hu, ite_false]
        rw [List.lookup_cons, e]
    · simp only [hk, ite_false]
      by_cases hu : u = t
      · subst hu
        have e : (u == k) = false := by simpa using Ne.symm hk
        rw [List.lookup_cons, List.lookup_cons, e, ih]
      · rw [List.lookup_cons, List.lookup_cons, ih]; simp only [hu, ite_false]
        rw [List.lookup_cons]

theorem lookup_snoc {xs : List (Int × Flow)} {t : Int} {fb : Flow} (h : xs.lookup t = none) (u : Int) :
    (xs ++ [(t, fb)]).lookup u = if u = t then some fb else xs.lookup u := by
  induction xs with
  | nil =>
    by_cases hu : u = t
    · simp [hu]
    · have : (u == t) = false := by simpa using hu
      simp [hu]
  | cons p xs ih =>
    obtain ⟨k, f⟩ := p
    rw [List.lookup_cons] at h
    rw [List.cons_append, List.lookup_cons, List.lookup_cons]
    cases hkt : (t == k)
    · rw [hkt] at h
      cases e : (u == k)
      · exact ih h
      · have : u ≠ t := by
          intro e'; subst e'; rw [e] at hkt; exact Bool.noConfusion hkt
        simp [this]
    · rw [hkt] at h; simp at h

/-! ## `mergePaths` -/

/-- What a quiet `mergePaths a b` returns, from a state `s`. -/
def SeqMerge (s : St) (a b j : Flow) : Prop :=
  (a.dead = true ∧ j = b) ∨ (a.dead = false ∧ b.dead = true ∧ j = a) ∨
  (a.dead = false ∧ b.dead = false ∧ j.dead = false ∧ (∀ id, j.get id = (a.get id && b.get id)) ∧
    (∀ (id : Nat) (l : Local), s.ctx.locals[id]? = some l → Check.mustDestroy s.prog l.ty = true →
      a.get id = b.get id) ∧ j.owned.size ≤ max a.owned.size b.owned.size ∧
    ∀ id x, x ∈ a.orig id ∨ x ∈ b.orig id → x ∈ j.orig id)

theorem seq_qs_merge {a b : Flow} {line : Nat} {s : St} (hm : s.mute = 0) :
    QS (Check.mergePaths a b line) s fun j s' => s' = s ∧ SeqMerge s a b j := by
  cases ha : a.dead
  · cases hb : b.dead
    · refine qs_mono (qs_and (qs_and (qs_mergePaths hm ha hb) (qs_mergeSize hm ha hb))
          (qs_mergeOrig hm ha hb))
        fun j s' ⟨⟨⟨hs, hd, hg, hmd⟩, hsz⟩, ho⟩ => ⟨hs, Or.inr (Or.inr ⟨ha, hb, hd, hg, hmd, hsz, ho⟩)⟩
    · unfold Check.mergePaths
      simp only [ha, hb, Bool.false_eq_true, ite_false, ite_true]
      exact qs_pure ⟨rfl, Or.inr (Or.inl ⟨ha, hb, rfl⟩)⟩
  · unfold Check.mergePaths
    simp only [ha, ite_true]
    exact qs_pure ⟨rfl, Or.inl ⟨ha, rfl⟩⟩

theorem seq_merge_run {a b j : Flow} {l : Nat} {S : St} (h : (Check.mergePaths a b l).run S = (j, S))
    (hm : S.mute = 0) : SeqMerge S a b j := by
  have hq := seq_qs_merge (a := a) (b := b) (line := l) hm
  unfold QS at hq; rw [h] at hq; exact (hq rfl).2

theorem SeqMerge.and {s : St} {a b j : Flow} (h : SeqMerge s a b j) {id : Nat}
    (ha : a.get id = true) (hb : b.get id = true) : j.get id = true := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, hg, _⟩
  · exact hb
  · exact ha
  · rw [hg, ha, hb]; rfl

theorem SeqMerge.eq {s : St} {a b j : Flow} (h : SeqMerge s a b j) {id : Nat}
    (he : a.get id = b.get id) : j.get id = b.get id := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, hg, _⟩
  · rfl
  · exact he
  · rw [hg, he]; cases b.get id <;> rfl

/-- A join leaves unowned a local both sides leave unowned. -/
theorem SeqMerge.unown {s : St} {a b j : Flow} (h : SeqMerge s a b j) {id : Nat}
    (ha : a.get id = false) (hb : b.get id = false) : j.get id = false := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, hg, _⟩
  · exact hb
  · exact ha
  · rw [hg, ha]; rfl

theorem SeqMerge.size {s : St} {a b j : Flow} (h : SeqMerge s a b j) :
    j.owned.size ≤ max a.owned.size b.owned.size := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, hs, _⟩
  · exact Nat.le_max_right _ _
  · exact Nat.le_max_left _ _
  · exact hs

/-- A join keeps a dead frame node both sides have. -/
theorem SeqMerge.stale {s : St} {a b j : Flow} {fr id : Nat} (h : SeqMerge s a b j)
    (ha : StaleF a fr id) (hb : StaleF b fr id) : StaleF j fr id := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, hg, _, _, ho⟩
  · exact hb
  · exact ha
  · exact ⟨by rw [hg, ha.1]; rfl, ho id fr (.inl ha.2)⟩

/-- A join holds the origins of its first side, when live (decision 2482). -/
theorem SeqMerge.orig_l {s : St} {a b j : Flow} (h : SeqMerge s a b j) (ha : a.dead = false) :
    ∀ id x, x ∈ a.orig id → x ∈ j.orig id := by
  rcases h with ⟨hd, -⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, ho⟩
  · rw [ha] at hd; cases hd
  · exact fun _ _ h => h
  · exact fun id x hx => ho id x (.inl hx)

/-- A join holds the origins of its second side, when live (decision 2482). -/
theorem SeqMerge.orig_r {s : St} {a b j : Flow} (h : SeqMerge s a b j) (hb : b.dead = false) :
    ∀ id x, x ∈ b.orig id → x ∈ j.orig id := by
  rcases h with ⟨_, rfl⟩ | ⟨_, hd, -⟩ | ⟨_, _, _, _, _, _, ho⟩
  · exact fun _ _ h => h
  · rw [hb] at hd; cases hd
  · exact fun id x hx => ho id x (.inr hx)

/-- A join with a dead first side is its second side (decision 2482). -/
theorem SeqMerge.eq_of_dead {s : St} {a b j : Flow} (h : SeqMerge s a b j) (ha : a.dead = true) :
    j = b := by
  rcases h with ⟨_, rfl⟩ | ⟨hd, -⟩ | ⟨hd, -⟩
  · rfl
  · rw [ha] at hd; cases hd
  · rw [ha] at hd; cases hd

set_option maxHeartbeats 4000000 in
/-- A quiet `mergeAborted` of one path: the entry at `t` is the path, or its join with the one
recorded there (`SeqMerge`: a dead side is no path); every other entry is unchanged. -/
theorem qs_mergeAborted {xs : List (Int × Flow)} {t : Int} {fb : Flow} {line : Nat} {s : St}
    (hm : s.mute = 0) :
    QS (Check.mergeAborted xs [(t, fb)] line) s fun out s' => s' = s ∧
      (∀ u, u ≠ t → out.lookup u = xs.lookup u) ∧
      ((xs.lookup t = none ∧ out.lookup t = some fb) ∨
        ∃ F0 F, xs.lookup t = some F0 ∧ out.lookup t = some F ∧ SeqMerge s F0 fb F) := by
  refine qs_mono (qs_and (qs_noop_eq (noop_mergeAborted _ _ line)) ?_) fun _ _ h => h
  unfold Check.mergeAborted
  simp only [List.forIn_cons, List.forIn_nil]
  split
  · rename_i fa hfa
    simp only [bind_assoc, pure_bind]
    qs_bind0
    · fr_tac
    · intro _; fr_tac
    refine qs_mono (seq_qs_merge hm) fun j s1 ⟨hs, hj⟩ _ _ => ?_
    subst s1
    refine qs_pure ?_
    have hl := lookup_repl (g := fun x => if (x.fst == t) = true then (t, j) else (x.fst, x.snd))
      (t := t) (j := j) (fun p => by cases p; simp) xs
    refine ⟨fun u hu => ?_, .inr ⟨fa, j, hfa, ?_, hj⟩⟩
    · rw [hl u, ite_eq_right hu]
    · rw [hl t, hfa]; simp
  · rename_i hn
    simp only [pure_bind]
    refine qs_pure ⟨fun u hu => ?_, .inl ⟨hn, ?_⟩⟩
    · rw [lookup_snoc hn, ite_eq_right hu]
    · rw [lookup_snoc hn]; simp

/-- The entry `mergeAborted` leaves at `t` for a live path `fb`: live, owning only what `fb` owns,
and as `fb` does a must-destroy local, holding `fb`'s origins (decision 2482). -/
theorem merge_rec_live {s : St} {xs out : List (Int × Flow)} {t : Int} {fb : Flow}
    (hb : fb.dead = false)
    (hat : (xs.lookup t = none ∧ out.lookup t = some fb) ∨
      ∃ F0 F, xs.lookup t = some F0 ∧ out.lookup t = some F ∧ SeqMerge s F0 fb F) :
    ∃ F, out.lookup t = some F ∧ F.dead = false ∧ (∀ id, F.get id = true → fb.get id = true) ∧
      (∀ (id : Nat) (l : Local), s.ctx.locals[id]? = some l → Check.mustDestroy s.prog l.ty = true →
        F.get id = fb.get id) ∧ ∀ id x, x ∈ fb.orig id → x ∈ F.orig id := by
  rcases hat with ⟨-, hF⟩ | ⟨F0, F, -, hF, hj⟩
  · exact ⟨fb, hF, hb, fun _ h => h, fun _ _ _ _ => rfl, fun _ _ h => h⟩
  · refine ⟨F, hF, ?_, fun id h => ?_, fun id l hl hmd => ?_, hj.orig_r hb⟩ <;>
      rcases hj with ⟨_, rfl⟩ | ⟨_, hb', _⟩ | ⟨_, _, hd, hg, hmd', _⟩
    all_goals first | (rw [hb] at hb'; cases hb') | skip
    · exact hb
    · exact hd
    · exact h
    · rw [hg] at h; simp only [Bool.and_eq_true] at h; exact h.2
    · rfl
    · rw [hg, hmd' id l hl hmd]; cases fb.get id <;> rfl

/-- Every entry `mergeAborted` had is still there; a live one stays live, owning no more, as
before a must-destroy local, and its origins only grown: a dead path joined to it is no path. -/
theorem merge_ext {s : St} {xs out : List (Int × Flow)} {t : Int} {fb : Flow}
    (hne : ∀ u, u ≠ t → out.lookup u = xs.lookup u)
    (hat : (xs.lookup t = none ∧ out.lookup t = some fb) ∨
      ∃ F0 F, xs.lookup t = some F0 ∧ out.lookup t = some F ∧ SeqMerge s F0 fb F) :
    ∀ u F0, xs.lookup u = some F0 → ∃ F', out.lookup u = some F' ∧ (F0.dead = false →
      F'.dead = false ∧ (∀ id, F'.get id = true → F0.get id = true) ∧
      (∀ (id : Nat) (l : Local), s.ctx.locals[id]? = some l → Check.mustDestroy s.prog l.ty = true →
        F'.get id = F0.get id) ∧ ∀ id x, x ∈ F0.orig id → x ∈ F'.orig id) := by
  intro u F0 hF0
  by_cases hu : u = t
  · subst hu
    rcases hat with ⟨hn, -⟩ | ⟨F1, F, h1, hF, hj⟩
    · rw [hn] at hF0; cases hF0
    · rw [h1] at hF0; cases hF0
      refine ⟨F, hF, fun hd0 => ⟨?_, fun id h => ?_, fun id l hl hmd => ?_, hj.orig_l hd0⟩⟩ <;>
        rcases hj with ⟨hd, -⟩ | ⟨_, _, rfl⟩ | ⟨_, _, hd, hg, hmd', _⟩
      all_goals first | (rw [hd0] at hd; cases hd) | skip
      · exact hd0
      · exact hd
      · exact h
      · rw [hg] at h; simp only [Bool.and_eq_true] at h; exact h.1
      · rfl
      · rw [hg, ← hmd' id l hl hmd, Bool.and_self]
  · exact ⟨F0, by rw [hne u hu]; exact hF0,
      fun hd0 => ⟨hd0, fun _ h => h, fun _ _ _ _ => rfl, fun _ _ h => h⟩⟩

/-- Every entry `mergeAborted` leaves: one it had, or at `t` the path or its join with one it had. -/
theorem merge_out {s : St} {xs out : List (Int × Flow)} {t : Int} {fb : Flow}
    (hne : ∀ u, u ≠ t → out.lookup u = xs.lookup u)
    (hat : (xs.lookup t = none ∧ out.lookup t = some fb) ∨
      ∃ F0 F, xs.lookup t = some F0 ∧ out.lookup t = some F ∧ SeqMerge s F0 fb F) :
    ∀ u F, out.lookup u = some F → (u ≠ t ∧ xs.lookup u = some F) ∨
      (u = t ∧ ((xs.lookup t = none ∧ F = fb) ∨ ∃ F0, xs.lookup t = some F0 ∧ SeqMerge s F0 fb F)) := by
  intro u F hF
  by_cases hu : u = t
  · subst hu
    rcases hat with ⟨hn, h⟩ | ⟨F0, F', h0, h, hj⟩
    · rw [h] at hF; cases hF; exact .inr ⟨rfl, .inl ⟨hn, rfl⟩⟩
    · rw [h] at hF; cases hF; exact .inr ⟨rfl, .inr ⟨F0, h0, hj⟩⟩
  · exact .inl ⟨hu, by rw [← hne u hu]; exact hF⟩

/-- A loop over pairs of an abort level and a value whose steps all continue, each extending `R` by
the level. -/
theorem qs_forIn_steps2 {β : Type} {B : Int × β → PUnit → Check.M (ForInStep PUnit)}
    {R : List Int → St → Prop} (hfr : ∀ a b, Fr (B a b))
    (hstep : ∀ a done s1, R done s1 → QS (B a ⟨⟩) s1 fun r s2 => r = .yield ⟨⟩ ∧ R (done ++ [a.1]) s2) :
    ∀ (ts : List (Int × β)) (done : List Int) (s1 : St), R done s1 →
      QS (forIn ts ⟨⟩ B) s1 fun _ s' => R (done ++ ts.map (·.1)) s'
  | [], done, s1, h => by simpa using qs_pure (s := s1) (P := fun _ s' => R done s') h
  | t :: ts, done, s1, h => by
    rw [List.forIn_cons]
    refine qs_bind (hfr t ⟨⟩) (fun r => ?_) (qs_mono (hstep t done s1 h) fun r s2 ⟨hr, h2⟩ _ => ?_)
    · cases r with
      | done => exact fr_pure _
      | yield => exact fr_forIn fun a b => hfr a b
    · subst hr
      simpa using qs_forIn_steps2 hfr hstep ts (done ++ [t.1]) s2 h2

/-- `WInv` after a change of the recorded abort paths only. -/
theorem WInv.of_aborted {p : Program} {s s' : St} (h : WInv p s) (hk : Keeps s s')
    (hc : s'.ctx = s.ctx) (hf : s'.flow = s.flow)
    (hkeys : ∀ u F, s'.aborted.lookup u = some F → u ∈ s.ctx.withs)
    (hpend : ∀ u F, s'.aborted.lookup u = some F → ∀ id ∈ s.ctx.pending, lvlOf s id ≤ u →
      F.get id = s.flow.get id)
    (hsz : ∀ u F, s'.aborted.lookup u = some F → F.owned.size ≤ s.ctx.locals.size)
    (hgen : ∀ u F, s'.aborted.lookup u = some F → ∀ j < s.ctx.locals.size,
      (s.ctx.locals.getD j default).kind = .generation → F.get j = false) :
    WInv p s' := by
  have h0 := h.of_same (s' := { s' with aborted := s.aborted })
    ⟨⟨hk.diags, hk.uid, hk.mute, hk.prog, hk.known, hk.diverging, hk.reached⟩, hc, hf, rfl⟩
  exact ⟨{ h0.toWInv0 with
    abKeys := fun u F hF => by rw [hc]; exact hkeys u F hF
    abPend := fun u F hF id hid hlv => by
      rw [hc] at hid; rw [lvlOf_of_ctx hc] at hlv; rw [hf]; exact hpend u F hF id hid hlv
    abSz := fun u F hF => by rw [hc]; exact hsz u F hF
    genU := fun j hj hk => by
      rw [hc] at hj hk
      obtain ⟨a, b, -⟩ := h.genU j hj hk
      exact ⟨by rw [hc]; exact a, by rw [hf]; exact b, fun u F hF => hgen u F hF j hj hk⟩ },
    h.stack.of_ctx hc⟩

end KW.Refine
