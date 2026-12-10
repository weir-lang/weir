/-
The relation under a guard's view (`Ctx.view`: what `g` runs in) and under its hold (`Ctx.hold`:
what `x` runs in), for the `x on_abort { g }` case of the expression simulation.
-/
module

public import KW.Refine.SimSeqLv
public import KW.Refine.Imm

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- The levels a guard's view keeps reachable (G2 (a)): the levels the names `H` find, and every
level the borrows they find reach (`guardNames` by level). -/
def guardLvls (Γ : W2.Ctx) (H : List String) : List Nat :=
  H.filterMap Γ.lvl ++ H.flatMap fun y => match Γ.find y with
    | some (.ref r) => (Γ.reach r.os).filterMap fun o => match o with
      | .loc n => some n
      | _ => none
    | _ => []

/-- The mask of `Γ.view H` (replaces the name-based one): a local is masked by name (the view
disowns it), a borrow by level (`K`, the levels the guard reaches: a borrow whose name the guard
shares but that it cannot reach stays masked). -/
def viewMk (H : List String) (K : List Nat) : W2.Ctx → List Bool → List Bool
  | (y, .loc _ _) :: Γ, b :: mk => (b || !H.contains y) :: viewMk H K Γ mk
  | (_, .ref _) :: Γ, b :: mk => (b || !K.contains Γ.length) :: viewMk H K Γ mk
  | _ :: Γ, b :: mk => b :: viewMk H K Γ mk
  | _, mk => mk

/-- Origins are among what they reach. -/
theorem gl_os_reach (Γ : W2.Ctx) (os : List W2.Node) : os ⊆ Γ.reach os := by
  intro o ho
  unfold W2.Ctx.reach
  cases Γ.length with
  | zero => exact ho
  | succ k => exact List.mem_append_left _ ho

/-- The name at the top level of a context. -/
theorem gl_nameAt_top (a : String × W2.Entry) (Γ : W2.Ctx) : nameAt (a :: Γ) Γ.length = some a.1 := by
  simp [nameAt]

theorem gl_nameAt_lt {a : String × W2.Entry} {Γ : W2.Ctx} {n : Nat} (h : n < Γ.length) :
    nameAt (a :: Γ) n = nameAt Γ n := by
  unfold nameAt
  rw [List.reverse_cons, List.getElem?_append_left (by simpa using h)]

theorem gl_nameAt_lt_of {Γ : W2.Ctx} {n : Nat} {y : String} (h : nameAt Γ n = some y) :
    n < Γ.length := by
  unfold nameAt at h
  rcases Nat.lt_or_ge n Γ.length with hc | hc
  · exact hc
  · rw [List.getElem?_eq_none (by simpa using hc)] at h; cases h

/-- A name's level is below the context's length. -/
theorem gl_lvl_lt {x : String} : ∀ {Γ : W2.Ctx} {n : Nat}, Γ.lvl x = some n → n < Γ.length
  | [], _, h => by simp [W2.Ctx.lvl] at h
  | (y, e) :: Γ, n, h => by
    rw [KW.Soundness.Ctx.lvl_cons] at h
    split at h
    · cases h; simp
    · have := gl_lvl_lt h; simp; omega

/-- The name at a name's level is that name. -/
theorem gl_nameAt_lvl {x : String} : ∀ {Γ : W2.Ctx} {n : Nat}, Γ.lvl x = some n → nameAt Γ n = some x
  | [], _, h => by simp [W2.Ctx.lvl] at h
  | (y, e) :: Γ, n, h => by
    rw [KW.Soundness.Ctx.lvl_cons] at h
    split at h
    · rename_i hy; cases h; subst hy; exact gl_nameAt_top _ _
    · rw [gl_nameAt_lt (gl_lvl_lt h)]; exact gl_nameAt_lvl h

/-- `find` sees the entry at the name's level. -/
theorem gl_find_lvl {x : String} : ∀ {Γ : W2.Ctx} {n : Nat}, Γ.lvl x = some n → Γ.find x = Γ.ent n
  | [], _, h => by simp [W2.Ctx.lvl] at h
  | (y, e) :: Γ, n, h => by
    rw [KW.Soundness.Ctx.lvl_cons] at h
    by_cases hy : y = x
    · subst hy
      rw [ite_eq_left rfl] at h; cases h
      simp [W2.Ctx.find, ent_cons_top]
    · rw [ite_eq_right hy] at h
      have hyx : (y == x) = false := by simpa using hy
      simp only [W2.Ctx.find, hyx, Bool.false_eq_true, ite_false]
      rw [ent_cons_lt (gl_lvl_lt h)]; exact gl_find_lvl h

/-- A level the guard's view keeps names, where the context has a name there, one `guardNames`
keeps (G2 (a); a borrow may name a level the context has no name at, so not `∃ y`). -/
theorem guardLvls_names {Γ : W2.Ctx} {G : List String} {n : Nat} (h : n ∈ guardLvls Γ G) :
    ∀ y, nameAt Γ n = some y → (W2.guardNames Γ G).contains y = true := by
  intro y hy
  simp only [guardLvls, List.mem_append, List.mem_filterMap, List.mem_flatMap] at h
  simp only [W2.guardNames, List.contains_iff_mem, List.mem_append, List.mem_flatMap]
  rcases h with ⟨x, hx, hl⟩ | ⟨x, hx, hm⟩
  · rw [gl_nameAt_lvl hl] at hy; cases hy; exact .inl hx
  · refine .inr ⟨x, hx, ?_⟩
    revert hm
    generalize Γ.find x = e
    intro hm
    cases e with
    | none => simp at hm
    | some e =>
      cases e
      case ref r =>
        obtain ⟨o, ho, he⟩ := List.mem_filterMap.mp hm
        refine List.mem_filterMap.mpr ⟨o, ho, ?_⟩
        cases o
        case loc m => simp only [Option.some.injEq] at he; subst he; exact hy
        all_goals simp at he
      all_goals simp at hm

/-- A context hypothesis on `K` for `a :: Γ` holds for `Γ`. -/
theorem gl_hK_tail {a : String × W2.Entry} {Γ : W2.Ctx} {H : List String} {K : List Nat}
    (hK : ∀ n ∈ K, ∀ y, nameAt (a :: Γ) n = some y → H.contains y = true) :
    ∀ n ∈ K, ∀ y, nameAt Γ n = some y → H.contains y = true :=
  fun n hn y hy => hK n hn y (by rw [gl_nameAt_lt (gl_nameAt_lt_of hy)]; exact hy)

/-- The view under the level-based mask: a level in `K` is one whose name `H` keeps, so an
unmasked borrow is never one the view killed (G2 (a)). -/
theorem CorrN.view {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} (H : List String)
    (K : List Nat) (hK : ∀ n ∈ K, ∀ y, nameAt Γ n = some y → H.contains y = true)
    (h : CorrN p s f G X ν cm bs Γ mk)
    (hns : ∀ y hn fs, (y, W2.Entry.selfS hn (some fs)) ∈ Γ → False) :
    CorrN p s f G X ν cm bs (Γ.view H) (viewMk H K Γ mk) := by
  revert hK hns
  induction h with
  | nil => intro _ _; exact .nil _
  | @loc _ x _ _ _ _ _ _ h1 h2 h3 h4 h5 _ ih =>
    intro hK hns
    have ih := ih (gl_hK_tail hK) fun y hn fs hm => hns y hn fs (List.mem_cons_of_mem _ hm)
    rw [W2.Ctx.view_cons]
    by_cases hx : H.contains x = true
    · simp only [hx, ite_true, viewMk, Bool.not_true, Bool.or_false]
      exact .loc h1 h2 h3 h4 h5 ih
    · simp only [hx, Bool.false_eq_true, ite_false, viewMk, W2.Entry.disown]
      simp only [Bool.not_false, Bool.or_true]
      exact .masked h1 h2 ih
  | masked h1 h2 _ ih =>
    intro hK hns
    have ih := ih (gl_hK_tail hK) fun y hn fs hm => hns y hn fs (List.mem_cons_of_mem _ hm)
    rw [W2.Ctx.view_cons]
    simp only [viewMk, Bool.true_or]
    split <;> exact .masked h1 h2 ih
  | held h1 h2 h3 _ ih =>
    intro hK hns
    have ih := ih (gl_hK_tail hK) fun y hn fs hm => hns y hn fs (List.mem_cons_of_mem _ hm)
    rw [W2.Ctx.view_cons]
    split <;> exact .held h1 h2 h3 ih
  | cap h1 h2 h3 _ ih =>
    intro hK hns
    have ih := ih (gl_hK_tail hK) fun y hn fs hm => hns y hn fs (List.mem_cons_of_mem _ hm)
    rw [W2.Ctx.view_cons]
    split <;> exact .cap h1 h2 h3 ih
  | @inst _ _ _ _ i _ Γ0 _ h1 h2 h3 h4 h5 h6 _ ih =>
    intro hK hns
    have ih := ih (gl_hK_tail hK) fun y hn fs hm => hns y hn fs (List.mem_cons_of_mem _ hm)
    rw [W2.Ctx.view_cons]
    have h5' := instReach_names (Γ' := Γ0.view H) (by simp [W2.Ctx.view]) h5
    have h6' := h6.names (Γ' := Γ0.view H) (by simp [W2.Ctx.view])
    split <;> exact .inst h1 h2 h3 h4 h5' h6' ih
  | self h1 h2 _ ih =>
    intro hK hns
    have ih := ih (gl_hK_tail hK) fun y hn fs hm => hns y hn fs (List.mem_cons_of_mem _ hm)
    rw [W2.Ctx.view_cons]
    split <;> exact .self h1 h2 ih
  | @selfS _ _ hn own _ _ _ h1 h2 h3 _ ih =>
    intro hK hns
    have ih := ih (gl_hK_tail hK) fun y hn fs hm => hns y hn fs (List.mem_cons_of_mem _ hm)
    rw [W2.Ctx.view_cons]
    cases own with
    | none => split <;> exact .selfS h1 h2 h3 ih
    | some fs => exact (hns _ hn fs List.mem_cons_self).elim
  | @ref _ x _ r b _ Γ0 _ h1 h2 h3 h4 _ ih =>
    intro hK hns
    have ih := ih (gl_hK_tail hK) fun y hn fs hm => hns y hn fs (List.mem_cons_of_mem _ hm)
    rw [W2.Ctx.view_cons]
    simp only [viewMk]
    by_cases hk : K.contains Γ0.length = true
    · have hx : H.contains x = true :=
        hK _ (by simpa using hk) x (gl_nameAt_top (x, .ref r) Γ0)
      simp only [hx, hk, ite_true, Bool.not_true, Bool.or_false]
      exact .ref h1 h2 h3 h4 ih
    · simp only [Bool.not_eq_true] at hk
      simp only [hk, Bool.not_false, Bool.or_true]
      split
      · exact .ref h1 h2 h3 ⟨h4.1, h4.2.1, h4.2.2.1, (fun hb => nomatch hb), h4.2.2.2.2⟩ ih
      · simp only [W2.Entry.disown, h3.2, Bool.false_eq_true, ite_false]
        exact .ref h1 h2
          ⟨fun n hn => by simp [W2.RefE.kill] at hn; subst hn; trivial, h3.2⟩
          (PhiRef.kill _ fun hb => nomatch hb) ih

theorem corr_view {p : Program} {s : St} {f : Flow} {G' : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} (G : List String)
    (h : Corr p s f G' cm bs Γ mk)
    (hns : ∀ y hn fs, (y, W2.Entry.selfS hn (some fs)) ∈ Γ → False) :
    Corr p s f G' cm bs (Γ.view (W2.guardNames Γ G)) (viewMk (W2.guardNames Γ G) (guardLvls Γ G) Γ mk) := by
  have hn : nuOf bs (Γ.view (W2.guardNames Γ G)) = nuOf bs Γ :=
    nuOf_names bs (by simp [W2.Ctx.view, Function.comp_def])
  unfold Corr; rw [hn]
  exact CorrN.view _ _ (fun _ hn => guardLvls_names hn) h hns

/-- `view_named` for any `H` and `K`: a name `H` keeps whose level `K` keeps. -/
theorem gl_view_named {H : List String} {K : List Nat} {x : String} (hx : H.contains x = true) :
    ∀ {Γ : W2.Ctx} {mk : List Bool}, (∀ n, Γ.lvl x = some n → K.contains n = true) →
    maskOf (Γ.view H) (viewMk H K Γ mk) x = maskOf Γ mk x ∧ (Γ.view H).find x = Γ.find x
  | [], mk, _ => by cases mk <;> simp [W2.Ctx.view, viewMk, maskOf, W2.Ctx.find]
  | (y, e) :: Γ, mk, hK => by
    rw [W2.Ctx.view_cons]
    by_cases hy : y = x
    · subst hy
      have hk : K.contains Γ.length = true := hK _ (by rw [KW.Soundness.Ctx.lvl_cons, ite_eq_left rfl])
      have hx' : y ∈ H := by simpa using hx
      have hk' : Γ.length ∈ K := by simpa using hk
      cases mk with
      | nil => cases e <;> simp [viewMk, maskOf, W2.Ctx.find, hx']
      | cons b mk => cases e <;> simp [viewMk, maskOf, W2.Ctx.find, hx', hk']
    · have hyx : (y == x) = false := by simpa using hy
      have hK' : ∀ n, W2.Ctx.lvl Γ x = some n → K.contains n = true := fun n hn =>
        hK n (by rw [KW.Soundness.Ctx.lvl_cons, ite_eq_right hy]; exact hn)
      cases mk with
      | nil =>
        have := (@gl_view_named H K x hx Γ [] hK').2
        split <;> simp_all [viewMk, maskOf, W2.Ctx.find]
      | cons b mk =>
        obtain ⟨h1, h2⟩ := @gl_view_named H K x hx Γ mk hK'
        split <;> cases e <;> simp only [viewMk, maskOf, W2.Ctx.find, hyx, Bool.false_eq_true,
          ite_false, h1, h2, and_self]

/-- A name the guard names finds what it found before the view, unmasked as before. -/
theorem view_named {Γ : W2.Ctx} {mk : List Bool} {G : List String} {x : String} (hx : x ∈ G) :
    maskOf (Γ.view (W2.guardNames Γ G)) (viewMk (W2.guardNames Γ G) (guardLvls Γ G) Γ mk) x = maskOf Γ mk x ∧
      (Γ.view (W2.guardNames Γ G)).find x = Γ.find x :=
  gl_view_named (by simp [W2.guardNames, hx]) fun n hn => by
    simp only [guardLvls, List.contains_iff_mem, List.mem_append, List.mem_filterMap]
    exact .inl ⟨x, hx, hn⟩

/-- The bit `viewMk` adds to the entry `(y, e)` at level `n`. -/
def gl_ebit (H : List String) (K : List Nat) (y : String) (e : W2.Entry) (n : Nat) : Bool :=
  match e with
  | .loc _ _ => !H.contains y
  | .ref _ => !K.contains n
  | _ => false

/-- The bit `viewMk` adds at level `n`. -/
def gl_vbit (H : List String) (K : List Nat) (Γ : W2.Ctx) (n : Nat) : Bool :=
  match Γ.reverse[n]? with
  | some (y, e) => gl_ebit H K y e n
  | none => false

theorem gl_viewMk_len (H : List String) (K : List Nat) :
    ∀ (Γ : W2.Ctx) (mk : List Bool), mk.length = Γ.length → (viewMk H K Γ mk).length = mk.length
  | [], [], _ => rfl
  | (_, e) :: Γ, _ :: mk, hl => by
    have := gl_viewMk_len H K Γ mk (by simpa using hl)
    cases e <;> simp [viewMk, this]

theorem gl_maskAt_ge {mk : List Bool} {n : Nat} (h : mk.length ≤ n) : maskAt mk n = false := by
  unfold maskAt
  rw [List.getElem?_eq_none (by simpa using h)]
  rfl

theorem gl_maskAt_viewMk (H : List String) (K : List Nat) :
    ∀ (Γ : W2.Ctx) (mk : List Bool), mk.length = Γ.length → ∀ n,
      maskAt (viewMk H K Γ mk) n = (maskAt mk n || gl_vbit H K Γ n)
  | [], [], _, n => by simp [viewMk, maskAt, gl_vbit]
  | (y, e) :: Γ, b :: mk, hl, n => by
    have hl' : mk.length = Γ.length := by simpa using hl
    have ih := gl_maskAt_viewMk H K Γ mk hl'
    have hvl := gl_viewMk_len H K Γ mk hl'
    have hv : ∀ c, maskAt (c :: viewMk H K Γ mk) n =
        if n < Γ.length then maskAt (viewMk H K Γ mk) n else if n = Γ.length then c else false := by
      intro c
      split
      · exact maskAt_cons_lt (by omega)
      · split
        · subst_vars; rw [← hl', ← hvl]; exact maskAt_cons_top _ _
        · exact gl_maskAt_ge (by simp; omega)
    have hm : maskAt (b :: mk) n =
        if n < Γ.length then maskAt mk n else if n = Γ.length then b else false := by
      split
      · exact maskAt_cons_lt (by omega)
      · split
        · subst_vars; rw [← hl']; exact maskAt_cons_top _ _
        · exact gl_maskAt_ge (by simp; omega)
    have hb : gl_vbit H K ((y, e) :: Γ) n =
        if n < Γ.length then gl_vbit H K Γ n else if n = Γ.length then gl_ebit H K y e n
        else false := by
      unfold gl_vbit
      rw [List.reverse_cons]
      by_cases h1 : n < Γ.length
      · rw [ite_eq_left h1, List.getElem?_append_left (by simpa using h1)]
      · rw [ite_eq_right h1]
        by_cases h2 : n = Γ.length
        · subst h2
          rw [ite_eq_left rfl, List.getElem?_append_right (by simp)]
          simp only [List.length_reverse, Nat.sub_self, List.getElem?_cons_zero]
        · rw [ite_eq_right h2, List.getElem?_eq_none (by simp; omega)]
    rw [hm, hb]
    cases e <;> simp only [viewMk] <;> rw [hv, ih] <;> by_cases h1 : n < Γ.length <;>
      by_cases h2 : n = Γ.length <;> simp [h1, h2, gl_ebit]

theorem gl_ent_view (Γ : W2.Ctx) (H : List String) (n : Nat) :
    (Γ.view H).ent n = (Γ.reverse[n]?).map fun a => if H.contains a.1 then a.2 else a.2.disown := by
  unfold W2.Ctx.ent W2.Ctx.view
  rw [← List.map_reverse, List.getElem?_map, Option.map_map]; rfl

theorem gl_disown_ref {e : W2.Entry} {r' : W2.RefE} (h : e.disown = .ref r') :
    ∃ r, e = .ref r ∧ (r' = r ∨ r' = r.kill) := by
  cases e with
  | ref r =>
    simp only [W2.Entry.disown] at h
    split at h <;> cases h <;> simp
  | selfS _ o => cases o <;> simp [W2.Entry.disown] at h
  | _ => simp [W2.Entry.disown] at h

/-- What a borrow at a kept level reaches directly is kept. -/
theorem gl_guardLvls_closed {Γ : W2.Ctx} {G : List String} {n m : Nat} {r : W2.RefE}
    (hn : n ∈ guardLvls Γ G) (he : Γ.ent n = some (.ref r)) (hm : W2.Node.loc m ∈ r.os) :
    m ∈ guardLvls Γ G := by
  simp only [guardLvls, List.mem_append, List.mem_filterMap, List.mem_flatMap] at hn ⊢
  right
  rcases hn with ⟨x, hx, hl⟩ | ⟨x, hx, hm'⟩
  · refine ⟨x, hx, ?_⟩
    rw [gl_find_lvl hl, he]
    exact List.mem_filterMap.mpr ⟨_, gl_os_reach Γ r.os hm, rfl⟩
  · refine ⟨x, hx, ?_⟩
    revert hm'
    generalize Γ.find x = e
    intro hm'
    cases e with
    | none => simp at hm'
    | some e =>
      cases e
      case ref rx =>
        obtain ⟨o, ho, hoe⟩ := List.mem_filterMap.mp hm'
        cases o
        case loc k =>
          simp only [Option.some.injEq] at hoe; subst hoe
          exact List.mem_filterMap.mpr ⟨_, KW.Soundness.Ctx.reach_closed ho he hm, rfl⟩
        all_goals simp at hoe
      all_goals simp at hm'

theorem MaskCl.view {Γ : W2.Ctx} {mk : List Bool} (G : List String) (hl : mk.length = Γ.length)
    (h : MaskCl Γ mk) :
    MaskCl (Γ.view (W2.guardNames Γ G)) (viewMk (W2.guardNames Γ G) (guardLvls Γ G) Γ mk) := by
  intro n r' he' hm' m hmo
  rw [gl_maskAt_viewMk _ _ Γ mk hl] at hm' ⊢
  rw [gl_ent_view] at he'
  obtain ⟨⟨y, e⟩, hy, hee⟩ := Option.map_eq_some_iff.mp he'
  simp only at hee
  have hent : Γ.ent n = some e := by simp [W2.Ctx.ent, hy]
  simp only [Bool.or_eq_false_iff] at hm'
  obtain ⟨hm1, hm2⟩ := hm'
  have : ∃ r, e = .ref r ∧ (r' = r ∨ r' = r.kill) := by
    split at hee
    · exact ⟨r', hee, .inl rfl⟩
    · exact gl_disown_ref hee
  obtain ⟨r, rfl, hr'⟩ := this
  have hr : W2.Node.loc m ∈ r.os := by
    rcases hr' with rfl | rfl
    · exact hmo
    · simp [W2.RefE.kill] at hmo
  have hnK : n ∈ guardLvls Γ G := by simpa [gl_vbit, gl_ebit, hy] using hm2
  have hmK : m ∈ guardLvls Γ G := gl_guardLvls_closed hnK hent hr
  rw [h n r hent hm1 m hr, Bool.false_or]
  unfold gl_vbit
  split
  · rename_i z e' hz
    unfold gl_ebit
    cases e'
    case loc => simpa using guardLvls_names hmK z (by simp [nameAt, hz])
    case ref => simpa using hmK
    all_goals rfl
  · rfl

/-- The view keeps every capability's signature (decision 2483). -/
theorem capSig_view (Γ : W2.Ctx) (H : List String) (n : String) :
    capSig ((Γ.view H).find n) = capSig (Γ.find n) := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    obtain ⟨y, e⟩ := a
    rw [W2.Ctx.view_cons]
    simp only [W2.Ctx.find]
    split
    · split
      · rfl
      · cases e with
        | ref r => simp only [W2.Entry.disown]; split <;> rfl
        | selfS h o => cases o <;> rfl
        | _ => rfl
    · exact ih

/-- The hold keeps every capability's signature (decision 2483). -/
theorem capSig_hold (Γ : W2.Ctx) (H : List String) (n : String) :
    capSig ((Γ.hold H).find n) = capSig (Γ.find n) := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    obtain ⟨y, e⟩ := a
    simp only [W2.Ctx.hold, List.map_cons, W2.Ctx.find] at ih ⊢
    split
    · split
      · cases e with
        | loc t o => cases o <;> rfl
        | _ => rfl
      · rfl
    · exact ih

/-- A capability lookup in the view is one in the context (decision 2483: by `capSig`). -/
theorem view_find_cap {Γ : W2.Ctx} {H : List String} {n : String} {s : W2.Sig}
    (h : capSig ((Γ.view H).find n) = some s) : capSig (Γ.find n) = some s :=
  capSig_view Γ H n ▸ h

/-- A capability lookup under the hold is one in the context (decision 2483: by `capSig`). -/
theorem W2_find_hold_cap {Γ : W2.Ctx} {H : List String} {n : String} {s : W2.Sig}
    (h : capSig ((Γ.hold H).find n) = some s) : capSig (Γ.find n) = some s :=
  capSig_hold Γ H n ▸ h

/-- A capability lookup in the context is one under the hold (decision 2483: by `capSig`). -/
theorem hold_find_cap_rev {Γ : W2.Ctx} {H : List String} {n : String} {s : W2.Sig}
    (h : capSig (Γ.find n) = some s) : capSig ((Γ.hold H).find n) = some s :=
  (capSig_hold Γ H n).symm ▸ h

/-- Every `self` lookup is unchanged by the view. -/
theorem view_find_self {Γ : W2.Ctx} {H : List String} (h : Γ.find "self" = some .other) :
    (Γ.view H).find "self" = some .other := by
  induction Γ with
  | nil => simp [W2.Ctx.find] at h
  | cons a Γ ih =>
    obtain ⟨y, e⟩ := a
    rw [W2.Ctx.view_cons]
    by_cases hy : y = "self"
    · subst hy
      simp [W2.Ctx.find] at h ⊢
      subst h; split <;> rfl
    · have hyx : (y == "self") = false := by simpa using hy
      simp only [W2.Ctx.find, hyx, Bool.false_eq_true, ite_false] at h ⊢
      exact ih h

/-- `x` runs with the guard's locals held. `C` are the locals the guard consumes: owned before
it, and none of them a local the guard does not name (`hC`). -/
theorem CorrN.hold {p : Program} {s : St} {f : Flow} {G G' C X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} (H : List String)
    (hG : ∀ id, G' id → G id ∨ C id) (hCo : ∀ id, C id → f.get id = true)
    (hC : ∀ x id, (x, Binding.loc id) ∈ bs → H.contains x = false → ¬ C id)
    (h : CorrN p s f G X ν cm bs Γ mk) : CorrN p s f G' X ν cm bs (Γ.hold H) mk := by
  induction h with
  | nil => exact .nil _
  | @loc _ x id t o _ _ _ h1 h2 h3 h4 h5 _ ih =>
    rw [W2.Ctx.hold_cons]
    have ih' := ih (fun y i hm => hC y i (List.mem_cons_of_mem _ hm))
    by_cases hx : H.contains x = true
    · simp only [hx, ite_true]
      cases o with
      | true => exact .held h1 h2 (fun hmd => h3.2 hmd rfl) ih'
      | false =>
        refine .loc h1 h2 h3 (fun hg => ?_) h5 ih'
        rcases hG id hg with hg | hc
        · exact h4 hg
        · exact absurd (h3.1 (hCo id hc)) (by simp)
    · simp only [hx, Bool.false_eq_true, ite_false]
      refine .loc h1 h2 h3 (fun hg => ?_) h5 ih'
      rcases hG id hg with hg | hc
      · exact h4 hg
      · exact hC x id (List.mem_cons_self ..) (by simpa using hx) hc
  | masked h1 h2 _ ih =>
    rw [W2.Ctx.hold_cons]
    have ih' := ih fun y i hm => hC y i (List.mem_cons_of_mem _ hm)
    split <;> exact .masked h1 h2 ih'
  | held h1 h2 h3 _ ih =>
    rw [W2.Ctx.hold_cons]
    have ih' := ih fun y i hm => hC y i (List.mem_cons_of_mem _ hm)
    split <;> exact .held h1 h2 h3 ih'
  | cap h1 h2 h3 _ ih =>
    rw [W2.Ctx.hold_cons]
    have ih' := ih fun y i hm => hC y i (List.mem_cons_of_mem _ hm)
    split <;> exact .cap h1 h2 h3 ih'
  | @inst _ _ _ _ i _ Γ0 _ h1 h2 h3 h4 h5 h6 _ ih =>
    rw [W2.Ctx.hold_cons]
    have ih' := ih fun y i hm => hC y i (List.mem_cons_of_mem _ hm)
    have h5' := instReach_names (Γ' := Γ0.hold H) (by simp [W2.Ctx.hold]) h5
    have h6' := h6.names (Γ' := Γ0.hold H) (by simp [W2.Ctx.hold])
    split <;> exact .inst h1 h2 h3 h4 h5' h6' ih'
  | self h1 h2 _ ih =>
    rw [W2.Ctx.hold_cons]
    split <;> exact .self h1 h2 (ih hC)
  | selfS h1 h2 h3 _ ih =>
    rw [W2.Ctx.hold_cons]
    split <;> first | exact .selfS h1 h2 h3 (ih hC) | (simp only [W2.Entry.hold]; exact .selfS h1 h2 h3 (ih hC))
  | ref h1 h2 h3 h4 _ ih =>
    rw [W2.Ctx.hold_cons]
    have ih' := ih fun y i hm => hC y i (List.mem_cons_of_mem _ hm)
    split <;> exact .ref h1 h2 h3 h4 ih'

theorem corr_hold {p : Program} {s : St} {f : Flow} {G G' C : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} (H : List String)
    (hG : ∀ id, G' id → G id ∨ C id) (hCo : ∀ id, C id → f.get id = true)
    (hC : ∀ x id, (x, Binding.loc id) ∈ bs → H.contains x = false → ¬ C id)
    (h : Corr p s f G cm bs Γ mk) : Corr p s f G' cm bs (Γ.hold H) mk := by
  have hn : nuOf bs (Γ.hold H) = nuOf bs Γ :=
    nuOf_names bs (by simp [W2.Ctx.hold, Function.comp_def])
  unfold Corr; rw [hn]; exact CorrN.hold H hG hCo hC h

end KW.Refine
