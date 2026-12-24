module

public import KW.Soundness.StepUnwind

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert} {σ : Store}

/-- Scalar payload values against their declared types, pairwise. -/
inductive SForall : List Ty → List Value → Prop
  | nil : SForall [] []
  | cons {t : Ty} {v : Value} {ts : List Ty} {vs : List Value} :
      ScalarVTy v t → SForall ts vs → SForall (t :: ts) (v :: vs)

theorem cellsPre_append_iff (P : Entry → Prop) :
    ∀ (L1 L2 : List Nat) {env : Env} {Γ : Ctx} {env0 : Env} {Γ0 : Ctx},
      CellsPre P (L1 ++ L2) env Γ env0 Γ0 ↔
        ∃ env1 Γ1, CellsPre P L1 env Γ env1 Γ1 ∧ CellsPre P L2 env1 Γ1 env0 Γ0
  | [], L2, env, Γ, env0, Γ0 => by
    simp only [List.nil_append, CellsPre]
    constructor
    · intro h
      exact ⟨env, Γ, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨env1, Γ1, ⟨rfl, rfl⟩, h⟩
      exact h
  | c :: L1, L2, env, Γ, env0, Γ0 => by
    simp only [List.cons_append, CellsPre]
    constructor
    · rintro ⟨x, e, env', Γ', rfl, rfl, hP, h⟩
      obtain ⟨env1, Γ1, h1, h2⟩ := (cellsPre_append_iff P L1 L2).1 h
      exact ⟨env1, Γ1, ⟨x, e, env', Γ', rfl, rfl, hP, h1⟩, h2⟩
    · rintro ⟨env1, Γ1, ⟨x, e, env', Γ', rfl, rfl, hP, h1⟩, h2⟩
      exact ⟨x, e, env', Γ', rfl, rfl, hP, (cellsPre_append_iff P L1 L2).2 ⟨env1, Γ1, h1, h2⟩⟩

/-- An unwind crossing the scope end `cells cs` of locals that owe nothing, in normal form (not
the inert one of a clause that resumed). -/
def UTyN (σ : Store) (t : Nat) (Γ : Ctx) (env : Env) (w n : Nat) (cs : List Nat)
    (k : List Frame) : Prop :=
  ∃ env0 Γ0, CellsPre (fun e => e.free p = true) cs.reverse env Γ env0 Γ0 ∧
    UTy p C σ t Γ0 env0 w n k

theorem utyN_nil {t : Nat} {Γ : Ctx} {env : Env} {w n : Nat} {k : List Frame} :
    UTyN (p := p) (C := C) σ t Γ env w n [] k ↔ UTy p C σ t Γ env w n k := by
  simp only [UTyN, List.reverse_nil, CellsPre]
  constructor
  · rintro ⟨env0, Γ0, ⟨rfl, rfl⟩, h⟩
    exact h
  · intro h
    exact ⟨env, Γ, ⟨rfl, rfl⟩, h⟩

theorem utyN_merge {c : Nat} {cs : List Nat} {t : Nat} {Γ : Ctx} {env : Env}
    {w n : Nat} {k : List Frame} :
    (∃ env1 Γ1, CellsPre (fun e => e.free p = true) [c] env Γ env1 Γ1 ∧
      UTyN (p := p) (C := C) σ t Γ1 env1 w n cs k) ↔
      UTyN (p := p) (C := C) σ t Γ env w n (cs ++ [c]) k := by
  have hr : (cs ++ [c]).reverse = [c] ++ cs.reverse := by simp
  simp only [UTyN, hr]
  constructor
  · rintro ⟨env1, Γ1, h1, env0, Γ0, h2, hk⟩
    exact ⟨env0, Γ0, (cellsPre_append_iff _ _ _).2 ⟨env1, Γ1, h1, h2⟩, hk⟩
  · rintro ⟨env0, Γ0, h, hk⟩
    obtain ⟨env1, Γ1, h1, h2⟩ := (cellsPre_append_iff _ _ _).1 h
    exact ⟨env1, Γ1, h1, env0, Γ0, h2, hk⟩

theorem abOKw_congr {U U' : Nat → Ctx → Prop} (h : ∀ t Γa, U t Γa ↔ U' t Γa)
    {A : List Arr} {Γ : Ctx} {env : Env} :
    AbOKw p C σ U A Γ env ↔ AbOKw p C σ U' A Γ env := by
  unfold AbOKw
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun r hr => ⟨(h2 r hr).1, fun Γa a b c t d => (h t Γa).1 ((h2 r hr).2 Γa a b c t d)⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun r hr => ⟨(h2 r hr).1, fun Γa a b c t d => (h t Γa).2 ((h2 r hr).2 Γa a b c t d)⟩⟩

/-- Dropping the binders of an arm from each outcome's context. -/
def armDrop (n : Nat) (r : Arr) : Arr := { r with ctx := r.ctx.drop n }

theorem armDrop_zero (r : Arr) : armDrop 0 r = r := by
  cases r; rfl

theorem arr_map_tail_drop (A : List Arr) (n : Nat) :
    (A.map Arr.tail).map (armDrop n) = A.map (armDrop (n + 1)) := by
  simp only [List.map_map]
  congr 1
  funext r
  simp [Function.comp, armDrop, Arr.tail]

/-- The binders of an arm, with their types and cells. -/
abbrev ABind := String × Ty × Nat

def pushOwnB (o : Bool) (bs : List ABind) (Γ : Ctx) : Ctx :=
  bs.foldl (fun Γ b => (b.1, .loc b.2.1 o) :: Γ) Γ

def envOfB (bs : List ABind) (env : Env) : Env :=
  bs.foldl (fun env b => (b.1, .cell b.2.2) :: env) env

theorem pushOwnB_snoc (o : Bool) (bs : List ABind) (b : ABind) (Γ : Ctx) :
    pushOwnB o (bs ++ [b]) Γ = (b.1, .loc b.2.1 o) :: pushOwnB o bs Γ := by
  simp [pushOwnB]

theorem envOfB_snoc (bs : List ABind) (b : ABind) (env : Env) :
    envOfB (bs ++ [b]) env = (b.1, .cell b.2.2) :: envOfB bs env := by
  simp [envOfB]

theorem map_armDrop_zero (B : List Arr) : B.map (armDrop 0) = B := by
  induction B with
  | nil => rfl
  | cons r B ih => simp [armDrop_zero, ih]

/-- Binders pushed one by one, each with its own cell: an unwind crosses the scope end that holds
them all, in normal form. -/
theorem abOK_bindsN (R : List ABind) :
    ∀ (A : List Arr) (Γ0 : Ctx) (env0 : Env) (w n : Nat) (k : List Frame),
      AbOK p C σ (A.map (armDrop R.length)) Γ0 env0 w n k →
      AbOKw p C σ (fun t Γa => UTyN (p := p) (C := C) σ t Γa (envOfB R.reverse env0) w n
        (R.reverse.map (·.2.2)) k) A (pushOwnB true R.reverse Γ0) (envOfB R.reverse env0) := by
  induction R with
  | nil =>
    intro A Γ0 env0 w n k h
    rw [List.length_nil, map_armDrop_zero] at h
    simp only [List.reverse_nil, List.map_nil, pushOwnB, envOfB, List.foldl_nil]
    exact (abOKw_congr fun t Γa => utyN_nil).2 h
  | cons b R ih =>
    intro A Γ0 env0 w n k h
    have hlen : (b :: R).length = R.length + 1 := by simp
    rw [hlen] at h
    have h' := ih (A.map Arr.tail) Γ0 env0 w n k (by rw [arr_map_tail_drop]; exact h)
    have h2 := abOKw_cells (x := b.1) (T := b.2.1) (b := true) (c := b.2.2)
      (U := fun t Γa env => UTyN (p := p) (C := C) σ t Γa env w n (R.reverse.map (·.2.2)) k) h'
    rw [List.reverse_cons, pushOwnB_snoc, envOfB_snoc, List.map_append, List.map_cons,
      List.map_nil]
    exact (abOKw_congr fun t Γa => utyN_merge).1 h2

theorem abOK_binds (R : List ABind) :
    ∀ (A : List Arr) (Γ0 : Ctx) (env0 : Env) (w n : Nat) (k : List Frame),
      AbOK p C σ (A.map (armDrop R.length)) Γ0 env0 w n k →
      AbOK p C σ A (pushOwnB true R.reverse Γ0) (envOfB R.reverse env0) w n
        (.cells (R.reverse.map (·.2.2)) :: k) := fun A Γ0 env0 w n k h =>
  abOKw_mono (InstsLe.refl σ) (fun t Γa h => by rw [UTy]; exact .inl h)
    (abOK_bindsN R A Γ0 env0 w n k h)

/-- Environment, cell list and dropped payloads `matchValArm`'s loop builds. -/
def armRes : List ((String × Nat) × Option Value) → Nat → Env → List Nat → List Value →
    Env × List Nat × List Value
  | [], _, env, cs, gone => (env, cs, gone)
  | ((b, _), some w) :: l, n, env, cs, gone =>
    if b == "_" then armRes l n env cs (gone ++ [w])
    else armRes l (n + 1) ((b, .cell n) :: env) (cs ++ [n]) gone
  | ((_, _), none) :: l, n, env, cs, gone => armRes l n env cs gone

/-- The cells `matchValArm`'s loop creates, in creation order. -/
def armCells : List ((String × Nat) × Option Value) → List Cell
  | [] => []
  | ((b, _), some w) :: l => if b == "_" then armCells l else ⟨b, some w, true⟩ :: armCells l
  | ((_, _), none) :: l => armCells l

theorem dropOK_scalar {σ : Store} {v : Value} {t : Ty} (h : ScalarVTy v t) : DropOK p σ v := by
  cases v <;> cases t <;> simp_all [ScalarVTy, DropOK, DropOwnOK, holdsBox]

theorem armRes_gone (P : Value → Prop) : ∀ (L : List ((String × Nat) × Option Value))
    (n : Nat) (env : Env) (cs : List Nat) (gone : List Value),
    (∀ v ∈ gone, P v) → (∀ x ∈ L, ∀ w, x.2 = some w → P w) →
    ∀ v ∈ (armRes L n env cs gone).2.2, P v
  | [], _, _, _, gone, hg, _ => hg
  | ((b, _), some w) :: l, n, env, cs, gone, hg, hl => by
    have hl' : ∀ x ∈ l, ∀ w, x.2 = some w → P w :=
      fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hw : P w := hl _ (List.mem_cons_self) w rfl
    by_cases hb : (b == "_") = true
    · simp only [armRes, hb, ite_true]
      exact armRes_gone P l n env cs (gone ++ [w])
        (fun v hv => by
          rcases List.mem_append.1 hv with h | h
          · exact hg v h
          · rw [List.mem_singleton] at h; exact h ▸ hw)
        hl'
    · simp only [armRes, hb]
      exact armRes_gone P l (n + 1) _ _ gone hg hl'
  | ((_, _), none) :: l, n, env, cs, gone, hg, hl => by
    exact armRes_gone P l n env cs gone hg
      (fun x hx w hw => hl x (List.mem_cons_of_mem _ hx) w hw)

theorem wp_armLoop (Q2 : Env × List Nat × List Value → State → Prop) :
    ∀ (L : List ((String × Nat) × Option Value)) (s : State) (acc : Env × List Nat × List Value),
      (∀ x ∈ L, x.2.isSome) →
      Q2 (armRes L s.cells.length acc.1 acc.2.1 acc.2.2) { s with cells := s.cells ++ armCells L } →
      WP (forIn L acc fun x __s =>
          match x.snd with
          | some w =>
            if (x.1.fst == "_") = true then
              pure (ForInStep.yield (__s.fst, __s.snd.fst, __s.snd.snd ++ [w]))
            else do
              let c ← newCell x.1.fst w
              pure (ForInStep.yield ((x.1.fst, Bind.cell c) :: __s.fst, __s.snd.fst ++ [c],
                __s.snd.snd))
          | _x => do
            viol Monitor.objectLiveness "a moved-out place is read"
            pure (ForInStep.yield (__s.fst, __s.snd.fst, __s.snd.snd))) s Q2
  | [], s, acc, _, h => by
    simp only [armRes, armCells, List.append_nil] at h
    exact h
  | x :: L, s, acc, hall, h => by
    obtain ⟨⟨b, n⟩, pv⟩ := x
    cases pv with
    | none => exact absurd (hall _ List.mem_cons_self) (by simp)
    | some w =>
      have hall' : ∀ y ∈ L, y.2.isSome := fun y hy => hall y (List.mem_cons_of_mem _ hy)
      rw [List.forIn_cons]
      dsimp only
      rw [wp_bind]
      by_cases hb : (b == "_") = true
      · simp only [hb, ite_true]
        rw [wp_pure]
        dsimp only
        exact wp_armLoop Q2 L s _ hall' (by simpa [armRes, armCells, hb] using h)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rw [wp_bind]
        refine wp_newCell _ _ ?_
        rw [wp_pure]
        dsimp only
        exact wp_armLoop Q2 L _ _ hall' (by simpa [armRes, armCells, hb] using h)

theorem wp_matchValArm_enum {s : State} {Q : Mode → State → Prop} (env : Env) (en x : String)
    (pats : List Pat) (bodies : List Expr) (pat : Pat) (body : Expr) (vs : List Value)
    (hfind : armFor pats bodies x = some (pat, body))
    (hlen : pat.binders.length = vs.length)
    (hp : s.prog = p)
    (hsc : ∀ v ∈ vs, ∃ t, ScalarVTy v t)
    (h : Q (.eval body (armRes (pat.binders.zip (vs.map some)) s.cells.length env [] []).1)
      { s with cells := s.cells ++ armCells (pat.binders.zip (vs.map some)),
               k := .cells (armRes (pat.binders.zip (vs.map some)) s.cells.length env [] []).2.1 ::
                 s.k }) :
    WP (matchValArm env (.enum en x (vs.map some)) pats bodies) s Q := by
  unfold matchValArm
  simp only [hfind, List.length_map, hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hall : ∀ y ∈ pat.binders.zip (vs.map some), y.2.isSome := by
    intro y hy
    obtain ⟨_, hv⟩ := List.of_mem_zip hy
    obtain ⟨v, _, hyv⟩ := List.mem_map.1 hv
    rw [← hyv]; rfl
  have hdrop : ∀ y ∈ pat.binders.zip (vs.map some), ∀ w, y.2 = some w →
      ∀ σ : Store, DropOK p σ w := by
    intro y hy w hw σ
    obtain ⟨_, hv⟩ := List.of_mem_zip hy
    obtain ⟨v, hv', hyv⟩ := List.mem_map.1 hv
    rw [← hyv] at hw
    cases hw
    obtain ⟨t, ht⟩ := hsc _ hv'
    exact dropOK_scalar ht
  rw [wp_bind]
  apply wp_armLoop _ _ s (env, [], []) hall
  dsimp only
  rw [wp_bind]
  refine wp_dropAll (g := Ghost.none) "_" _ hp ?_ ?_
  · intro v hv
    exact armRes_gone (fun v => ∀ σ : Store, DropOK p σ v) _ _ _ _ [] (by simp)
      (fun y hy w hw => hdrop y hy w hw) v hv _
  · rw [wp_bind]
    refine wp_push _ ?_
    try dsimp only
    rw [wp_pure]
    exact h

/-! Arm binders in declaration order, as `armBinds` gives them and as `armRes` cells them. -/

/-- Binders of an arm in declaration order: name, type, cell index. `_` binds nothing. -/
def armBindsN : List (String × Nat) → List Ty → Nat → List ABind
  | (b, _) :: bd, t :: ts, n =>
    if b == "_" then armBindsN bd ts n else (b, t, n) :: armBindsN bd ts (n + 1)
  | _, _, _ => []

theorem armRes_closed (bd : List (String × Nat)) : ∀ (ts : List Ty) (vs : List Value)
    (n : Nat) (env : Env) (cs : List Nat) (gone : List Value),
    SForall ts vs →
    (armRes (bd.zip (vs.map some)) n env cs gone).1 = envOfB (armBindsN bd ts n) env ∧
    (armRes (bd.zip (vs.map some)) n env cs gone).2.1 =
      cs ++ (armBindsN bd ts n).map (·.2.2) := by
  induction bd with
  | nil =>
    intro ts vs n env cs gone hf
    cases hf with
    | nil => simp [armBindsN, armRes, envOfB]
    | cons _ _ => simp [armBindsN, armRes, envOfB]
  | cons x bd ih =>
    obtain ⟨b, i⟩ := x
    intro ts vs n env cs gone hf
    cases hf with
    | nil => simp [armBindsN, armRes, envOfB]
    | @cons t v ts' vs' h hf' =>
      by_cases hb : (b == "_") = true
      · simp only [armBindsN, armRes, List.zip_cons_cons, List.map_cons, hb, ite_true]
        exact ih ts' vs' n env cs (gone ++ [v]) hf'
      · simp only [armBindsN, armRes, List.zip_cons_cons, List.map_cons, hb, Bool.false_eq_true,
          ↓reduceIte]
        have h2 := ih ts' vs' (n + 1) ((b, .cell n) :: env) (cs ++ [n]) gone hf'
        refine ⟨h2.1, ?_⟩
        rw [h2.2]
        simp

theorem armCells_index (bd : List (String × Nat)) : ∀ (ts : List Ty) (vs : List Value)
    (cs0 : List Cell) (n : Nat), n = cs0.length →
    SForall ts vs →
    ∀ B ∈ armBindsN bd ts n, ∃ v, (cs0 ++ armCells (bd.zip (vs.map some)))[B.2.2]? =
      some ⟨B.1, some v, true⟩ ∧ ScalarVTy v B.2.1 := by
  induction bd with
  | nil => intro ts vs cs0 n _ _ B hB; simp [armBindsN] at hB
  | cons x bd ih =>
    obtain ⟨b, i⟩ := x
    intro ts vs cs0 n hn hf B hB
    cases hf with
    | nil => simp [armBindsN] at hB
    | @cons t v ts' vs' h hf' =>
      by_cases hb : (b == "_") = true
      · simp only [armBindsN, hb, ite_true] at hB
        simp only [List.map_cons, List.zip_cons_cons, armCells, hb, ite_true]
        exact ih ts' vs' cs0 n hn hf' B hB
      · simp only [armBindsN, hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hB
        simp only [List.map_cons, List.zip_cons_cons, armCells, hb, Bool.false_eq_true,
          ↓reduceIte]
        rcases hB with rfl | hB
        · refine ⟨v, ?_, h⟩
          subst hn
          dsimp only
          simp
        · have h2 := ih ts' vs' (cs0 ++ [⟨b, some v, true⟩]) (n + 1) (by simp [hn]) hf' B hB
          have e : ∀ (c : Cell) (X : List Cell), cs0 ++ c :: X = (cs0 ++ [c]) ++ X := by
            intros; simp
          rw [e]
          exact h2

theorem armVal_objs {v : Value} {t : Ty} (h : ScalarVTy v t) : valObjs v = [] := by
  cases v <;> cases t <;> simp_all [ScalarVTy, valObjs]

theorem armCells_objs (bd : List (String × Nat)) : ∀ (vs : List Value),
    (∀ v ∈ vs, ∃ t, ScalarVTy v t) → ∀ c ∈ armCells (bd.zip (vs.map some)),
      cellValObjs c = [] := by
  induction bd with
  | nil => intro vs _ c hc; simp [armCells] at hc
  | cons x bd ih =>
    obtain ⟨b, i⟩ := x
    intro vs hs c hc
    cases vs with
    | nil => simp [armCells] at hc
    | cons v vs =>
      have hs' : ∀ w ∈ vs, ∃ t, ScalarVTy w t :=
        fun w hw => hs w (List.mem_cons_of_mem _ hw)
      simp only [List.map_cons, List.zip_cons_cons, armCells] at hc
      by_cases hb : (b == "_") = true
      · simp only [hb, ite_true] at hc
        exact ih vs hs' c hc
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hc
        rcases hc with rfl | hc
        · obtain ⟨t, ht⟩ := hs v List.mem_cons_self
          simp [cellValObjs, armVal_objs ht]
        · exact ih vs hs' c hc

theorem filterMap_armBindsN : ∀ (bd : List (String × Nat)) (ts : List Ty) (n : Nat),
    ((bd.zip ts).filterMap fun ((b, _), t) => if b = "_" then none else some (b, t)) =
      (armBindsN bd ts n).map fun B => (B.1, B.2.1)
  | [], _, _ => by simp [armBindsN]
  | (b, i) :: bd, [], n => by simp [armBindsN]
  | (b, i) :: bd, t :: ts, n => by
    by_cases hb : (b == "_") = true
    · have hb' : b = "_" := beq_iff_eq.1 hb
      subst hb'
      simp [armBindsN, filterMap_armBindsN bd ts n]
    · have hb' : ¬ b = "_" := fun h => hb (by rw [h]; rfl)
      simp [armBindsN, hb, hb', filterMap_armBindsN bd ts (n + 1)]

theorem armBinds_spec {en : EnumDecl} {pat : Pat} {bs : List (String × Ty)}
    (hb : armBinds en pat = some bs) :
    ∃ vd, en.variants.find? (fun v => v.name == pat.variant) = some vd ∧
      pat.binders.length = vd.payload.length ∧
      bs = (armBindsN pat.binders vd.payload 0).map fun B => (B.1, B.2.1) := by
  unfold armBinds at hb
  rcases hf : en.variants.find? (fun v => v.name == pat.variant) with _ | vd
  · simp only [hf] at hb; cases hb
  · simp only [hf] at hb
    split at hb
    · cases hb
    · rename_i hg
      have hl : pat.binders.length = vd.payload.length := by
        by_cases hne : pat.binders.length = vd.payload.length
        · exact hne
        · exact absurd (by simp [hne]) hg
      refine ⟨vd, hf, hl, ?_⟩
      injection hb with hb'
      rw [← hb']
      exact filterMap_armBindsN _ _ _

theorem forall₂_scalar_mem {ts : List Ty} {vs : List Value}
    (hf : SForall ts vs) : ∀ v ∈ vs, ∃ t, ScalarVTy v t := by
  induction hf with
  | nil => intro v hv; simp at hv
  | @cons _ _ _ _ h _ ih =>
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨_, h⟩
    · exact ih w hw

theorem payVTy_some : ∀ (pl : List (Option Value)) (ts : List Ty), PayVTy pl ts →
    ∃ vs : List Value, pl = vs.map some ∧ SForall ts vs := by
  intro pl
  induction pl with
  | nil =>
    intro ts h
    cases ts with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons t ts => exact absurd h (by simp [PayVTy])
  | cons o pl ih =>
    intro ts h
    cases ts with
    | nil => exact absurd h (by cases o <;> simp [PayVTy])
    | cons t ts =>
      cases o with
      | none => exact absurd h (by simp [PayVTy])
      | some v =>
        obtain ⟨vs, rfl, hf⟩ := ih ts h.2
        exact ⟨v :: vs, rfl, .cons h.1 hf⟩

theorem variant_find_of_nodup : ∀ (l : List VariantDecl), (l.map fun v => v.name).Nodup →
    ∀ {vd : VariantDecl}, vd ∈ l → l.find? (fun v => v.name == vd.name) = some vd
  | [], _, _, h => by simp at h
  | v :: l, hn, vd, hen => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hen with rfl | hen'
    · simp
    · have hne : (v.name == vd.name) = false := by
        cases h : (v.name == vd.name)
        · rfl
        · exfalso
          apply hn.1
          rw [beq_iff_eq] at h
          rw [h]
          exact List.mem_map_of_mem hen'
      rw [List.find?_cons, hne]
      exact variant_find_of_nodup l hn.2 hen'

theorem armFor_of_mem : ∀ (pats : List Pat) (bodies : List Expr) (pat : Pat) (body : Expr),
    (pats.map Pat.variant).Nodup → (pat, body) ∈ pats.zip bodies →
    armFor pats bodies pat.variant = some (pat, body)
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | p0 :: ps, b0 :: bs, pat, body, hn, hm => by
    rw [List.map_cons, List.nodup_cons] at hn
    simp only [List.zip_cons_cons, List.mem_cons] at hm
    unfold armFor
    rcases hm with heq | hm'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp
    · have hpm : pat ∈ ps := (List.of_mem_zip hm').1
      have hmem : pat.variant ∈ ps.map Pat.variant := List.mem_map_of_mem hpm
      have hne : (p0.variant == pat.variant) = false := by
        cases h : (p0.variant == pat.variant)
        · rfl
        · exfalso
          apply hn.1
          rw [beq_iff_eq] at h
          rw [h]
          exact hmem
      have ih := armFor_of_mem ps bs pat body hn.2 hm'
      unfold armFor at ih
      simp only [List.zip_cons_cons, List.find?_cons, hne]
      exact ih

theorem popBinds_le {t : Ty} (ht : t ≠ .never) : ∀ (R : List ABind) (Γc Γ' Γk : Ctx),
    popBinds p t (R.map fun B => (B.1, B.2.1)) Γc = some Γ' → Ctx.Le p Γ' Γk →
    Ctx.Le p Γc (pushOwnB false R.reverse Γk)
  | [], Γc, Γ', Γk, h, hl => by
    simp only [List.map_nil, popBinds, Option.some.injEq] at h
    subst h
    simpa [pushOwnB] using hl
  | B :: R, Γc, Γ', Γk, h, hl => by
    cases Γc with
    | nil => simp [popBinds] at h
    | cons e Γ'' =>
      obtain ⟨z, en⟩ := e
      cases en
      case loc v own =>
        simp only [List.map_cons, popBinds] at h
        split at h
        · rename_i hc
          obtain ⟨hy, hu, hd⟩ := hc
          rcases hd with hd | hd
          · exact absurd hd ht
          · have ih := popBinds_le ht R Γ'' Γ' Γk h hl
            rw [List.reverse_cons, pushOwnB_snoc]
            refine ⟨hy.symm, ?_, ih⟩
            simp only [Entry.Le]
            refine ⟨hu.symm, fun h' => by simp at h', fun hm => ?_⟩
            rw [hu] at hd
            rw [hm, Bool.and_true] at hd
            exact hd
        · simp at h
      all_goals simp [popBinds] at h

theorem armOuts_mem (Γ : Ctx) (en : EnumDecl) : ∀ (pats : List Pat) (bodies : List Expr)
    (os : List Out),
    armOuts p C Γ en pats bodies = some os → ∀ pat ∈ pats, ∃ body,
      (pat, body) ∈ pats.zip bodies ∧
      ∃ bs ob Γ', armBinds en pat = some bs ∧ chk p C (pushBinds bs Γ) body = some ob ∧
        popBinds p ob.ty bs.reverse ob.ctx = some Γ' ∧
        (⟨ob.ty, Γ'.prune, ob.arr.map (armDrop bs.length), tyOs ob.ty ob.os⟩ : Out) ∈ os := by
  intro pats
  induction pats with
  | nil => intro bodies os _ pat hpat; simp at hpat
  | cons p0 ps ih =>
    intro bodies os h pat hpat
    cases bodies with
    | nil => simp [armOuts] at h
    | cons b0 bs =>
      cases hb : armBinds en p0 with
      | none => simp [armOuts, hb] at h
      | some bsv =>
        cases hc : chk p C (pushBinds bsv Γ) b0 with
        | none => simp [armOuts, hb, hc] at h
        | some ob =>
          cases hpop : popBinds p ob.ty bsv.reverse ob.ctx with
          | none => simp [armOuts, hb, hc, hpop] at h
          | some Γ' =>
            cases hrest : armOuts p C Γ en ps bs with
            | none => simp [armOuts, hb, hc, hpop, hrest] at h
            | some os' =>
              simp only [armOuts, hb, hc, hpop, hrest] at h
              split at h
              · contradiction
              simp only [Option.some.injEq] at h
              subst h
              rcases List.mem_cons.1 hpat with rfl | hpat'
              · exact ⟨b0, List.mem_cons_self, bsv, ob, Γ', hb, hc, hpop, List.mem_cons_self⟩
              · obtain ⟨body, hmem, bs', ob', Γ'', h1, h2, h3, h4⟩ := ih bs os' hrest pat hpat'
                exact ⟨body, List.mem_cons_of_mem _ hmem, bs', ob', Γ'', h1, h2, h3,
                  List.mem_cons_of_mem _ h4⟩

theorem abOKw_sub {U : Nat → Ctx → Prop} {A B : List Arr} {Γ : Ctx} {env : Env}
    (hsub : ∀ r ∈ A, r ∈ B) (h : AbOKw p C σ U B Γ env) : AbOKw p C σ U A Γ env :=
  ⟨h.1, fun r hr => h.2 r (hsub r hr)⟩

theorem pushBinds_map (Bs : List ABind) (Γ : Ctx) :
    pushBinds (Bs.map fun B => (B.1, B.2.1)) Γ = pushOwnB true Bs Γ := by
  simp [pushBinds, pushOwnB, List.foldl_map]

theorem cellsOf_envOfB : ∀ (Bs : List ABind) (env : Env),
    cellsOf (envOfB Bs env) = Bs.reverse.map (·.2.2) ++ cellsOf env
  | [], env => by simp [envOfB]
  | B :: Bs, env => by
    have ih := cellsOf_envOfB Bs ((B.1, .cell B.2.2) :: env)
    show cellsOf (envOfB Bs ((B.1, .cell B.2.2) :: env)) = _
    rw [ih]
    simp [cellsOf]

/-- Realizing the arm binders: each is a live cell holding its value. -/
theorem realBinds : ∀ (Bs : List ABind) (Γ : Ctx) (env : Env),
    Real p C σ Γ env →
    (∀ B ∈ Bs, ∃ v, σ.cells[B.2.2]? = some ⟨B.1, some v, true⟩ ∧ VTy p σ v B.2.1) →
    Real p C σ (pushOwnB true Bs Γ) (envOfB Bs env)
  | [], _, _, hr, _ => by simpa [pushOwnB, envOfB] using hr
  | B :: Bs, Γ, env, hr, hB => by
    obtain ⟨v, hv, hvt⟩ := hB B List.mem_cons_self
    have hR : Real p C σ ((B.1, .loc B.2.1 true) :: Γ) ((B.1, .cell B.2.2) :: env) := by
      refine ⟨rfl, ?_, hr⟩
      exact ⟨⟨B.1, some v, true⟩, hv, rfl, fun _ => rfl,
        fun w hw => by rw [← Option.some.inj hw]; exact vtyC_of_vty hvt, fun _ _ _ => rfl⟩
    exact realBinds Bs _ _ hR (fun B' hB' => hB B' (List.mem_cons_of_mem _ hB'))

/-- The cells of the arm binders are the innermost frame's `CellsPre` with `P` on owned-false locals. -/
theorem cellsPreBinds (P : Entry → Prop) (hP : ∀ t, P (.loc t false)) :
    ∀ (Bs : List ABind) (env : Env) (Γ : Ctx),
      CellsPre P (Bs.reverse.map (·.2.2)) (envOfB Bs env) (pushOwnB false Bs Γ) env Γ
  | [], env, Γ => by simp [CellsPre, envOfB, pushOwnB]
  | B :: Bs, env, Γ => by
    have ih := cellsPreBinds P hP Bs ((B.1, .cell B.2.2) :: env) ((B.1, .loc B.2.1 false) :: Γ)
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    refine (cellsPre_append_iff _ _ _).2
      ⟨(B.1, .cell B.2.2) :: env, (B.1, .loc B.2.1 false) :: Γ, ih, ?_⟩
    exact ⟨B.1, .loc B.2.1 false, env, Γ, rfl, rfl, hP _, ⟨rfl, rfl⟩⟩

theorem envOK_binds {w : Nat} : ∀ (Bs : List ABind) (env : Env), EnvOK w env →
    (∀ c ∈ cellsOf env, ∀ B ∈ Bs, c < B.2.2) → (Bs.map fun B => B.2.2).Pairwise (· < ·) →
    (∀ B ∈ Bs, w ≤ B.2.2) → EnvOK w (envOfB Bs env)
  | [], env, h, _, _, _ => by simpa [envOfB] using h
  | B :: Bs, env, h, hlt, hp, hw => by
    have hpair := List.pairwise_cons.1 hp
    have h1 : EnvOK w ((B.1, .cell B.2.2) :: env) :=
      envOK_cons B.1 h (fun c hc => hlt c hc B List.mem_cons_self) (hw B List.mem_cons_self)
    refine envOK_binds Bs _ h1 ?_ hpair.2 (fun B' hB' => hw B' (List.mem_cons_of_mem _ hB'))
    intro c hc B' hB'
    have hc' : c = B.2.2 ∨ c ∈ cellsOf env := by simpa [cellsOf] using hc
    have h2 : B.2.2 < B'.2.2 :=
      hpair.1 B'.2.2 (List.mem_map_of_mem (f := fun B : ABind => B.2.2) hB')
    rcases hc' with rfl | hc'
    · exact h2
    · have h1' := hlt c hc' B List.mem_cons_self
      omega

theorem sforall_length {ts : List Ty} {vs : List Value} (h : SForall ts vs) :
    ts.length = vs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem envCaps_envOfB : ∀ (Bs : List ABind) (env : Env), envCaps (envOfB Bs env) = envCaps env
  | [], _ => rfl
  | B :: Bs, env => by
    have h := envCaps_envOfB Bs ((B.1, .cell B.2.2) :: env)
    simp only [envOfB, List.foldl_cons] at h ⊢
    rw [h]
    simp [envCaps]

theorem armBindsN_idx : ∀ (bd : List (String × Nat)) (ts : List Ty) (n : Nat),
    (∀ B ∈ armBindsN bd ts n, n ≤ B.2.2) ∧ ((armBindsN bd ts n).map (·.2.2)).Pairwise (· < ·)
  | [], _, _ => by simp [armBindsN]
  | _ :: _, [], _ => by simp [armBindsN]
  | (b, _) :: bd, t :: ts, n => by
    by_cases hb : (b == "_") = true
    · simp only [armBindsN, hb, ite_true]
      exact armBindsN_idx bd ts n
    · simp only [armBindsN, hb, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2⟩ := armBindsN_idx bd ts (n + 1)
      refine ⟨?_, ?_⟩
      · intro B hB
        rcases List.mem_cons.1 hB with rfl | hB
        · exact Nat.le_refl _
        · have := h1 B hB
          omega
      · simp only [List.map_cons, List.pairwise_cons]
        refine ⟨fun a ha => ?_, h2⟩
        obtain ⟨B, hB, rfl⟩ := List.mem_map.1 ha
        have := h1 B hB
        omega

theorem nodup_of_flatMap_mem {α β : Type} (f : α → List β) : ∀ (l : List α),
    (l.flatMap f).Nodup → ∀ x ∈ l, (f x).Nodup
  | [], _, x, hx => by simp at hx
  | a :: l, h, x, hx => by
    rw [List.flatMap_cons, List.nodup_append] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact nodup_of_flatMap_mem f l h.2.1 x hx

theorem cellObjs_nil_of : ∀ (l : List Cell), (∀ c ∈ l, cellValObjs c = []) → cellObjs l = []
  | [], _ => rfl
  | c :: l, h => by
    have h1 := h c (by simp)
    have h2 := cellObjs_nil_of l fun c' hc' => h c' (by simp [hc'])
    simp only [cellObjs, List.flatMap_cons] at h2 ⊢
    simp [h1, h2]

end KW.Soundness
