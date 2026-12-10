/-
W₄ steps 6a, 6b and 6c: `match &x {…}` and `match &mut x {…}` of a local (decision 686), and
`match &*o {…}` through a borrow local (decision 788). The machine walks to the scrutinee's cell
(`x`'s, or the one `o` holds a borrow of), reads the enum there, and binds each named binder of the
arm for its variant to a fresh cell holding a borrow of its payload (`matchRefArm`). The binders
are borrow locals (`&mut` ones under `match &mut`, `CellRooted.mu`: into a local's cell below them)
whose origins are the scrutinee's storage and its variant nodes (`matchPlace`); they are rooted by
`PayRoot` (a local's cell) or `OutPay` (a cell below the watermark, a parameter's referent), and the
variant they were taken in is the one the cell holds until a write that kills them (`VarOK`;
`*b = e` keeps it; a cell below the watermark is not written while the activation runs).
-/
module

public import KW.Soundness.StepRet
public import KW.Soundness.StepBorrow
public import KW.Soundness.EvalFacts
public import KW.Soundness.TagFrame

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert} {g : Ghost}

/-! ## The machine -/

/-- The environment and cell list `matchRefArm`'s loop builds over the binders with their
payload indices. -/
def refRes : List ((String × Nat) × Nat) → Nat → Env → List Nat → Env × List Nat
  | [], _, env, cs => (env, cs)
  | ((b, _), _) :: l, n, env, cs =>
    if (b != "_") = true then refRes l (n + 1) ((b, .cell n) :: env) (cs ++ [n])
    else refRes l n env cs

/-- The cells `matchRefArm`'s loop creates: a borrow of each named binder's payload, writing
under `match &mut` (`wr`). -/
def refCells (l0 : Loc) (x : String) (ep : Access) (wr : Bool) :
    List ((String × Nat) × Nat) → List Cell
  | [] => []
  | ((b, _), j) :: l =>
    if (b != "_") = true then ⟨b, some (.ref (.payload l0 x j) ep wr), true⟩ :: refCells l0 x ep wr l
    else refCells l0 x ep wr l

theorem wp_refLoop (l0 : Loc) (x : String) (ep : Access) (wr : Bool)
    (Q2 : Env × List Nat → State → Prop) :
    ∀ (L : List ((String × Nat) × Nat)) (s : State) (acc : Env × List Nat),
      Q2 (refRes L s.cells.length acc.1 acc.2) { s with cells := s.cells ++ refCells l0 x ep wr L } →
      WP (forIn L acc fun x_1 __s =>
          if (x_1.1.fst != "_") = true then do
            let c ← newCell x_1.1.fst (Value.ref (l0.payload x x_1.snd) ep wr)
            pure (ForInStep.yield ((x_1.1.fst, Bind.cell c) :: __s.fst, __s.snd ++ [c]))
          else pure (ForInStep.yield (__s.fst, __s.snd))) s Q2
  | [], s, acc, h => by
    simp only [refRes, refCells, List.append_nil] at h
    exact h
  | ((b, i), j) :: L, s, acc, h => by
    rw [List.forIn_cons]
    dsimp only
    rw [wp_bind]
    by_cases hb : (b != "_") = true
    · simp only [hb, ite_true]
      rw [wp_bind]
      refine wp_newCell _ _ ?_
      rw [wp_pure]
      dsimp only
      exact wp_refLoop l0 x ep wr Q2 L _ _ (by simpa [refRes, refCells, hb] using h)
    · simp only [hb, Bool.false_eq_true, ite_false]
      rw [wp_pure]
      dsimp only
      exact wp_refLoop l0 x ep wr Q2 L s _ (by simpa [refRes, refCells, hb] using h)

/-- `matchRefArm` on a live cell holding an enum of variant `x`, whose arm `pat` binds as many
binders as the variant has payloads: the binder cells are created, a `cells` frame pushed, and the
arm's body evaluated in the extended environment. The binders share one fresh tag, a child of the
zone's, the tag tree grown by it (restated for per-borrow tags, per-borrow-tags.md). -/
theorem wp_matchRefArm_cell {s : State} {Q : Mode → State → Prop} (env : Env) {c : Nat} {z : Zone} {wr : Bool}
    {cell : Cell} {en x : String} {ps : List (Option Value)} {pats : List Pat}
    {bodies : List Expr} {pat : Pat} {body : Expr}
    (hc : s.cells[c]? = some cell) (hl : cell.live = true) (hv : cell.val = some (.enum en x ps))
    (hfind : armFor pats bodies x = some (pat, body)) (hlen : pat.binders.length = ps.length)
    (h : Q (.eval body (refRes pat.binders.zipIdx s.cells.length env []).1)
      { s with cells := s.cells ++ refCells (.cell c) x
                 { zoneAccess s z (.cell c) with via := s.parent.length + 1 } wr
                 pat.binders.zipIdx,
               k := .cells (refRes pat.binders.zipIdx s.cells.length env []).2 :: s.k,
               parent := s.parent ++ [z.via] }) :
    WP (matchRefArm env (.cell c) z wr pats bodies) s Q := by
  unfold matchRefArm peekLoc walkTo
  rw [wp_bind, wp_bind, wp_bind]
  refine wp_walk_cells (z' := .clear) (.zero hc hl) rfl ?_
  dsimp only
  rw [wp_bind]
  refine wp_frozenAt (fun _ h => by cases h) ?_
  rw [wp_pure]
  dsimp only
  simp only [slotVal]
  rw [wp_bind, wp_bind]
  refine wp_cellAt c fun cell' hc' => ?_
  rw [hc] at hc'; cases hc'
  rw [wp_pure]
  simp only [hv]
  rw [wp_pure]
  simp only [hfind, hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, epochOf, Loc.root,
    naFresh]
  rw [wp_bind, wp_bind, wp_get, wp_bind, wp_pure, wp_bind, wp_modifyGet, wp_pure, wp_bind]
  refine wp_refLoop (Loc.cell c) x { zoneAccess s z (.cell c) with via := s.parent.length + 1 } wr
    _ _ { s with parent := s.parent ++ [z.via] } (env, []) ?_
  rw [wp_bind]
  refine wp_push _ ?_
  rw [wp_pure]
  exact h

/-- `matchRefArm` on field `f` of an active instance that holds an enum of variant `x` there (step
6d): the binders borrow its payloads at the run's write stamp and the instance's clause-entry
count, with one fresh tag, a child of the zone's (restated for per-borrow tags,
per-borrow-tags.md). -/
theorem wp_matchRefArm_field {s : State} {Q : Mode → State → Prop} (env : Env) {i : Nat}
    {f : String} {z : Zone} {wr : Bool} {inst : Inst} {en x : String} {ps : List (Option Value)} {pats : List Pat}
    {bodies : List Expr} {pat : Pat} {body : Expr}
    (hi : s.insts[i]? = some inst) (ha : inst.active = true)
    (hany : inst.fields.any (·.1 == f) = true)
    (hv : (inst.fields.find? (·.1 == f)).bind (·.2) = some (.enum en x ps))
    (hfind : armFor pats bodies x = some (pat, body)) (hlen : pat.binders.length = ps.length)
    (h : Q (.eval body (refRes pat.binders.zipIdx s.cells.length env []).1)
      { s with cells := s.cells ++ refCells (.field i f) x
                 { zoneAccess s z (.field i f) with seen := inst.entries, via := s.parent.length + 1 }
                 wr pat.binders.zipIdx,
               k := .cells (refRes pat.binders.zipIdx s.cells.length env []).2 :: s.k,
               parent := s.parent ++ [z.via] }) :
    WP (matchRefArm env (.field i f) z wr pats bodies) s Q := by
  unfold matchRefArm peekLoc walkTo
  rw [wp_bind, wp_bind, wp_bind]
  simp only [walk]
  rw [wp_bind]
  refine wp_checkRoot_field hi ha hany ?_
  simp only [enterZone, Loc.root]
  rw [wp_bind, wp_pure, wp_pure]
  dsimp only
  rw [wp_bind]
  refine wp_frozenAt (zoneCalm_pastHandle zoneCalm_clear) ?_
  rw [wp_pure]
  dsimp only
  simp only [slotVal]
  rw [wp_bind, wp_bind]
  refine wp_instAt i fun inst' hi' => ?_
  rw [hi] at hi'; cases hi'
  rw [wp_pure]
  simp only [hv]
  rw [wp_pure]
  simp only [hfind, hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, epochOf, Loc.root,
    naFresh]
  rw [wp_bind, wp_bind]
  refine wp_instAt i fun inst' hi' => ?_
  rw [hi] at hi'; cases hi'
  rw [wp_bind, wp_get, wp_bind, wp_pure, wp_bind, wp_modifyGet, wp_pure, wp_bind]
  refine wp_refLoop (Loc.field i f) x
    { zoneAccess s z (.field i f) with seen := inst.entries, via := s.parent.length + 1 }
    wr _ _ { s with parent := s.parent ++ [z.via] } (env, []) ?_
  rw [wp_bind]
  refine wp_push _ ?_
  rw [wp_pure]
  exact h

/-! ## The binders -/

/-- A binder of `match &y {…}`: its name, payload type, payload index and cell. -/
abbrev RBind := String × Ty × Nat × Nat

/-- As an arm binder of `ArmCells` (name, type, cell). -/
def RBind.toA (B : RBind) : ABind := (B.1, B.2.1, B.2.2.2)

/-- The named binders of `bd` with their payload types `ts`, payload indices from `j` and cells
from `n`. -/
def refBindsN : List (String × Nat) → List Ty → Nat → Nat → List RBind
  | (b, _) :: bd, t :: ts, j, n =>
    if (b != "_") = true then (b, t, j, n) :: refBindsN bd ts (j + 1) (n + 1)
    else refBindsN bd ts (j + 1) n
  | _, _, _, _ => []

/-- The entry of a binder: a borrow (`&mut` if `mt`) of its payload type with the scrutinee's
origins. -/
def refEntry (mt : Bool) (os : List Node) (t : Ty) : Entry := .ref ⟨.ref t, os, mt, false⟩

/-- The binders pushed on a context in creation order. -/
def pushRefB (mt : Bool) (os : List Node) (Rs : List RBind) (Γ : Ctx) : Ctx :=
  Rs.foldl (fun Γ B => (B.1, refEntry mt os B.2.1) :: Γ) Γ

theorem pushRefs_eqB (mt : Bool) (os : List Node) (Rs : List RBind) (Γ : Ctx) :
    pushRefs mt os (Rs.map fun B => (B.1, B.2.1)) Γ = pushRefB mt os Rs Γ := by
  simp [pushRefs, pushRefB, List.foldl_map, refEntry]

theorem refRes_closed : ∀ (bd : List (String × Nat)) (ts : List Ty) (j n : Nat) (env : Env)
    (cs : List Nat), bd.length = ts.length →
    refRes (bd.zipIdx j) n env cs = (envOfB ((refBindsN bd ts j n).map RBind.toA) env,
      cs ++ (refBindsN bd ts j n).map (·.2.2.2))
  | [], [], _, _, _, _, _ => by simp [refRes, refBindsN, envOfB]
  | (b, i) :: bd, t :: ts, j, n, env, cs, hl => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.zipIdx_cons, refRes, refBindsN]
    by_cases hb : (b != "_") = true
    · simp only [hb, ite_true, List.map_cons]
      rw [refRes_closed bd ts (j + 1) (n + 1) _ _ hl]
      simp [envOfB, RBind.toA]
    · simp only [hb, Bool.false_eq_true, ite_false]
      exact refRes_closed bd ts (j + 1) n env cs hl
  | [], _ :: _, _, _, _, _, hl | _ :: _, [], _, _, _, _, hl => by simp at hl

theorem refCells_index (l0 : Loc) (x : String) (ep : Access) (wr : Bool) :
    ∀ (bd : List (String × Nat))
    (ts : List Ty) (j : Nat) (cs0 : List Cell) (n : Nat), n = cs0.length →
    ∀ B ∈ refBindsN bd ts j n, (cs0 ++ refCells l0 x ep wr (bd.zipIdx j))[B.2.2.2]? =
      some ⟨B.1, some (.ref (.payload l0 x B.2.2.1) ep wr), true⟩
  | [], _, _, _, _, _, B, hB => by simp [refBindsN] at hB
  | _ :: _, [], _, _, _, _, B, hB => by simp [refBindsN] at hB
  | (b, i) :: bd, t :: ts, j, cs0, n, hn, B, hB => by
    simp only [refBindsN] at hB
    simp only [List.zipIdx_cons, refCells]
    by_cases hb : (b != "_") = true
    · simp only [hb, ite_true, List.mem_cons] at hB ⊢
      rcases hB with rfl | hB
      · subst hn; simp
      · have h2 := refCells_index l0 x ep wr bd ts (j + 1)
          (cs0 ++ [⟨b, some (.ref (.payload l0 x j) ep wr), true⟩]) (n + 1) (by simp [hn]) B hB
        simpa using h2
    · simp only [hb, Bool.false_eq_true, ite_false] at hB ⊢
      exact refCells_index l0 x ep wr bd ts (j + 1) cs0 n hn B hB

theorem refCells_noObj (l0 : Loc) (x : String) (ep : Access) (wr : Bool) :
    ∀ (L : List ((String × Nat) × Nat)), ∀ c ∈ refCells l0 x ep wr L, cellValObjs c = []
  | [], c, hc => by simp [refCells] at hc
  | ((b, _), j) :: L, c, hc => by
    simp only [refCells] at hc
    split at hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · simp [cellValObjs, valObjs]
      · exact refCells_noObj l0 x ep wr L c hc
    · exact refCells_noObj l0 x ep wr L c hc

theorem refCells_noCont (l0 : Loc) (x : String) (ep : Access) (wr : Bool) :
    ∀ (L : List ((String × Nat) × Nat)), ∀ c ∈ refCells l0 x ep wr L, ∀ k, c.val ≠ some (.cont k)
  | [], c, hc => by simp [refCells] at hc
  | ((b, _), j) :: L, c, hc => by
    simp only [refCells] at hc
    split at hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · intro k h; simp at h
      · exact refCells_noCont l0 x ep wr L c hc
    · exact refCells_noCont l0 x ep wr L c hc

theorem filterMap_refBindsN : ∀ (bd : List (String × Nat)) (ts : List Ty) (j n : Nat),
    ((bd.zip ts).filterMap fun ((b, _), t) => if b = "_" then none else some (b, t)) =
      (refBindsN bd ts j n).map fun B => (B.1, B.2.1)
  | [], _, _, _ => by simp [refBindsN]
  | (b, i) :: bd, [], j, n => by simp [refBindsN]
  | (b, i) :: bd, t :: ts, j, n => by
    by_cases hb : b = "_"
    · subst hb
      simp [refBindsN, filterMap_refBindsN bd ts (j + 1) n]
    · have hb' : (b != "_") = true := by simpa using hb
      simp [refBindsN, hb, hb', filterMap_refBindsN bd ts (j + 1) (n + 1)]

/-- A binder's payload index points at its type, and its cell is at least `n`, the cells
increasing. -/
theorem refBindsN_spec : ∀ (bd : List (String × Nat)) (ts : List Ty) (j n : Nat),
    (∀ B ∈ refBindsN bd ts j n, j ≤ B.2.2.1 ∧ ts[B.2.2.1 - j]? = some B.2.1 ∧ n ≤ B.2.2.2 ∧
      ∃ b ∈ bd, b.1 = B.1) ∧
    ((refBindsN bd ts j n).map (·.2.2.2)).Pairwise (· < ·)
  | [], _, _, _ => by simp [refBindsN]
  | _ :: _, [], _, _ => by simp [refBindsN]
  | (b, i) :: bd, t :: ts, j, n => by
    simp only [refBindsN]
    by_cases hb : (b != "_") = true
    · simp only [hb, ite_true, List.mem_cons, List.map_cons, List.pairwise_cons]
      obtain ⟨ih1, ih2⟩ := refBindsN_spec bd ts (j + 1) (n + 1)
      refine ⟨fun B hB => ?_, fun c hc => ?_, ih2⟩
      · rcases hB with rfl | hB
        · exact ⟨Nat.le_refl _, by simp, Nat.le_refl _, ⟨(b, i), .inl rfl, rfl⟩⟩
        · obtain ⟨h1, h2, h3, b', hb', he⟩ := ih1 B hB
          refine ⟨by omega, ?_, by omega, ⟨b', .inr hb', he⟩⟩
          have : B.2.2.1 - j = (B.2.2.1 - (j + 1)) + 1 := by omega
          rw [this]; simpa using h2
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hc
        have := (ih1 B hB).2.2.1; omega
    · simp only [hb, Bool.false_eq_true, ite_false]
      obtain ⟨ih1, ih2⟩ := refBindsN_spec bd ts (j + 1) n
      refine ⟨fun B hB => ?_, ih2⟩
      obtain ⟨h1, h2, h3, b', hb', he⟩ := ih1 B hB
      refine ⟨by omega, ?_, h3, ⟨b', List.mem_cons_of_mem _ hb', he⟩⟩
      have : B.2.2.1 - j = (B.2.2.1 - (j + 1)) + 1 := by omega
      rw [this]; simpa using h2

/-! ## Realizing the binders -/

theorem entTy_cons_lt' {x : String} {e : Entry} {Γ : Ctx} {n : Nat} (h : n < Γ.length) :
    Ctx.entTy ((x, e) :: Γ) n = Ctx.entTy Γ n := by
  unfold Ctx.entTy; rw [Ctx.ent_cons, ite_eq_left h]

/-- The binders of a by-borrow `match` of the enum at `l1`, each a borrow local whose cell holds a
borrow of its payload at epoch `ep1`, rooted under the scrutinee's origins `os` (`ValExt`:
`PayRoot` at a local's level and variant node, or 6c `OutPay` of a cell below the watermark), with
its variant (`VarOK`) and, shared, its epoch (`EpochOK`); under `&mut` the enum is in the cell of a
local below them (`CellRooted.mu`): the extended context is realized, without dangling borrows. -/
theorem realW_pushRefB {σ : Store} {w : Nat} {ep1 : Access} {l1 : Loc} {x : String} {mt : Bool}
    {os : List Node} :
    ∀ (Rs : List RBind) {Γ : Ctx} {env : Env},
      RealW p C σ Γ env w → Ctx.Bnd Γ → OsBnd Γ.length os →
      (mt = true → ∃ m c, l1 = .cell c ∧ m < Γ.length ∧ envAt env m = some (.cell c)) →
      (∀ B ∈ Rs, σ.cells[B.2.2.2]? =
          some ⟨B.1, some (.ref (.payload l1 x B.2.2.1) ep1 mt), true⟩ ∧ RootIn σ l1 ∧
        (mt = false → EpochOK σ (.ref (.payload l1 x B.2.2.1) ep1 mt)) ∧ (mt = true → ep1.inst = []) ∧
          VarOK σ (.ref (.payload l1 x B.2.2.1) ep1 mt) ∧
        ValExt p σ w Γ env (.ref (.payload l1 x B.2.2.1) ep1 mt) (.ref B.2.1) os) →
      RealW p C σ (pushRefB mt os Rs Γ) (envOfB (Rs.map RBind.toA) env) w ∧
        Ctx.Bnd (pushRefB mt os Rs Γ)
  | [], _, _, hr, hb, _, _, _ => ⟨hr, hb⟩
  | B :: Rs, Γ, env, hr, hb, hos, hmt, hB => by
    obtain ⟨hcell, hroot0, hep, hmi, hvar, hroot⟩ := hB B List.mem_cons_self
    have hl := real_length hr.real
    have hR : Real p C σ ((B.1, refEntry mt os B.2.1) :: Γ) ((B.1, .cell B.2.2.2) :: env) :=
      ⟨rfl, ⟨⟨_, rfl⟩, ⟨_, hcell, rfl, fun _ => rfl, fun v hv => by
        cases hv; show RootIn σ l1; exact hroot0, fun _ _ _ => rfl⟩⟩, hr.real⟩
    have hC : CellRooted p σ ((B.1, refEntry mt os B.2.1) :: Γ) ((B.1, .cell B.2.2.2) :: env) :=
      cellRooted_cons hr.rooted hb hl
        (fun r h => by
          cases h
          refine ⟨hos, fun c cell v hb' hc hv => ?_⟩
          cases hb'; rw [hcell] at hc; cases hc; cases hv
          exact ⟨hroot.rooted, fun _ => ⟨hep, hvar⟩, fun hmu => by
            obtain ⟨m, c, rfl, hm, he⟩ := hmt hmu
            cases (show mt = true from hmu)
            exact ⟨InstsRoot.of_nil (hmi rfl), fun _ => ⟨m, c, ep1, hm, he, .inr ⟨x, B.2.2.1, rfl⟩⟩⟩⟩)
        (fun t ht hr' => ⟨_, rfl⟩)
        (fun t c _ _ hb' => by cases hb'; exact ⟨_, hcell, rfl⟩)
        (fun c h => by cases h) (fun c h => by cases h) (fun hn _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (Cover.cons hl rfl (fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
          hr.rooted.cover)
        (fun _ h => by rcases h with h | h <;> cases h)
    have hX : CellsExt p σ w ((B.1, refEntry mt os B.2.1) :: Γ) ((B.1, .cell B.2.2.2) :: env) :=
      CellsExt.cons hr.ext hb hl (fun r h => by
        cases h
        refine ⟨hos, fun c cell v hb' hc hv => ?_⟩
        cases hb'; rw [hcell] at hc; cases hc; cases hv
        exact hroot)
    have hb' : Ctx.Bnd ((B.1, refEntry mt os B.2.1) :: Γ) :=
      hb.push (fun r h => by cases h; exact hos) (fun i h => by cases h)
    exact realW_pushRefB Rs (RealW.mk' hR hC hX) hb'
      (fun o ho m hm => by have := hos o ho m hm; simp only [List.length_cons]; omega)
      (fun h => by
        obtain ⟨m, c, he1, hm, he⟩ := hmt h
        exact ⟨m, c, he1, by simp only [List.length_cons]; omega,
          by rw [envAt_cons, ite_eq_left (hl ▸ hm)]; exact he⟩)
      (fun B' hB' => ⟨(hB B' (List.mem_cons_of_mem _ hB')).1,
        (hB B' (List.mem_cons_of_mem _ hB')).2.1, (hB B' (List.mem_cons_of_mem _ hB')).2.2.1,
        (hB B' (List.mem_cons_of_mem _ hB')).2.2.2.1, (hB B' (List.mem_cons_of_mem _ hB')).2.2.2.2.1,
        valExt_cons hl hos (hB B' (List.mem_cons_of_mem _ hB')).2.2.2.2.2⟩)

/-! ## The arms -/

theorem armRefs_mem (Γ : Ctx) (en : EnumDecl) (mt : Bool) (sos : List Node) :
    ∀ (pats : List Pat) (bodies : List Expr) (os : List Out),
    armRefs p C Γ en mt sos pats bodies = some os → ∀ pat ∈ pats, ∃ body,
      (pat, body) ∈ pats.zip bodies ∧
      ∃ bs ob Γ', armBinds en pat = some bs ∧ chk p C (pushRefs mt sos bs Γ) body = some ob ∧
        popRefs bs.reverse ob.ctx = some Γ' ∧
        (⟨ob.ty, Γ'.prune, ob.arr.map (armDrop bs.length), tyOs ob.ty ob.os⟩ : Out) ∈ os := by
  intro pats
  induction pats with
  | nil => intro bodies os _ pat hpat; simp at hpat
  | cons p0 ps ih =>
    intro bodies os h pat hpat
    cases bodies with
    | nil => simp [armRefs] at h
    | cons b0 bs =>
      cases hb : armBinds en p0 with
      | none => simp [armRefs, hb] at h
      | some bsv =>
        cases hc : chk p C (pushRefs mt sos bsv Γ) b0 with
        | none => simp [armRefs, hb, hc] at h
        | some ob =>
          cases hpop : popRefs bsv.reverse ob.ctx with
          | none => simp [armRefs, hb, hc, hpop] at h
          | some Γ' =>
            cases hrest : armRefs p C Γ en mt sos ps bs with
            | none => simp [armRefs, hb, hc, hpop, hrest] at h
            | some os' =>
              simp only [armRefs, hb, hc, hpop, hrest] at h
              split at h
              · contradiction
              simp only [Option.some.injEq] at h
              subst h
              rcases List.mem_cons.1 hpat with rfl | hpat'
              · exact ⟨b0, List.mem_cons_self, bsv, ob, Γ', hb, hc, hpop, List.mem_cons_self⟩
              · obtain ⟨body, hmem, bs', ob', Γ'', h1, h2, h3, h4⟩ := ih bs os' hrest pat hpat'
                exact ⟨body, List.mem_cons_of_mem _ hmem, bs', ob', Γ'', h1, h2, h3,
                  List.mem_cons_of_mem _ h4⟩

theorem selfOK_pushRefB {mt : Bool} {os : List Node} {b : Bool → Bool} :
    ∀ {Rs : List RBind} {Γ : Ctx}, SelfOK p Γ b → SelfOK p (pushRefB mt os Rs Γ) b
  | [], _, h => h
  | B :: Rs, Γ, h => show SelfOK p (pushRefB mt os Rs ((B.1, refEntry mt os B.2.1) :: Γ)) b from
      selfOK_pushRefB (SelfOK.cons (fun _ _ h => by cases h) h)

theorem susOK_pushRefB {σ : Store} {k : List Frame} {mt : Bool} {os : List Node} :
    ∀ (Rs : List RBind) {Γ : Ctx} {env : Env}, SusOK σ Γ env k →
      SusOK σ (pushRefB mt os Rs Γ) (envOfB (Rs.map RBind.toA) env) k
  | [], _, _, h => h
  | _ :: Rs, _, _, h => susOK_pushRefB Rs (susOK_cell h)

theorem finAll_pushRefB {mt : Bool} {os : List Node} {P : Nat → Prop} : ∀ (Rs : List RBind)
    {Γ : Ctx} {env : Env}, FinAll P Γ env →
      FinAll P (pushRefB mt os Rs Γ) (envOfB (Rs.map RBind.toA) env)
  | [], _, _, h => h
  | B :: Rs, Γ, env, h => by
    show FinAll P (pushRefB mt os Rs ((B.1, refEntry mt os B.2.1) :: Γ))
      (envOfB (Rs.map RBind.toA) ((B.1, .cell B.2.2.2) :: env))
    exact finAll_pushRefB Rs (FinAll.cons_iff.mpr ⟨fun _ _ _ h => (by cases h), h⟩)

theorem finOK_pushRefB {mt : Bool} {os : List Node} {n : Nat} {k : List Frame} (Rs : List RBind)
    {Γ : Ctx} {env : Env} (h : FinOK Γ env n k) :
    FinOK (pushRefB mt os Rs Γ) (envOfB (Rs.map RBind.toA) env) n k :=
  ⟨finAll_pushRefB Rs h.1, finAll_pushRefB Rs h.2⟩

theorem find_pushRefB {mt : Bool} {os : List Node} {kn : String} : ∀ (Rs : List RBind) {Γ : Ctx},
    (∀ B ∈ Rs, B.1 ≠ kn) → (pushRefB mt os Rs Γ).find kn = Γ.find kn
  | [], _, _ => rfl
  | B :: Rs, Γ, h => by
    show (pushRefB mt os Rs ((B.1, refEntry mt os B.2.1) :: Γ)).find kn = _
    rw [find_pushRefB Rs fun B' hB' => h B' (List.mem_cons_of_mem _ hB')]
    have : (B.1 == kn) = false := by simpa using h B List.mem_cons_self
    simp [Ctx.find, this]

theorem Ctx.Le.app_left (T : Ctx) {Γ Δ : Ctx} (h : Ctx.Le p Γ Δ) : Ctx.Le p (T ++ Γ) (T ++ Δ) := by
  induction T with
  | nil => exact h
  | cons a T ih => exact ⟨rfl, Entry.Le.refl _, ih⟩

/-- An arm's binders come off its context (`popRefs`, innermost first), each a borrow named as its
cell. -/
theorem popRefs_preL (P : Entry → Prop) (hP : ∀ r, P (.ref r)) :
    ∀ (L : List RBind) (Δ Γ' : Ctx), popRefs (L.map fun B => (B.1, B.2.1)) Δ = some Γ' →
    ∃ T, Δ = T ++ Γ' ∧ ∀ (env : Env) (Γk : Ctx),
      CellsPre P (L.map (·.2.2.2)) (envOfB (L.reverse.map RBind.toA) env) (T ++ Γk) env Γk
  | [], Δ, Γ', h => by
    simp only [List.map_nil, popRefs, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, fun env Γk => by simp [CellsPre, envOfB]⟩
  | B :: L, Δ, Γ', h => by
    cases Δ with
    | nil => simp [popRefs] at h
    | cons e Δ' =>
      obtain ⟨z, en⟩ := e
      cases en with
      | ref r =>
        simp only [List.map_cons, popRefs] at h
        split at h
        · rename_i hc
          obtain ⟨rfl, -⟩ := hc
          obtain ⟨T, rfl, hT⟩ := popRefs_preL P hP L Δ' Γ' h
          refine ⟨(B.1, .ref r) :: T, rfl, fun env Γk => ?_⟩
          simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
          rw [envOfB_snoc]
          exact ⟨B.1, .ref r, envOfB (L.reverse.map RBind.toA) env, T ++ Γk, rfl, rfl, hP r,
            hT env Γk⟩
        · contradiction
      | _ => simp [popRefs] at h

theorem abOKw_cellsR {σ : Store} {U : Nat → Ctx → Env → Prop} {A : List Arr} {Γ : Ctx}
    {env : Env} {x : String} {r : RefE} {c : Nat}
    (h : AbOKw p C σ (fun t Γa => U t Γa env) (A.map Arr.tail) Γ env) :
    AbOKw p C σ (fun t Γa => ∃ env1 Γ1, CellsPre (fun e => e.free p = true) [c]
      ((x, .cell c) :: env) Γa env1 Γ1 ∧ U t Γ1 env1) A ((x, .ref r) :: Γ)
      ((x, .cell c) :: env) := by
  refine ⟨fun i hi => h.1 i (by simpa [envCaps] using hi), fun r0 hr => ?_⟩
  have hr' := h.2 r0.tail (List.mem_map_of_mem hr)
  refine ⟨valOK_cell hr'.1, fun Γa hg hl hf t ht => ?_⟩
  obtain ⟨hne, ht'⟩ := tgtOf_cell ht
  match Γa, hg, r0, hl, hr' with
  | (y, a) :: Γa', ⟨hy, ha, hg'⟩, ⟨n, (_, _) :: rest, val, ops⟩, ⟨_, _, hl'⟩, hr' =>
    subst hy
    have hf' : a.guarded p = true ∧ Ctx.abortFreeTo p Γa' n = true := by
      simpa [Ctx.abortFreeTo, hne] using hf
    have hfree : a.free p = true := by
      cases a <;> first | rfl | exact absurd ha id
    exact ⟨env, Γa', ⟨y, a, env, Γa', rfl, rfl, hfree, rfl, rfl⟩, hr'.2 Γa' hg' hl' hf'.2 t ht'⟩

theorem abOK_refsN {σ : Store} (mt : Bool) (os : List Node) (R : List RBind) :
    ∀ (A : List Arr) (Γ0 : Ctx) (env0 : Env) (w n : Nat) (k : List Frame),
      AbOK p C σ (A.map (armDrop R.length)) Γ0 env0 w n k →
      AbOKw p C σ (fun t Γa => UTyN (p := p) (C := C) σ t Γa (envOfB (R.reverse.map RBind.toA) env0)
        w n (R.reverse.map (·.2.2.2)) k) A (pushRefB mt os R.reverse Γ0)
        (envOfB (R.reverse.map RBind.toA) env0) := by
  induction R with
  | nil =>
    intro A Γ0 env0 w n k h
    rw [List.length_nil, map_armDrop_zero] at h
    simp only [List.reverse_nil, List.map_nil, pushRefB, envOfB, List.foldl_nil]
    exact (abOKw_congr fun t Γa => utyN_nil).2 h
  | cons b R ih =>
    intro A Γ0 env0 w n k h
    have hlen : (b :: R).length = R.length + 1 := by simp
    rw [hlen] at h
    have h' := ih (A.map Arr.tail) Γ0 env0 w n k (by rw [arr_map_tail_drop]; exact h)
    have h2 := abOKw_cellsR (x := b.1) (r := ⟨.ref b.2.1, os, mt, false⟩) (c := b.2.2.2)
      (U := fun t Γa env => UTyN (p := p) (C := C) σ t Γa env w n (R.reverse.map (·.2.2.2)) k) h'
    have hpush : pushRefB mt os (R.reverse ++ [b]) Γ0 =
        (b.1, refEntry mt os b.2.1) :: pushRefB mt os R.reverse Γ0 := by simp [pushRefB]
    rw [List.reverse_cons, hpush, List.map_append, List.map_cons, List.map_nil, envOfB_snoc,
      List.map_append, List.map_cons, List.map_nil]
    exact (abOKw_congr fun t Γa => utyN_merge).1 h2

/-! ## The step -/

/-- `matchPlace` of a local: its level and variant node are the binders' origins. -/
theorem matchPlace_var {Γ : Ctx} {mt : Bool} {y en : String} {os : List Node} {nu : Bool}
    (h : matchPlace p Γ mt (.var y) = some (en, os, nu)) :
    ∃ m e, Γ.lvl y = some m ∧ Γ.find y = some e ∧ os = [.loc m, .variant m none] ∧
      ((∃ o, e = .loc (.enum en) o ∧ (o || copyTy p (.enum en)) = true) ∨ e = .held (.enum en)) := by
  simp only [matchPlace] at h
  rcases hl : Γ.lvl y with _ | m
  · simp [hl] at h
  rcases hf : Γ.find y with _ | e
  · simp [hl, hf] at h
  simp only [hl, hf] at h
  refine ⟨m, e, rfl, rfl, ?_⟩
  cases e with
  | loc t o =>
    cases t <;> simp at h
    obtain ⟨ho, rfl, rfl, -⟩ := h
    exact ⟨rfl, .inl ⟨o, rfl, by simpa using ho⟩⟩
  | held t =>
    cases t <;> simp at h
    obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨rfl, .inr rfl⟩
  | _ => simp at h

/-- The code of a by-borrow `match`: its scrutinee is a place `matchOk` admits, and its arms are
code. -/
theorem codeOK_matchRef {σ : Store} {Γ : Ctx} {env : Env} {k : List Frame} {ln : Nat} {mt : Bool}
    {x : Expr} {pats : List Pat} {bodies : List Expr}
    (h : CodeOK p C σ Γ env k (.match_ ln (some mt) x pats bodies)) :
    (∃ l q, x = .read l q ∧ matchOk p mt q = true) ∧ CodeArms p C σ Γ env k pats bodies := by
  rcases h with ⟨h, hs, hA⟩ | ⟨kn, ht, hs, hA, hk⟩
  · obtain ⟨l, q, rfl, hm, -, hb⟩ := W4.exprInW4m_some h
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    refine ⟨⟨l, q, rfl, hm⟩, fun j pat e _ he => .inl ⟨exprsInW4b_get hb he,
      hs.mono fun _ h' => ?_, argsIns_get hA.2 he⟩⟩
    obtain ⟨-, -, -, -, -, -, hb'⟩ := W4.finInM_some h'
    exact finsIn_get hb' he
  · obtain ⟨l, q, rfl, hm, -, hpb, hts⟩ := W4.tailInW4m_some ht
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    simp only [List.all_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hpb
    refine ⟨⟨l, q, rfl, hm⟩, fun j pat e hp he => .inr ⟨kn, (tailsInW4b_get hts he).1,
      hs.mono fun _ h' => ?_, argsIns_get hA.2 he,
      fun b hb hbk => hpb pat (List.mem_of_getElem? hp) b hb hbk, ?_⟩⟩
    · obtain ⟨-, -, -, -, -, -, -, hb'⟩ := W4.finTailM_some h'
      exact finTails_get hb' he
    · exact tailK_canc (fun hc => by simpa [cancels] using (tailsInW4b_get hts he).2 hc) hk

/-- `matchPlace` of `*y` (step 6c): `y` is a live borrow local of an enum, and the binders'
origins are what it reaches with their variant nodes. -/
theorem matchPlace_deref {Γ : Ctx} {y en : String} {os : List Node} {nu : Bool}
    (h : matchPlace p Γ false (.deref (.var y)) = some (en, os, nu)) :
    ∃ r, Γ.find y = some (.ref r) ∧ r.ty = .ref (.enum en) ∧ Γ.alive p r.os = true ∧
      os = Γ.reach r.os ++ variantsOf (Γ.reach r.os) := by
  simp only [matchPlace, Bool.false_eq_true, ite_false] at h
  split at h
  · rename_i r hfr
    split at h
    · rename_i en' hty
      split at h
      · contradiction
      · rename_i hal
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact ⟨r, hfr, hty, by simpa using hal, rfl⟩
    · contradiction
  · contradiction

/-- `matchPlace` of `self.f` (step 6d): `self` owns the enum field `f`; the binders' origins are its
state, the field and its variant node, and the path is non-unique for a `shared` clause's `self`. -/
theorem matchPlace_self {Γ : Ctx} {mt : Bool} {f en : String} {os : List Node} {nu : Bool}
    (h : matchPlace p Γ mt (.selfField f) = some (en, os, nu)) :
    ∃ n hn own, Γ.lvl "self" = some n ∧ Γ.find "self" = some (.selfS hn own) ∧
      fieldTy p hn f = some (.enum en) ∧ fieldOwned own f = true ∧
      os = [.state n, .field n f, .variant n (some f)] ∧
      nu = (handlerShared p hn && own.isNone) := by
  simp only [matchPlace] at h
  split at h
  · rename_i n hn own hl hf
    split at h
    · rename_i en' hft
      split at h
      · rename_i ho
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨n, hn, own, hl, hf, hft, ((Bool.and_eq_true _ _).mp ho).1, rfl, rfl⟩
      · contradiction
    · contradiction
  · contradiction

/-- A binder `refBindsN` keeps is named. -/
theorem refBindsN_named : ∀ (bd : List (String × Nat)) (ts : List Ty) (j n : Nat),
    ∀ B ∈ refBindsN bd ts j n, B.1 ≠ "_"
  | [], _, _, _, B, hB => by simp [refBindsN] at hB
  | _ :: _, [], _, _, B, hB => by simp [refBindsN] at hB
  | (b, i) :: bd, t :: ts, j, n, B, hB => by
    simp only [refBindsN] at hB
    by_cases hb : (b != "_") = true
    · simp only [hb, ite_true, List.mem_cons] at hB
      rcases hB with rfl | hB
      · simpa using hb
      · exact refBindsN_named bd ts (j + 1) (n + 1) B hB
    · simp only [hb, Bool.false_eq_true, ite_false] at hB
      exact refBindsN_named bd ts (j + 1) n B hB

/-- A storage node's variant node is among `variantsOf` (step 6a: `loc`; 6c: `ext`/`frame` stand
for `variantOut`). -/
theorem variant_mem_variantsOf {st : List Node} {m : Nat} (h : Node.loc m ∈ st) :
    Node.variant m none ∈ variantsOf st :=
  List.mem_filterMap.mpr ⟨.loc m, h, rfl⟩

theorem variantOut_mem_variantsOf {st : List Node} (h : OuterIn st) :
    Node.variantOut ∈ variantsOf st := by
  rcases h with h | h
  · exact List.mem_filterMap.mpr ⟨.ext, h, rfl⟩
  · exact List.mem_filterMap.mpr ⟨.frame, h, rfl⟩

/-- Storage origins below `L` have their variant nodes below `L`. -/
theorem osBnd_variantsOf {L : Nat} {st : List Node} (h : OsBnd L st) :
    OsBnd L (st ++ variantsOf st) := by
  intro o ho m hm
  rcases List.mem_append.mp ho with ho | ho
  · exact h o ho m hm
  · obtain ⟨o', ho', he⟩ := List.mem_filterMap.mp ho
    cases o' with
    | loc n =>
      simp only [Option.some.injEq] at he; subst he
      simp only [Node.lvl, Option.some.injEq] at hm; subst hm; exact h _ ho' _ rfl
    | state n =>
      simp only [Option.some.injEq] at he; subst he
      simp only [Node.lvl, Option.some.injEq] at hm; subst hm; exact h _ ho' _ rfl
    | field n f =>
      simp only [Option.some.injEq] at he; subst he
      simp only [Node.lvl, Option.some.injEq] at hm; subst hm; exact h _ ho' _ rfl
    | ext | frame =>
      simp only [Option.some.injEq] at he; subst he; simp [Node.lvl] at hm
    | _ => simp at he

/-- A borrow of a cell records no instance (`InstsRoot`: each it records is its root's). -/
theorem instsRoot_cell {c : Nat} {ep : Access} {wr : Bool} (h : InstsRoot (.ref (.cell c) ep wr)) :
    ep.inst = [] := by
  rcases hi : ep.inst with _ | ⟨⟨j, k⟩, t⟩
  · rfl
  · obtain ⟨-, f, hf⟩ := h _ _ _ rfl j k (by rw [hi]; exact List.mem_cons_self)
    simp [Loc.root] at hf

/-- Past a borrow of a cell that is calm since its epoch (`FrozenOK`) and records no instance (so
it is never fresh over an instance's own state, `Access.fresh`), the walk is calm at its referent. -/
theorem zoneCalm_through_cell {s : State} {z : Zone} {c : Nat} {ep : Access} {wr : Bool}
    (hfz : FrozenOK (s.store g) (.ref (.cell c) ep wr)) (he : ep.inst = []) :
    ZoneCalm s (z.through ep wr (ep.fresh s.insts)) (.cell c) true := by
  obtain ⟨hnw, hcalm, -⟩ := hfz
  cases wr
  · intro t ht
    obtain ⟨hf | ⟨-, hfr⟩, rfl⟩ := Zone.through_frozen ht
    · rw [List.any_eq_false]
      intro x hx
      obtain ⟨h1, h2⟩ := (hcalm _ ep rfl hf fun _ _ h => by simp [Loc.root] at h).1 x hx
      simp [h1, h2]
    · unfold Access.fresh at hfr
      split at hfr <;> simp [he] at hfr
  · exact absurd rfl (hnw _ ep)

/-- The access of a binder of `match &self.f {…}` (step 6d) records the instance, if any, at its
clause-entry count, which is the access's (`InstsRoot`). -/
theorem instsRoot_field {s : State} {i : Nat} {inst : Inst} (hi : s.insts[i]? = some inst)
    (f x : String) (j : Nat) (wr : Bool) :
    InstsRoot (.ref (.payload (.field i f) x j)
      { zoneAccess s (Zone.clear.pastHandle (some (instId i))) (.field i f) with
        seen := inst.entries } wr) := by
  rintro l ep wr' h j' c hjc
  cases h
  simp only [zoneAccess, zonePast, Zone.pastHandle, Zone.clear, mergeInst, Insts.one] at hjc
  split at hjc
  · simp at hjc
  · rename_i hne
    have hii : instId i = i := by
      unfold instId at hne ⊢
      split <;> simp_all
    simp only [hii, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at hjc
    obtain ⟨rfl, rfl⟩ := hjc
    exact ⟨by simp [entriesAt, hi], f, rfl⟩

/-- A borrow `zoneAccess` stamps is taken at the log's length. -/
theorem zoneAccess_epoch {s : State} {z : Zone} {l : Loc} :
    (zoneAccess s z l).epoch = s.writes.length := rfl

/-- A borrow taken at the log's length is calm. -/
theorem calm_length {ws : List Loc} {l : Loc} : Calm ws ws.length l := by
  intro w hw; simp [writesAfter] at hw

/-- A binder of `match &self.f {…}` (step 6d) of an exclusive instance is made of the instance's
own state (`Lies.own`; `ShCalm` by exclusivity). -/
theorem statePast_field {s : State} {i : Nat} {inst : Inst} {σ : Store} (f x : String)
    (j : Nat) (hx : Excl σ i) :
    StatePast σ (.ref (.payload (.field i f) x j)
      { zoneAccess s (Zone.clear.pastHandle (some (instId i))) (.field i f) with
        seen := inst.entries } false) := by
  rintro l ep i' f' h hr
  cases h
  simp only [Loc.root, Loc.field.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  have hp : (zoneAccess s (Zone.clear.pastHandle (some (instId i))) (.field i f)).past =
      .state .own := by
    simp [zoneAccess, zonePast, Zone.pastHandle, Zone.clear]
  exact ⟨⟨_, hp⟩, .inl hx⟩

/-- Past a borrow of a cell that records no instance the zone records none, so a borrow taken
there records none. -/
theorem zoneAccess_through_inst {s : State} {ep : Access} {wr : Bool} {fr : Fresh} {c : Nat}
    (he : ep.inst = []) : (zoneAccess s (Zone.clear.through ep wr fr) (.cell c)).inst = [] := by
  have hs : (Zone.clear.through ep wr fr).state = none ∨
      (Zone.clear.through ep wr fr).state = some [] := by
    unfold Zone.through
    split
    · right; split <;> simp [Access.insts, he, mergeInst, Zone.clear]
    · left; split <;> simp [Zone.clear]
  rcases hs with hs | hs <;> simp [zoneAccess, zonePast, hs, Loc.root]

/-- `match &y {…}` (step 6a, decision 686) or `match &mut y {…}` (step 6b) of a local, or
`match &*o {…}` (step 6c) through a borrow local: the binders are fresh cells holding borrows of the
payloads of the variant the scrutinee's cell holds, rooted by `PayRoot` (a local's cell) or
`OutPay` (a cell below the watermark) and carrying `VarOK`; the arm's body runs with them above a
`cells` frame. -/
theorem eval_matchRef {s : State} {env : Env} {Γ Γk : Ctx} {o : Out} {w n l : Nat}
    (hwf : WfState p C s) (_hmo : modeObjs s.mode = []) (hreal : RealW p C (s.store g) Γ env w)
    (henv : EnvOK w env) (hw : w ≤ s.cells.length) (hnI : n ≤ s.insts.length)
    (hfb : FinOK Γ env n s.k) (hle : o.ty ≠ .never → Ctx.Le p o.ctx Γk)
    (hkty : KTy p C (s.store g) Γk env o.ty o.os o.ab w n s.k)
    (habok : AbOK p C (s.store g) o.arr Γ env w n s.k)
    (hcap : ∀ x ∈ envCaps env, x ∈ modeCaps s.mode) (hsus : SusOK (s.store g) Γ env s.k)
    {ln : Nat} {mt : Bool} {x : Expr} {pats : List Pat} {bodies : List Expr}
    (hchk : chk p C Γ (.match_ ln (some mt) x pats bodies) = some o)
    (hcode : CodeOK p C (s.store g) Γ env s.k (.match_ ln (some mt) x pats bodies))
    (hcc : Ctx.Bnd Γ) (hph : ∀ f, s.k.head? = some f → ¬ PendRef f) :
    WP (eval (.match_ ln (some mt) x pats bodies) env) { s with line := l } (Post p C) := by
  obtain ⟨⟨l0, q, rfl, hmk⟩, hca⟩ := codeOK_matchRef hcode
  -- what `chk` saw: the scrutinee's enum `ed`, the arms' outcomes `outs` and their join
  simp only [chk] at hchk
  rcases hmp : matchPlace p Γ mt q with _ | ⟨en, os, nu⟩
  · simp [hmp] at hchk
  simp only [hmp] at hchk
  rcases hen : Check.enumDecl p en with _ | ed
  · simp [hen] at hchk
  simp only [hen] at hchk
  split at hchk
  · contradiction
  rename_i hcov
  split at hchk
  · contradiction
  rename_i hnuc
  rcases hao : armRefs p C Γ ed mt os pats bodies with _ | outs
  · simp [hao] at hchk
  simp only [hao] at hchk
  -- 6a–6c: the scrutinee is a live cell `cy` holding an enum of `en`, which the machine reaches (a
  -- local's, or what a borrow local reaches); the binders' origins `os` root its payloads
  have hcellCase : W4.mtL p mt q = true →
      ∃ cy v z, LocHolds (s.store g) (.cell cy) v ∧ VTy p (s.store g) v (.enum en) ∧
        (∀ Q : Mode → State → Prop, WP (matchRefArm env (.cell cy) z mt pats bodies)
            { s with line := l } Q →
          WP (eval (.match_ ln (some mt) (.read l0 q) pats bodies) env) { s with line := l } Q) ∧
        (mt = true → ∃ m, m < Γ.length ∧ envAt env m = some (.cell cy)) ∧
        OsBnd Γ.length os ∧ (zoneAccess { s with line := l } z (.cell cy)).inst = [] ∧
        ∀ xv j u ep, (∀ cell ty y ps, (s.store g).cells[cy]? = some cell →
            cell.val = some (.enum ty y ps) → y = xv) →
          (∀ ed vd, Check.enumDecl p en = some ed → vd ∈ ed.variants → vd.name = xv →
            vd.payload[j]? = some u) →
          (∃ ed vd, Check.enumDecl p en = some ed ∧ vd ∈ ed.variants ∧ vd.name = xv ∧
            vd.payload[j]? = some u) →
          ValExt p (s.store g) w Γ env (.ref (.payload (.cell cy) xv j) ep mt) (.ref u) os := by
    intro hC
    obtain ⟨hpp, hq⟩ := mtL_spec hC
    rcases hq with ⟨y, rfl⟩ | ⟨y, rfl, rfl, hnf⟩
    · -- a local (6a, 6b)
      obtain ⟨m, e, hlv, hfy, rfl, he⟩ := matchPlace_var hmp
      obtain ⟨m', b, hlv', hent, hce, hy, hER⟩ := real_find_at hreal.real hfy
      rw [hlv] at hlv'; cases hlv'
      have hm : m < Γ.length := Ctx.ent_lt hent
      obtain ⟨cy, rfl, hty, hok⟩ : ∃ cy, b = .cell cy ∧ Ctx.entTy Γ m = some (.enum en) ∧
          Γ.nodeOk p (.loc m) = true := by
        rcases he with ⟨o', rfl, ho⟩ | rfl
        · cases b <;> simp only [EntryReal] at hER
          exact ⟨_, rfl, by simp [Ctx.entTy, hent, Entry.ty?], by simp [Ctx.nodeOk, hent, ho]⟩
        · cases b <;> simp only [EntryReal] at hER
          exact ⟨_, rfl, by simp [Ctx.entTy, hent, Entry.ty?], by simp [Ctx.nodeOk, hent]⟩
      obtain ⟨v, hh, hv⟩ :=
        cell_holds_of_alive hreal.real hreal.rooted hce hty (by simp [isCont]) hok
      obtain ⟨cell, hcell, hlive, hval⟩ := id hh
      refine ⟨cy, v, .clear, hh, hv, fun Q h => ?_, fun _ => ⟨m, hm, hce⟩, ?_,
        by simp [zoneAccess, zonePast, Zone.clear, Loc.root],
        fun xv j u _ _ hpay hex => ?_⟩
      · simp only [eval, place, hy]
        rw [wp_bind, wp_pure]
        dsimp only
        rw [wp_bind]
        exact wp_walkTo_cells (.zero hcell hlive) rfl (fun _ h => nomatch h) h
      · intro o ho m' hm'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl <;> simp only [Node.lvl, Option.some.injEq] at hm' <;> omega
      · exact ValExt.of_loc fun l' ep u' _ hv' ht _ => by
          cases hv'; cases ht
          exact .inr (.inr (.inr (.inl ⟨m, cy, xv, j, en, ⟨by simp, by simp⟩, hce, rfl, hty, hpay,
            hex, hpp⟩)))
    · -- `*y` through a borrow local (6c): what `y` holds is a local's cell or a cell below the
      -- watermark (a parameter's referent; no handler has fields, an enum is no payload type)
      obtain ⟨r, hfy, hrty, hal, rfl⟩ := matchPlace_deref hmp
      obtain ⟨ny, b, -, hent, hce, hy, hER⟩ := real_find_at hreal.real hfy
      cases b <;> simp only [EntryReal] at hER
      rename_i co
      obtain ⟨-, cello, hco, hlo, hso, hvto, -⟩ := hER
      obtain ⟨vo, hvo⟩ := Option.isSome_iff_exists.mp (hso rfl)
      have hvto' : VTy p (s.store g) vo r.ty := vty_of_vtyC (hvto vo hvo) (by rw [hrty]; rfl)
      rw [hrty] at hvto'
      obtain ⟨lo, epo, wro, rfl⟩ : ∃ l ep wr, vo = .ref l ep wr := by cases vo <;> simp_all [VTy]
      have hol : OsLive Γ.length r.os := osLive_of_alive hal
      have hos : OsBnd Γ.length (Γ.reach r.os ++ variantsOf (Γ.reach r.os)) :=
        osBnd_variantsOf (osLive_of_alive (Ctx.alive_reach hal)).2
      have henum : ∀ e ∈ p.enums, ∀ vd ∈ e.variants, ∀ t ∈ vd.payload, payloadW2 t = true :=
        fun e he => (frag_enum hwf.frag e he).2
      -- `y`'s borrow records no instance but its root's (`InstsRoot`)
      have hino : InstsRoot (.ref lo epo wro) := by
        cases hmu : r.mu
        · exact (hreal.rooted.epoch ny r co cello _ hent hmu hol hce hco hvo).2.2.2.2.2.1
        · exact hreal.rooted.muInst ny r co cello _ hent hmu hce hco hvo
      have hmach : ∀ {cy : Nat} {cell : Cell}, lo = .cell cy → s.cells[cy]? = some cell →
          cell.live = true →
          ZoneCalm { s with line := l } (Zone.clear.through epo wro (epo.fresh s.insts))
            (.cell cy) true →
          ∀ Q : Mode → State → Prop,
          WP (matchRefArm env (.cell cy) (Zone.clear.through epo wro (epo.fresh s.insts)) false
            pats bodies)
            { s with line := l } Q →
          WP (eval (.match_ ln (some false) (.read l0 (.deref (.var y))) pats bodies) env)
            { s with line := l } Q := fun {cy cell} hlo' hcell hlive hzc Q h => by
        subst hlo'
        simp only [eval]
        rw [wp_bind]
        refine wp_place_derefs (x := y) hy 1 ?_
        dsimp only
        rw [wp_bind]
        exact wp_walkTo_cells (.step hco hlo hvo (.zero hcell hlive))
          ⟨(fun _ h => nomatch h), fun cell' d ep wr hc' hv' => by
            change (s.store g).cells[co]? = some cell' at hc'
            rw [hco] at hc'; cases hc'; rw [hvo] at hv'; cases hv'
            exact ⟨instsRoot_cell hino, rfl⟩⟩ hzc h
      -- `y` is no `match &mut` binder (whose value borrows a payload), so its borrow of a cell
      -- is calm since its epoch
      have hzo : ∀ cy, lo = .cell cy →
          ZoneCalm { s with line := l } (Zone.clear.through epo wro (epo.fresh s.insts))
            (.cell cy) true := by
        intro cy hlo'
        subst hlo'
        cases hmu : r.mu
        · exact zoneCalm_through_cell
            (hreal.rooted.epoch ny r co cello _ hent hmu hol hce hco hvo).2.2.2.2.1
            (instsRoot_cell hino)
        · -- a writing entry (`let r = &mut x`, decision 8120): past its whole-cell borrow, taken
          -- from the clear zone, the walk is in no shared borrow's zone
          obtain ⟨_, c', _, -, -, h⟩ := hreal.rooted.mu ny r co cello _ hent hmu hol hce hco hvo
          rcases h with ⟨h, -⟩ | ⟨_, _, h⟩
          · cases h; exact zoneCalm_clear_through
          · cases h
      rcases hreal.ext ny r co cello _ hent hce hco hvo lo epo (.enum en) rfl hrty hol with
        (⟨m, cy, hm, hcey, rfl, hty, -⟩ | ⟨m, i, hn, own, f, -, -, -, -, -, hft⟩ |
          ⟨m, j, f, -, -, -, ⟨inst, hd, caps, q', -, -, hfh, hq', hqn', -⟩, -, hfb⟩ | hpr) | ⟨hxo, hext⟩ |
          ⟨⟨-, -, -, hpu, -⟩, -⟩
      · -- a local's cell: its level and variant node are among the origins (`PayRoot`)
        have hmr : Node.loc m ∈ Γ.reach r.os := Ctx.reachF_self Γ _ r.os hm
        obtain ⟨v, hh, hv⟩ := cell_holds_of_alive hreal.real hreal.rooted hcey hty
          (by simp [isCont]) (List.all_eq_true.mp hal _ hmr)
        obtain ⟨cell, hcell, hlive, hval⟩ := id hh
        refine ⟨cy, v, _, hh, hv, hmach rfl hcell hlive (hzo cy rfl), fun h => absurd h (by decide),
          hos, zoneAccess_through_inst (instsRoot_cell hino),
          fun xv j u _ _ hpay hex => ValExt.of_loc fun l' ep u' _ hv' ht _ => ?_⟩
        cases hv'; cases ht
        exact .inr (.inr (.inr (.inl ⟨m, cy, xv, j, en,
          ⟨List.mem_append_left _ hmr, List.mem_append_right _ (variant_mem_variantsOf hmr)⟩,
          hcey, rfl, hty, hpay, hex, hpp⟩)))
      · obtain ⟨hd, q, hfh, hq, hqn, -⟩ := fieldTy_spec hft.1
        have hmem : hd ∈ p.handlers := by
          unfold findHandler at hfh; exact List.mem_of_find?_eq_some hfh
        have h0 := hnf hd hmem q hq; rw [hqn] at h0; rw [h0] at hft; cases hft.2
      · have hmem : hd ∈ p.handlers := by
          unfold findHandler at hfh; exact List.mem_of_find?_eq_some hfh
        have h0 := hnf hd hmem q' hq'; rw [hqn'] at h0; rw [h0] at hfb; cases hfb
      · have hpu : payloadW2 (.enum en) = true := by
          rcases hpr with hpr | hpr
          · exact (hpr.payload henum).1
          · exact (hpr.payload henum).1
        simp [payloadW2] at hpu
      · -- a parameter's referent (`ext`/`frame`): a cell below the watermark, whose variant
        -- node is `variantOut` (`OutPay`)
        rw [hrty] at hext
        obtain ⟨cy, rfl, hcw, hR, -, -, -, -, v, hh, hv, -⟩ :=
          (extR_ref hext).resolve_right fun ⟨_, _, _, _, _, _, hp, _⟩ => by simp [payloadW2] at hp
        obtain ⟨cell, hcell, hlive, hval⟩ := id hh
        have hxo' : OuterIn (Γ.reach r.os) := hxo.reach
        refine ⟨cy, v, _, hh, hv, hmach rfl hcell hlive (hzo cy rfl), fun h => absurd h (by decide),
          hos, zoneAccess_through_inst (instsRoot_cell hino),
          fun xv j u _ hvar hpay hex => fun l' ep u' _ hv' ht _ => ?_⟩
        cases hv'; cases ht
        obtain ⟨ed', vd', hed', hvd', -, hju⟩ := hex
        exact .inr (.inr ⟨⟨hxo'.mono (List.subset_append_left _ _),
          List.mem_append_right _ (variantOut_mem_variantsOf hxo'), ⟨cy, xv, j, rfl⟩,
          payTy_W2 hwf.frag hed' hvd' hju, hpp⟩,
          fun c' x' j' h => by cases h; exact hcw, hR.1, locHolds_payload hh hv hvar hpay⟩)
      · simp [payloadW2] at hpu
  -- the scrutinee, at `l1`: 6a–6c a cell; 6d field `f` of a clause's or a borrowing `finally`'s
  -- `self`, present (`field_present`): `shared`, where every binder is `_` (`nu`), or exclusive,
  -- whose binders borrow the field's payloads (`FPayRoot`) at the instance's entry count
  obtain ⟨l1, z1, ep1, v, hv, hreach, harm, hmt, hos, hbind⟩ :
      ∃ (l1 : Loc) (z1 : Zone) (ep1 : Access) (v : Value), VTy p (s.store g) v (.enum en) ∧
        (∀ Q : Mode → State → Prop, WP (matchRefArm env l1 z1 mt pats bodies)
            { s with line := l } Q →
          WP (eval (.match_ ln (some mt) (.read l0 q) pats bodies) env) { s with line := l } Q) ∧
        (∀ ty vn ps (pat : Pat) body (Q : Mode → State → Prop), v = .enum ty vn ps →
          armFor pats bodies vn = some (pat, body) → pat.binders.length = ps.length →
          Q (.eval body (refRes pat.binders.zipIdx ({ s with line := l } : State).cells.length
              env []).1)
            { ({ s with line := l } : State) with
              cells := ({ s with line := l } : State).cells ++ refCells l1 vn ep1 mt pat.binders.zipIdx,
              k := .cells (refRes pat.binders.zipIdx ({ s with line := l } : State).cells.length
                env []).2 :: ({ s with line := l } : State).k,
              parent := ({ s with line := l } : State).parent ++ [z1.via] } →
          WP (matchRefArm env l1 z1 mt pats bodies) { s with line := l } Q) ∧
        (mt = true → ∃ m c, l1 = .cell c ∧ m < Γ.length ∧ envAt env m = some (.cell c)) ∧
        OsBnd Γ.length os ∧
        ((∀ pat ∈ pats, ∀ b ∈ pat.binders, b.1 = "_") ∨
          (∃ cy, l1 = .cell cy ∧ ep1.epoch = s.writes.length ∧ ep1.inst = [] ∧ ∃ cell,
            (s.store g).cells[cy]? = some cell ∧
            cell.val = some v ∧
            ∀ xv j u, (∀ cell ty y ps, (s.store g).cells[cy]? = some cell →
                cell.val = some (.enum ty y ps) → y = xv) →
              (∀ ed vd, Check.enumDecl p en = some ed → vd ∈ ed.variants → vd.name = xv →
                vd.payload[j]? = some u) →
              (∃ ed vd, Check.enumDecl p en = some ed ∧ vd ∈ ed.variants ∧ vd.name = xv ∧
                vd.payload[j]? = some u) →
              ValExt p (s.store g) w Γ env (.ref (.payload (.cell cy) xv j) ep1 mt) (.ref u) os) ∨
          ∃ i f, l1 = .field i f ∧ i < s.insts.length ∧
            (∀ ty vn ps, v = .enum ty vn ps → ∀ j (σ' : Store), σ'.insts = s.insts →
              σ'.writes = s.writes →
              (mt = false → EpochOK σ' (.ref (.payload (.field i f) vn j) ep1 mt))) ∧
            ∀ xv j u, (∀ ed vd, Check.enumDecl p en = some ed → vd ∈ ed.variants → vd.name = xv →
                vd.payload[j]? = some u) →
              (∃ ed vd, Check.enumDecl p en = some ed ∧ vd ∈ ed.variants ∧ vd.name = xv ∧
                vd.payload[j]? = some u) →
              ∀ σ' : Store, ValExt p σ' w Γ env (.ref (.payload (.field i f) xv j) ep1 mt) (.ref u) os) := by
    rcases matchOk_spec hmk with hC | ⟨f, rfl, rfl, hsh, hfin⟩
    · obtain ⟨cy, v, z, ⟨cell, hcell, hlive, hval⟩, hv, hreach, hmt, hos, hinst, hroot⟩ :=
        hcellCase hC
      refine ⟨.cell cy, z,
        { zoneAccess { s with line := l } z (.cell cy) with
          via := ({ s with line := l } : State).parent.length + 1 }, v, hv, hreach,
        fun ty vn ps pat body Q hv' hfind hlen h => ?_, fun h => ?_, hos,
        .inr (.inl ⟨cy, rfl, rfl, hinst, cell, hcell, hval,
          fun xv j u => hroot xv j u _⟩)⟩
      · subst hv'; exact wp_matchRefArm_cell env hcell hlive hval hfind hlen h
      · obtain ⟨m, hm, he⟩ := hmt h; exact ⟨m, cy, rfl, hm, he⟩
    · -- 6d: `self` of a clause, or of a `finally` that still owns the field (`SelfReal`);
      -- `shared`, where `check₂` admits no named binder through it (`nu`), or exclusive
      obtain ⟨n, hn, own, hlv, hfs, hft, howned, rfl, rfl⟩ := matchPlace_self hmp
      obtain ⟨n', b, hlv', hent, hce, hy, hER⟩ := real_find_at hreal.real hfs
      rw [hlv] at hlv'; cases hlv'
      cases b <;> simp only [EntryReal] at hER
      rename_i i
      have hSR := hER
      obtain ⟨inst, hd, caps, hi, hk, hfh, ha, -, hlink⟩ := hER
      obtain ⟨hd', q, hfh', hq, hqn, hqt⟩ := fieldTy_spec hft
      rw [hfh] at hfh'; cases hfh'
      have hmem : hd ∈ p.handlers := by
        unfold findHandler at hfh; exact List.mem_of_find?_eq_some hfh
      have hfi := hwf.scope.fields i inst hi
      rw [hk] at hfi
      obtain ⟨-, -, hfty, hcp, -, hpres⟩ := hfi
      obtain ⟨v, hv⟩ := field_present hreal.rooted hent hce hSR hi hk hfh hq hqn
        (fun ha' q' hq' hc' => hcp ha' q' hq' (by rw [hwf.prog]; exact hc'))
        hpres howned hmk
      rw [← hqn] at hv
      have hvt0 := hfty q hq v hv
      rw [hqn] at hv
      rw [hqt, hwf.prog] at hvt0
      have hvt : VTy p (s.store g) v (.enum en) := by
        cases v <;> first | exact hvt0 | (simp [VTy] at hvt0)
      have hany : inst.fields.any (·.1 == f) = true := by
        obtain ⟨e, he, -⟩ := Option.bind_eq_some_iff.mp hv
        have h1 := List.find?_some he
        exact List.any_eq_true.mpr ⟨e, List.mem_of_find?_eq_some he, h1⟩
      have hnL : n < Γ.length := Ctx.ent_lt hent
      refine ⟨.field i f, Zone.clear.pastHandle (some (instId i)),
        { zoneAccess { s with line := l } (Zone.clear.pastHandle (some (instId i))) (.field i f) with
          seen := inst.entries, via := ({ s with line := l } : State).parent.length + 1 },
        v, hvt, fun Q h => ?_,
        fun ty vn ps pat body Q hv' hfind hlen h => ?_, fun h => absurd h (by decide), ?_, ?_⟩
      · simp only [eval, place, hy]
        rw [wp_bind, wp_pure]
        dsimp only
        rw [wp_bind]
        unfold walkTo
        rw [wp_bind]
        simp only [walk]
        rw [wp_bind]
        refine wp_checkRoot_field hi ha hany ?_
        simp only [enterZone, Loc.root]
        rw [wp_bind, wp_pure, wp_pure, wp_bind]
        refine wp_frozenAt (zoneCalm_pastHandle zoneCalm_clear) ?_
        rw [wp_pure]
        exact h
      · subst hv'; exact wp_matchRefArm_field env hi ha hany hv hfind hlen h
      · intro o ho m' hm'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl <;> simp only [Node.lvl, Option.some.injEq] at hm' <;> omega
      cases hshd : hd.shared
      · -- exclusive: the binders borrow the field's payloads (`FPayRoot`), no parameter holding one
        have hpp : W4.payParam p = false := hsh.resolve_right fun h0 => by
          rcases h0 hd hmem with h0 | h0
          · rw [h0] at hq; cases hq
          · rw [hshd] at h0; cases h0
        have hshF : handlerShared p hn = false := by simp [handlerShared, hfh, hshd]
        have hownB : own = none ∨ finBorrows p hn = true := by
          cases own with
          | none => exact .inl rfl
          | some fs =>
            right
            have hfb := hlink rfl
            rcases hfin hd hmem with h0 | h0 | ⟨-, -, hbm, -⟩
            · rw [h0] at hq; cases hq
            · rw [h0] at hfb; cases hfb
            · exact finBorrows_of_finBm hfh hbm
        refine .inr (.inr ⟨i, f, rfl, (List.getElem?_eq_some_iff.mp hi).1,
          fun ty vn ps hv' j σ' hσ hσw _ => ?_, fun xv j u hpay hex σ' => ?_⟩)
        · subst hv'
          refine ⟨fun _ _ _ _ h => (by cases h), VarOK.of_not fun _ _ _ _ _ h => (by cases h),
            fun i' f' x' j' ep' _ h _ => ?_, WriteOK.of_not fun _ _ h => (by cases h),
            ⟨fun _ _ h => (by cases h), fun _ _ h _ hr => by cases h; exact absurd rfl (hr i f),
              fun _ _ _ _ h _ _ _ _ => by cases h; rw [hσw]; exact calm_length⟩,
            instsRoot_via (instsRoot_field (s := { s with line := l }) hi f vn j false),
            statePast_via (statePast_field (s := { s with line := l }) (inst := inst) f vn j
              ⟨inst, hd, caps, by rw [hσ]; exact hi, hk, hshd⟩)⟩
          cases h
          exact ⟨inst, by rw [hσ]; exact hi, rfl, fun ty' y ps' h1 => by
            rw [hv] at h1; cases h1; rfl⟩
        · exact ValExt.of_loc fun l' ep u' _ hv' ht _ => by
            cases hv'; cases ht
            exact .inr (.inr (.inr (.inr ⟨n, i, hn, own, f, xv, j, en, ⟨by simp, by simp, by simp⟩,
              hce, rfl, hent, hshF, hownB, hft, hpay, hex, hpp, hmk⟩)))
      · -- `shared`: every binder is `_`
        have hsh' : handlerShared p hn = true := by simp [handlerShared, hfh, hshd]
        have hown0 : own = none := by
          cases own with
          | none => rfl
          | some fs =>
            have hfb := hlink rfl
            rcases hfin hd hmem with h0 | h0 | ⟨-, h0, -, -⟩
            · rw [h0] at hq; cases hq
            · rw [h0] at hfb; cases hfb
            · rw [hshd] at h0; cases h0
        subst hown0
        simp only [hsh', Option.isNone_none, Bool.and_self, Bool.true_and, List.any_eq_true,
          bne_iff_ne, ne_eq, not_exists, not_and, Decidable.not_not] at hnuc
        exact .inl fun pat hp b hb => hnuc pat hp b hb
  -- the value: an enum of a variant `vd` of `ed`, whose arm `pat` the match runs
  obtain ⟨ty, vn, pl, rfl⟩ : ∃ ty vn pl, v = .enum ty vn pl := by
    cases v <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd hv (by simp [VTy])
  simp only [VTy] at hv
  obtain ⟨-, -, -, en', vd, hen', hvd, hvn, hpl⟩ := hv
  have hen_eq : en' = ed := Option.some.inj (hen'.symm.trans hen)
  subst en'
  have hen_mem : ed ∈ p.enums := by
    unfold Check.enumDecl at hen; exact List.mem_of_find?_eq_some hen
  have hVnodup := nodup_of_flatMap_mem (fun e => e.variants.map fun v => v.name) p.enums
    (check₂_variants hwf.checked) ed hen_mem
  have hcov' : coverOK ed pats = true := by simpa using hcov
  simp only [coverOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    beq_iff_eq] at hcov'
  obtain ⟨hnodup, hcv⟩ := hcov'
  obtain ⟨pat, hpat, hpv⟩ := hcv vd hvd
  have hpv' : pat.variant = vn := hpv.trans hvn
  obtain ⟨body, hmem, bs, ob, Γ', hbs, hc, hpop, hmemOs⟩ :=
    armRefs_mem Γ ed mt _ pats bodies outs hao pat hpat
  obtain ⟨o1, os1, rfl⟩ : ∃ o1 os1, outs = o1 :: os1 := by
    cases outs with
    | nil => simp at hmemOs
    | cons o1 os1 => exact ⟨o1, os1, rfl⟩
  simp only at hchk
  obtain ⟨vd0, hfind0, hlen0, hbs0⟩ := armBinds_spec hbs
  have hvf : ed.variants.find? (fun v => v.name == vn) = some vd := by
    rw [← hvn]; exact variant_find_of_nodup ed.variants hVnodup hvd
  rw [hpv'] at hfind0
  have hvd0 : vd0 = vd := Option.some.inj (hfind0.symm.trans hvf)
  subst vd0
  obtain ⟨vs, rfl, hsf⟩ := payVTy_some pl vd.payload hpl
  have hbsn : bs = (refBindsN pat.binders vd.payload 0 s.cells.length).map
      fun B => (B.1, B.2.1) :=
    hbs0.trans ((filterMap_armBindsN pat.binders vd.payload 0).symm.trans
      (filterMap_refBindsN pat.binders vd.payload 0 s.cells.length))
  subst hbsn
  have hlen : pat.binders.length = (vs.map some).length := by
    rw [List.length_map]; exact hlen0.trans (sforall_length hsf)
  have hfind : armFor pats bodies vn = some (pat, body) := by
    have := armFor_of_mem pats bodies pat body hnodup hmem
    rwa [hpv'] at this
  -- the machine
  refine hreach _ (harm _ _ _ pat body _ rfl hfind hlen ?_)
  -- the arm's state but for the tag its binders share (`Post` reads no tag tree)
  refine (Post_parent (x := s.parent)).mp ?_
  rw [refRes_closed pat.binders vd.payload 0 s.cells.length env [] hlen0, List.nil_append]
  have hcellsIdx := refCells_index l1 vn ep1 mt pat.binders vd.payload 0 s.cells
    s.cells.length rfl
  have hspec := refBindsN_spec pat.binders vd.payload 0 s.cells.length
  have hnamed := refBindsN_named pat.binders vd.payload 0 s.cells.length
  have hnew : ∀ c ∈ refCells l1 vn ep1 mt pat.binders.zipIdx, cellValObjs c = [] :=
    refCells_noObj _ _ _ _ _
  have hagree : StoreAgree (· < s.cells.length) (s.store g)
      ⟨s.cells ++ refCells l1 vn ep1 mt pat.binders.zipIdx, s.objs, s.insts, g, s.conts,
        s.writes, s.acts, s.parent, s.writeVia⟩ :=
    storeAgree_append _ _ _ _ _ (fun _ h => h) (refCells_noCont _ _ _ _ _)
  generalize hRs : refBindsN pat.binders vd.payload 0 s.cells.length = Rs
    at hcellsIdx hspec hnamed hc hpop hmemOs ⊢
  rw [pushRefs_eqB mt] at hc
  have hrW0 := realW_mono (hagree.weaken (cellsOr_lt (real_cells_lt hreal.real) hw))
    (SelfKeep.of_insts rfl) (FldAll.of_insts rfl).ref hreal
  obtain ⟨hrealW', hbnd'⟩ := realW_pushRefB Rs hrW0 hcc hos hmt
    (fun B hB => by
      obtain ⟨-, h2, -, b, hb, hbe⟩ := hspec.1 B hB
      rcases hbind with hnone | ⟨cy, rfl, hep1, hinst, cell, hcell, hval, hroot⟩ |
        ⟨i, f, rfl, hil, hepf, hrootf⟩
      · exact absurd (hbe ▸ hnone pat hpat b hb) (hnamed B hB)
      rotate_left
      · -- a payload of an exclusive `self`'s field (step 6d)
        refine ⟨hcellsIdx B hB, hil, hepf _ _ _ rfl B.2.2.1 _ rfl rfl,
          (fun h => by obtain ⟨_, _, h', -⟩ := hmt h; cases h'),
          VarOK.of_not fun _ _ _ _ _ h => (by cases h),
          hrootf vn B.2.2.1 B.2.1 (fun ed' vd' h1 h3 h4 => ?_)
            ⟨ed, vd, hen, hvd, hvn, by simpa using h2⟩ _⟩
        rw [hen] at h1; cases h1
        have : vd' = vd := by
          have := variant_find_of_nodup ed.variants hVnodup h3
          rw [h4, hvf] at this; exact (Option.some.inj this).symm
        subst this; simpa using h2
      have hcy : cy < s.cells.length := (List.getElem?_eq_some_iff.mp hcell).1
      have hcell1 : (s.cells ++ refCells (.cell cy) vn ep1 mt pat.binders.zipIdx)[cy]? =
          some cell := by
        rw [List.getElem?_append_left hcy]; exact hcell
      have hvarB : VarOK (⟨s.cells ++ refCells (.cell cy) vn ep1 mt pat.binders.zipIdx, s.objs,
          s.insts, g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩ : Store)
          (.ref (.payload (.cell cy) vn B.2.2.1) ep1 mt) := by
        intro c' x' j' ep' _ h cell' ty' y' ps' h1 h2
        cases h
        change (s.cells ++ refCells (.cell cy) vn ep1 mt pat.binders.zipIdx)[cy]? = some cell' at h1
        rw [hcell1] at h1; cases h1
        rw [hval] at h2; cases h2; rfl
      refine ⟨hcellsIdx B hB, show cy < (s.cells ++ _).length by simp only [List.length_append]; omega,
        fun hmt0 => ⟨fun _ _ _ _ h => (by cases h), hvarB,
          FVarOK.of_not fun _ _ _ _ _ _ h => (by cases h),
          fun _ _ h _ _ hr => (by cases h; simp [Loc.root] at hr), ?_⟩, fun _ => hinst, hvarB,
        (hroot vn B.2.2.1 B.2.1 (fun cell' ty' y' ps' h1 h2 => ?_)
        (fun ed' vd' h1 h3 h4 => ?_) ⟨ed, vd, hen, hvd, hvn, by simpa using h2⟩).mono
        hagree.objs hagree.insts (fun c hc => hagree.cells c (Nat.lt_of_lt_of_le hc hw))
        (hagree.hops_grow fun c hc => Nat.lt_of_lt_of_le hc hw)
        (hagree.writes.weaken fun c hc => Nat.lt_of_lt_of_le hc hw)⟩
      · -- the binder of a `match &`, taken at the log's length (or past a handle), is calm: no
        -- write since, and the payload holds a scalar
        subst hmt0
        refine ⟨⟨fun _ _ h => (by cases h), fun l0 ep0 h hne _ => ?_,
          fun _ _ _ _ h hr => by cases h; simp [Loc.root] at hr⟩,
          (fun _ _ _ h j c hjc => by cases h; rw [hinst] at hjc; cases hjc),
          fun _ _ _ _ h hr => by cases h; simp [Loc.root] at hr⟩
        cases h
        refine ⟨fun w' hw' => ?_, fun v' hh' => ?_⟩
        · rw [hep1] at hw'; simp [writesAfter] at hw'
        · obtain ⟨ty', ps', ⟨cell'', h1, -, h3⟩, h4⟩ := hh'
          change (s.cells ++ refCells (.cell cy) vn ep1 false pat.binders.zipIdx)[cy]? =
            some cell'' at h1
          rw [hcell1] at h1; cases h1
          rw [hval] at h3; cases h3
          obtain ⟨pv, hj, hpvs⟩ := payVTy_get hpl (by simpa using h2)
          rw [hj] at h4; cases h4
          rintro l1 ep1' rfl
          simp [ScalarVTy] at hpvs
      · have hcell' : s.cells[cy]? = some cell := hcell
        change s.cells[cy]? = some cell' at h1
        rw [hcell'] at h1; cases h1
        rw [hval] at h2; cases h2; rfl
      · rw [hen] at h1; cases h1
        have : vd' = vd := by
          have := variant_find_of_nodup ed.variants hVnodup h3
          rw [h4, hvf] at this; exact (Option.some.inj this).symm
        subst this; simpa using h2)
  -- the arm's outcome below the join
  have hOm := joinArms_spec os1 o1 o hchk _ hmemOs
  have hOa := joinArms_arr os1 o1 o hchk _ hmemOs
  have hab' : ob.ab = true → o.ab = true := fun h =>
    Out.ab_of_sub hOa (by simpa [Out.ab] using h)
  have hkm : KTy p C (s.store g) Γk env ob.ty (tyOs ob.ty ob.os) ob.ab w n s.k := by
    by_cases hnv : ob.ty = .never
    · rw [hnv]; exact kty_ab (kty_never hkty) hab'
    · obtain ⟨hT, -, hsub⟩ := hOm hnv
      have hT' : o.ty = ob.ty := hT
      exact kty_ab (kty_os_sub hsub (by rw [← hT']; exact hkty)) hab'
  have hpop' : popRefs (Rs.reverse.map fun B => (B.1, B.2.1)) ob.ctx = some Γ' := by
    simpa [List.map_reverse] using hpop
  obtain ⟨T, hTc, hCP⟩ := popRefs_preL
    (fun e => (∃ Tx o, e = .loc Tx o ∧ (o && md p Tx) = false) ∨ ∃ r, e = .ref r)
    (fun r => .inr ⟨r, rfl⟩) Rs.reverse ob.ctx Γ' hpop'
  have hCP0 := hCP env Γk
  rw [List.reverse_reverse, List.map_reverse] at hCP0
  have hLe : ob.ty ≠ .never → Ctx.Le p ob.ctx (T ++ Γk) := fun hne => by
    obtain ⟨hT, hle', -⟩ := hOm hne
    have hT' : o.ty = ob.ty := hT
    rw [hTc]
    exact Ctx.Le.app_left T (Ctx.Le.trans (Ctx.Le.prune Γ')
      (Ctx.Le.trans hle' (hle (by rw [hT']; exact hne))))
  -- what may abort in the arm
  have hsubA : ∀ r ∈ ob.arr.map (armDrop Rs.reverse.length), r ∈ o.arr := fun r hr =>
    hOa r (by simpa using hr)
  have hAB0 : AbOK p C ⟨s.cells ++ refCells l1 vn ep1 mt pat.binders.zipIdx, s.objs, s.insts,
      g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩ (ob.arr.map (armDrop Rs.reverse.length))
      Γ env w n s.k :=
    abOK_mono_keep ((hagree.weaken fun c hc => Nat.lt_of_lt_of_le hc hw).e0 rfl)
      (InstKeep.of_insts rfl) (PendFz.of_append rfl rfl) (abOKw_sub hsubA habok)
  have hAB := abOK_refsN mt os Rs.reverse ob.arr Γ env w n s.k hAB0
  simp only [List.reverse_reverse] at hAB
  have hABk : AbOK p C ⟨s.cells ++ refCells l1 vn ep1 mt pat.binders.zipIdx, s.objs, s.insts,
      g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩ ob.arr (pushRefB mt os Rs Γ)
      (envOfB (Rs.map RBind.toA) env) w n (.cells (Rs.map (·.2.2.2)) :: s.k) :=
    abOKw_mono (InstsLe.refl _) (fun t Γa h => by rw [UTy]; exact .inl h) hAB
  -- the arm's code
  have hcode' : CodeOK p C ⟨s.cells ++ refCells l1 vn ep1 mt pat.binders.zipIdx, s.objs,
      s.insts, g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩ (pushRefB mt os Rs Γ)
      (envOfB (Rs.map RBind.toA) env) (.cells (Rs.map (·.2.2.2)) :: s.k) body := by
    obtain ⟨j, hj1, hj2⟩ := mem_zip_idx hmem
    rcases hca j pat body hj1 hj2 with h | ⟨kn, h1, hs, ha, hnb, h2⟩
    · exact .inl ⟨h.1, selfOK_pushRefB h.2.1, h.2.2⟩
    · have hne : ∀ B ∈ Rs, B.1 ≠ kn := fun B hB he => by
        obtain ⟨-, -, -, b, hb, hbe⟩ := hspec.1 B hB
        exact hnb b hb (hbe.trans he)
      have hneA : ∀ B ∈ Rs.map RBind.toA, B.1 ≠ kn := fun B hB => by
        obtain ⟨B', hB', rfl⟩ := List.mem_map.mp hB; exact hne B' hB'
      refine .inr ⟨kn, h1, selfOK_pushRefB hs, ha, tailK_push (lookup_envOfB _ env hneA)
        (fun c hc => by rw [cellsOf_envOfB]; exact List.mem_append_right _ hc)
        (fun c hc => by
          rw [cellsOf_envOfB]
          exact List.mem_append_left _ (by simpa [RBind.toA, List.map_reverse] using hc))
        (fun y b hb => mem_envOfB _ env hb)
        (tailK_ctx (fun t o hf => ⟨o, by rw [find_pushRefB Rs hne]; exact hf⟩)
          (tailK_mono hagree.insts h2))⟩
  have hEnv : EnvOK w (envOfB (Rs.map RBind.toA) env) := envOK_binds _ env henv
    (fun c hc B hB => by
      obtain ⟨B', hB', rfl⟩ := List.mem_map.mp hB
      exact Nat.lt_of_lt_of_le (real_cells_lt hreal.real c hc) (hspec.1 B' hB').2.2.1)
    (by simpa [List.map_map, Function.comp_def, RBind.toA] using hspec.2)
    (fun B hB => by
      obtain ⟨B', hB', rfl⟩ := List.mem_map.mp hB
      exact Nat.le_trans hw (hspec.1 B' hB').2.2.1)
  refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, pushRefB mt os Rs Γ, T ++ Γk,
    ob, w, n, hrealW', hEnv, by simp only [List.length_append]; omega, hnI,
    (finOK_pushRefB Rs hfb).cons _, hc, hLe, ?_, hABk, hcode',
    susOK_push (X := [.cells _]) (freshWB_of (by simp))
      (susOK_pushRefB Rs (susOK_mono hagree.insts hsus)), hbnd'⟩, ?_, ?_, hwf.frozen, hwf.noalias,
    hwf.acts,
    hwf.nabnd.step (pop := []) (push := [.cells (Rs.map (·.2.2.2))]) (base := s.k) rfl rfl
      (by simp) (by simp [Frame.params?]) (NaFw.app rfl (refCells_noCont _ _ _ _ _) rfl rfl)
      fun a' h' => ⟨a', h', rfl, rfl⟩,
    hwf.pend.frames (pop := []) (push := [.cells (Rs.map (·.2.2.2))]) (base := s.k) rfl rfl
      (by simp [PendRef]) hph rfl⟩
  · rw [KTy]
    exact .inl ⟨env, Γk, envPre_of_cellsPre hCP0, fun _ => hCP0,
      kty_mono_keep ((hagree.weaken fun c hc => Nat.lt_of_lt_of_le hc hw).e0 rfl)
        (InstKeep.of_insts rfl) (PendFz.of_append rfl rfl) hkm⟩
  · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob' h1 h2 => ⟨ob', h1, h2⟩
    have hc0 : cellObjs (refCells l1 vn ep1 mt pat.binders.zipIdx) = [] :=
      cellObjs_nil_of _ hnew
    simp only [heldObjs, modeObjs, frameObjs, cellObjs_append, hc0, List.flatMap_cons,
      List.count_append, List.nil_append, List.append_nil]
    omega
  · exact inv_step (s := s) (pop := []) (push := [.cells (Rs.map (·.2.2.2))]) (base := s.k)
      rfl rfl rfl (by simp) (by simp [frameInst])
      (by
        rintro x (hx | ⟨f, hf, hx⟩)
        · exact .inl (hcap x (by simpa [modeCaps, envCaps_envOfB] using hx))
        · simp only [List.mem_singleton] at hf; subst hf; simp [frameCaps] at hx)
      (Kept.of_agree hagree) (by simp) (by simp) hwf.scope

end KW.Soundness
