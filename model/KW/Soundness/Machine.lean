/-
Specs of the machine helpers W₂ reaches, as weakest preconditions (`WP`).
-/
module

public import KW.Soundness.Static
public import KW.Soundness.Walk

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert} {g : Ghost}

theorem dropOK_objs {σ σ' : Store} {v : Value} (ho : σ'.objs = σ.objs) (h : DropOK p σ v) :
    DropOK p σ' v := by
  refine ⟨?_, h.2⟩
  replace h := h.1
  cases v <;> simp only [DropOwnOK] at h ⊢ <;> first | trivial | exact h | (rw [ho]; exact h)

theorem cellSafe_kill {cells : List Cell} {objs : List Obj} {insts : List Inst}
    {pairs : Ghost} {conts : List Cont} {writes : List Loc} {acts acts' : List Act}
    {par wv : List Nat} {c c' : Nat}
    (h : CellSafe p ⟨cells, objs, insts, pairs, conts, writes, acts, par, wv⟩ c') :
    CellSafe p ⟨killCell cells c, objs, insts, pairs, conts, writes, acts', par, wv⟩ c' := by
  obtain ⟨cell, h1, h2⟩ := h
  by_cases hc : c' = c
  · subst hc
    exact ⟨{ cell with live := false, val := none }, by simp [killCell, getElem?_upd, h1],
      by simp⟩
  · exact ⟨cell, by simpa [killCell, getElem?_upd, hc] using h1,
      fun v hv => dropOK_objs rfl (h2 v hv)⟩

/-- `naEndCell`'s update is the filter whether or not an activation holds the cell. -/
theorem naEndCell_eq (s : State) (c : Nat) :
    (if s.acts.any (·.cell == c) then { s with acts := s.acts.filter (·.cell != c) } else s) =
      { s with acts := s.acts.filter (·.cell != c) } := by
  split
  · rfl
  · rename_i h
    have hf : s.acts.filter (·.cell != c) = s.acts :=
      List.filter_eq_self.mpr fun a ha => by
        simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at h
        simpa using h a ha
    rw [hf]

theorem wp_endCells {s : State} {Q : Unit → State → Prop} (cs : List Nat) (hp : s.prog = p)
    (hsafe : ∀ c ∈ cs, CellSafe p (s.store g) c)
    (h : Q () { s with cells := killCells s.cells cs.reverse,
                       acts := s.acts.filter fun a => !cs.contains a.cell }) :
    WP (endCells cs) s Q := by
  unfold endCells
  rw [wp_bind]
  have hsafe' : ∀ c ∈ cs.reverse, CellSafe p (s.store g) c := fun c hc => hsafe c (by simpa using hc)
  have hrev : (fun a : Act => !cs.contains a.cell) = fun a => !cs.reverse.contains a.cell := by
    funext a; simp
  rw [hrev] at h
  generalize cs.reverse = l at hsafe' h
  clear hsafe hrev
  induction l generalizing s with
  | nil =>
    have hn : s.acts.filter (fun a => !([] : List Nat).contains a.cell) = s.acts := by simp
    rw [hn] at h
    exact h
  | cons c l ih =>
    rw [List.forIn_cons, wp_bind, wp_bind]
    refine wp_cellAt c fun cell hc => ?_
    rw [wp_bind]
    refine wp_modifyCell _ _ ?_
    obtain ⟨cell', hc', hdrop⟩ := hsafe' c (List.mem_cons_self ..)
    simp only [State.store] at hc'
    rw [hc] at hc'; cases hc'
    have hsafe2 : ∀ c' ∈ l, CellSafe p
        (({ s with cells := upd s.cells c (fun x => { x with live := false, val := none }),
                   acts := s.acts.filter (·.cell != c) }).store g) c' :=
      fun c' hc' => cellSafe_kill (hsafe' c' (List.mem_cons_of_mem _ hc'))
    have hQ := ih (s := { s with
        cells := upd s.cells c (fun x => { x with live := false, val := none }),
        acts := s.acts.filter (·.cell != c) }) hp hsafe2 (by
      have hf : (s.acts.filter (·.cell != c)).filter (fun a => !l.contains a.cell) =
          s.acts.filter fun a => !(c :: l).contains a.cell := by
        rw [List.filter_filter]; congr 1; funext a
        by_cases hac : a.cell = c <;> simp [hac]
      rw [hf]; exact h)
    dsimp only
    cases hv : cell.val with
    | none =>
      unfold naEndCell
      rw [wp_bind, wp_modify, wp_pure, naEndCell_eq]
      exact hQ
    | some v =>
      simp only
      rw [wp_bind, droppedAt_eq (fun o ho => by rw [ho] at hv; exact (hdrop _ hv).1)
        (hdrop v hv).2]
      refine wp_droppedOwn (g := g) p _ _ hp (hdrop v hv).1 ?_
      unfold naEndCell
      rw [wp_bind, wp_modify, wp_pure, naEndCell_eq]
      exact hQ

theorem wp_dropAll {s : State} {Q : Unit → State → Prop} (name : String) (vs : List Value)
    (hp : s.prog = p) (hv : ∀ v ∈ vs, DropOK p (s.store g) v) (h : Q () s) :
    WP (dropAll name vs) s Q := by
  unfold dropAll
  rw [wp_bind]
  induction vs with
  | nil => exact h
  | cons v vs ih =>
    rw [List.forIn_cons, wp_bind, wp_bind]
    exact wp_dropped p _ _ hp (hv v (List.mem_cons_self ..))
      (ih fun v hv' => hv v (List.mem_cons_of_mem _ hv'))

theorem copyable_flat {w : Value} (h : FlatV w) : copyable w = pure true := by
  cases w <;> simp_all [FlatV, copyable]

theorem copyV_flat {w : Value} (h : FlatV w) : copyV w = pure w := by
  cases w with
  | ref l a wr => cases wr <;> simp_all [FlatV, copyV]
  | _ => simp_all [FlatV, copyV]

theorem copyablePs_flat : ∀ {ps : List (Option Value)}, FlatPs ps → copyablePs ps = pure true
  | [], _ => rfl
  | none :: ps, h => by
    simp only [copyablePs, copyablePs_flat fun pl hpl w hw => h pl (List.mem_cons_of_mem _ hpl) w hw]
  | some w :: ps, h => by
    simp only [copyablePs, copyable_flat (h _ (List.mem_cons_self ..) w rfl),
      copyablePs_flat fun pl hpl w' hw => h pl (List.mem_cons_of_mem _ hpl) w' hw, pure_bind,
      Bool.and_true]

theorem copyPs_flat : ∀ {ps : List (Option Value)}, FlatPs ps → copyPs ps = pure ps
  | [], _ => rfl
  | none :: ps, h => by
    simp only [copyPs, copyPs_flat fun pl hpl w hw => h pl (List.mem_cons_of_mem _ hpl) w hw,
      pure_bind]
  | some w :: ps, h => by
    simp only [copyPs, copyV_flat (h _ (List.mem_cons_self ..) w rfl),
      copyPs_flat fun pl hpl w' hw => h pl (List.mem_cons_of_mem _ hpl) w' hw, pure_bind]

theorem copyV_enum_flat {ty : String} {x : String} {ps : List (Option Value)} (h : FlatPs ps) :
    copyV (.enum ty x ps) = pure (.enum ty x ps) := by
  simp only [copyV, copyPs_flat h, pure_bind]

/-- A value `v` read out of cell `c`: a copy of a copyable value (a fresh object for a bitcopy
struct; an `&mut` reborrowed with a fresh tag, `copyRes`), otherwise the value moves out of the
cell. Restated for per-borrow tags over `copyRes` (per-borrow-tags.md). -/
theorem wp_takeVal {s : State} {Q : Value → State → Prop} {c : Nat} {v : Value}
    (hpl : ∀ t x ps, v = .enum t x ps → FlatPs ps) (hfobj : ∀ o fs, v ≠ .fobj o fs)
    (hbox : ∀ o, v ≠ .box o)
    (hmove : (∃ q, v = .cont q) ∨ (∃ q, v = .queue q) ∨
      (∃ t x ps, v = .enum t x ps ∧ (findEnum s.prog t).any (·.copy) = false) →
      Q v { s with cells := upd s.cells c fun y => { y with val := none } })
    (hplain : (∀ o, v ≠ .obj o) → (∀ q, v ≠ .cont q) → (∀ q, v ≠ .queue q) →
      (∀ t x ps, v = .enum t x ps → (findEnum s.prog t).any (·.copy) = true) →
      Q (copyRes s v).1 (copyRes s v).2)
    (hobj : ∀ o ob, v = .obj o → s.objs[o]? = some ob → bitcopy s.prog ob.ty = true →
      Q (.obj s.objs.length) { s with objs := s.objs ++ [⟨ob.ty, false, false, none⟩] })
    (hobjm : ∀ o ob, v = .obj o → s.objs[o]? = some ob → bitcopy s.prog ob.ty = false →
      Q v { s with cells := upd s.cells c fun y => { y with val := none } }) :
    WP (do if ← copyable v then copyV v else do modifyCell c fun y => { y with val := none }; pure v)
      s Q := by
  cases v with
  | enum t x ps =>
    have hf := hpl t x ps rfl
    simp only [copyable, copyablePs_flat hf, pure_bind, Bool.and_true]
    rw [wp_bind, wp_bind, wp_get, wp_pure]
    cases hb : (findEnum s.prog t).any (·.copy)
    · simp only [Bool.false_eq_true, ite_false]
      rw [wp_bind]; exact wp_modifyCell _ _ (hmove (.inr (.inr ⟨t, x, ps, rfl, hb⟩)))
    · simp only [ite_true]
      exact wp_copyV_res (by simp) (by simp) (by rintro _ _ _ ⟨⟩; exact copyPs_flat hf)
        (hplain (by simp) (by simp) (by simp) (by rintro t' x' ps' h; cases h; exact hb))
  | obj o =>
    simp only [copyable]
    rw [wp_bind, wp_bind, wp_get, wp_bind]
    refine wp_objAt o fun ob hob => ?_
    rw [wp_pure]
    cases hb : bitcopy s.prog ob.ty with
    | true =>
      simp only [ite_true, copyV]
      rw [wp_bind]
      refine wp_objAt o fun ob' hob' => ?_
      rw [hob] at hob'; cases hob'
      rw [wp_bind]
      exact wp_newObj _ (hobj o ob rfl hob hb)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [wp_bind]
      exact wp_modifyCell _ _ (hobjm o ob rfl hob hb)
  | cont q =>
    simp only [copyable]; rw [wp_bind, wp_pure]; simp only [Bool.false_eq_true, ite_false]
    rw [wp_bind]; exact wp_modifyCell _ _ (hmove (.inl ⟨q, rfl⟩))
  | queue q =>
    simp only [copyable]; rw [wp_bind, wp_pure]; simp only [Bool.false_eq_true, ite_false]
    rw [wp_bind]; exact wp_modifyCell _ _ (hmove (.inr (.inl ⟨q, rfl⟩)))
  | fobj o fs => exact absurd rfl (hfobj o fs)
  | box o => exact absurd rfl (hbox o)
  | unit | int _ | bool _ | str _ | ref _ _ _ | gen _ _ _ =>
    simp only [copyable]; rw [wp_bind, wp_pure]; simp only [ite_true]
    exact wp_copyV_res (by simp) (by simp) (by simp)
      (hplain (by simp) (by simp) (by simp) (by intro _ _ _ h; cases h))

/-- Taking a local: its cell's value, as `wp_takeVal` (restated over `copyRes`). -/
theorem wp_takeVar {s : State} {Q : Value → State → Prop} {env : Env} {x : String} {c : Nat}
    {cell : Cell} {v : Value} (hl : lookup env x = some (.cell c)) (hc : s.cells[c]? = some cell)
    (hlive : cell.live = true) (hv : cell.val = some v) (hpl : ∀ t x ps, v = .enum t x ps → FlatPs ps)
    (hfobj : ∀ o fs, v ≠ .fobj o fs) (hbox : ∀ o, v ≠ .box o)
    (hmove : (∃ q, v = .cont q) ∨ (∃ q, v = .queue q) ∨
      (∃ t x ps, v = .enum t x ps ∧ (findEnum s.prog t).any (·.copy) = false) →
      Q v { s with cells := upd s.cells c fun y => { y with val := none } })
    (hplain : (∀ o, v ≠ .obj o) → (∀ q, v ≠ .cont q) → (∀ q, v ≠ .queue q) →
      (∀ t x ps, v = .enum t x ps → (findEnum s.prog t).any (·.copy) = true) →
      Q (copyRes s v).1 (copyRes s v).2)
    (hobj : ∀ o ob, v = .obj o → s.objs[o]? = some ob → bitcopy s.prog ob.ty = true →
      Q (.obj s.objs.length) { s with objs := s.objs ++ [⟨ob.ty, false, false, none⟩] })
    (hobjm : ∀ o ob, v = .obj o → s.objs[o]? = some ob → bitcopy s.prog ob.ty = false →
      Q v { s with cells := upd s.cells c fun y => { y with val := none } }) :
    WP (takeVar env x) s Q := by
  unfold takeVar
  simp only [hl]
  rw [wp_bind]
  refine wp_cellAt c fun cell' hc' => ?_
  rw [hc] at hc'; cases hc'
  simp only [hlive, hv, Bool.not_true, Bool.false_eq_true, ite_false]
  exact wp_takeVal hpl hfobj hbox hmove hplain hobj hobjm

/-- Reading a local: its cell's value, as `wp_takeVal`, after the access is noted (`naNote`):
a copy is a read, a move a write, through tag `0` (`Zone.clear`). Restated over `copyRes`. -/
theorem wp_readVar {s : State} {Q : Value → State → Prop} {env : Env} {x : String} {c : Nat}
    {cell : Cell} {v : Value} (hl : lookup env x = some (.cell c)) (hc : s.cells[c]? = some cell)
    (hlive : cell.live = true) (hv : cell.val = some v) (hpl : ∀ t x ps, v = .enum t x ps → FlatPs ps)
    (hfobj : ∀ o fs, v ≠ .fobj o fs) (hbox : ∀ o, v ≠ .box o)
    (hmove : (∃ q, v = .cont q) ∨ (∃ q, v = .queue q) ∨
      (∃ t x ps, v = .enum t x ps ∧ (findEnum s.prog t).any (·.copy) = false) →
      Q v { naNote s (.cell c) 0 true with cells := upd s.cells c fun y => { y with val := none } })
    (hplain : (∀ o, v ≠ .obj o) → (∀ q, v ≠ .cont q) → (∀ q, v ≠ .queue q) →
      (∀ t x ps, v = .enum t x ps → (findEnum s.prog t).any (·.copy) = true) →
      Q (copyRes (naNote s (.cell c) 0 false) v).1 (copyRes (naNote s (.cell c) 0 false) v).2)
    (hobj : ∀ o ob, v = .obj o → s.objs[o]? = some ob → bitcopy s.prog ob.ty = true →
      Q (.obj s.objs.length)
        { naNote s (.cell c) 0 false with objs := s.objs ++ [⟨ob.ty, false, false, none⟩] })
    (hobjm : ∀ o ob, v = .obj o → s.objs[o]? = some ob → bitcopy s.prog ob.ty = false →
      Q v { naNote s (.cell c) 0 true with cells := upd s.cells c fun y => { y with val := none } }) :
    WP (readVar env x) s Q := by
  unfold readVar readLoc
  simp only [hl]
  rw [wp_bind]
  refine wp_walkTo_cells (z' := .clear) (.zero hc hlive) rfl (fun _ h => nomatch h) ?_
  simp only [slotVal]
  rw [wp_bind, wp_bind]
  refine wp_cellAt c fun cell' hc' => ?_
  rw [hc] at hc'; cases hc'
  rw [wp_pure]
  simp only [hv, Zone.clear, naAccess, setSlot]
  cases v with
  | enum t x ps =>
    have hf := hpl t x ps rfl
    simp only [copyable, copyablePs_flat hf, pure_bind, Bool.and_true]
    rw [wp_bind, wp_bind, wp_get, wp_pure]
    cases hb : (findEnum s.prog t).any (·.copy)
    · simp only [Bool.false_eq_true, ite_false]
      rw [wp_bind, wp_modify, wp_bind]
      refine wp_modifyCell _ _ ?_
      rw [wp_pure, naNote_cells]
      exact hmove (.inr (.inr ⟨t, x, ps, rfl, hb⟩))
    · simp only [ite_true]
      rw [wp_bind, wp_modify]
      exact wp_copyV_res (by simp) (by simp) (by rintro _ _ _ ⟨⟩; exact copyPs_flat hf)
        (hplain (by simp) (by simp) (by simp) (by rintro t' x' ps' h; cases h; exact hb))
  | obj o =>
    simp only [copyable]
    rw [wp_bind, wp_bind, wp_get, wp_bind]
    refine wp_objAt o fun ob hob => ?_
    rw [wp_pure]
    cases hb : bitcopy s.prog ob.ty with
    | true =>
      simp only [ite_true, copyV]
      rw [wp_bind, wp_modify, wp_bind]
      refine wp_objAt o fun ob' hob' => ?_
      rw [naNote_objs, hob] at hob'; cases hob'
      rw [wp_bind]
      refine wp_newObj _ ?_
      rw [naNote_objs]; exact hobj o ob rfl hob hb
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [wp_bind, wp_modify, wp_bind]
      refine wp_modifyCell _ _ ?_
      rw [wp_pure, naNote_cells]
      exact hobjm o ob rfl hob hb
  | cont q =>
    simp only [copyable]; rw [wp_bind, wp_pure]; simp only [Bool.false_eq_true, ite_false]
    rw [wp_bind, wp_modify, wp_bind]
    refine wp_modifyCell _ _ ?_
    rw [wp_pure, naNote_cells]
    exact hmove (.inl ⟨q, rfl⟩)
  | queue q =>
    simp only [copyable]; rw [wp_bind, wp_pure]; simp only [Bool.false_eq_true, ite_false]
    rw [wp_bind, wp_modify, wp_bind]
    refine wp_modifyCell _ _ ?_
    rw [wp_pure, naNote_cells]
    exact hmove (.inr (.inl ⟨q, rfl⟩))
  | fobj o fs => exact absurd rfl (hfobj o fs)
  | box o => exact absurd rfl (hbox o)
  | unit | int _ | bool _ | str _ | ref _ _ _ | gen _ _ _ =>
    simp only [copyable]; rw [wp_bind, wp_pure]; simp only [ite_true]
    rw [wp_bind, wp_modify]
    exact wp_copyV_res (by simp) (by simp) (by simp)
      (hplain (by simp) (by simp) (by simp) (by intro _ _ _ h; cases h))

theorem wp_capArgs {s : State} {env : Env} :
    ∀ (cs : List String) {Q : List Nat → State → Prop},
      (∀ ids : List Nat, ids.length = cs.length →
        (∀ (j : Nat) (c : String) (i : Nat), cs[j]? = some c → ids[j]? = some i →
          lookup env c = some (.cap i)) → Q ids s) →
      WP (capArgs env cs) s Q
  | [], Q, h => h [] rfl (by simp)
  | c :: cs, Q, h => by
    unfold capArgs
    rw [List.mapM_cons, wp_bind]
    unfold cap
    split
    · rename_i i hi
      rw [wp_pure, wp_bind]
      refine wp_capArgs cs fun ids hlen hids => ?_
      rw [wp_pure]
      refine h (i :: ids) (by simp [hlen]) ?_
      intro j c' i' hc hi'
      cases j with
      | zero => simp at hc hi'; subst hc; subst hi'; exact hi
      | succ j => exact hids j c' i' (by simpa using hc) (by simpa using hi')
    · exact wp_ill _

/-- The environment and cells `bindParams` builds, as a pure function. -/
def bindLoop : List (Param × Value) → Nat → Env → List Nat → Env × List Nat
  | [], _, env, cs => (env, cs)
  | (q, _) :: l, n, env, cs => bindLoop l (n + 1) ((q.name, .cell n) :: env) (cs ++ [n])

def newCells (l : List (Param × Value)) : List Cell := l.map fun (q, v) => ⟨q.name, some v, true⟩

theorem wp_bindParams {s : State} {Q : Env × List Nat → State → Prop} (env : Env) (ps : List Param)
    (vs : List Value) (hlen : ps.length = vs.length)
    (h : Q (bindLoop (ps.zip vs) s.cells.length env [])
      { s with cells := s.cells ++ newCells (ps.zip vs) }) :
    WP (bindParams env ps vs) s Q := by
  unfold bindParams
  have hne : (ps.length != vs.length) = false := by simp [hlen]
  simp only [hne, Bool.false_eq_true, ite_false]
  rw [wp_bind]
  have h' : Q (bindLoop (ps.zip vs) s.cells.length (env, ([] : List Nat)).1
      (env, ([] : List Nat)).2) { s with cells := s.cells ++ newCells (ps.zip vs) } := h
  generalize ps.zip vs = l at h' ⊢
  generalize (env, ([] : List Nat)) = acc at h' ⊢
  clear h
  induction l generalizing s acc with
  | nil =>
    simp only [bindLoop, newCells, List.map_nil, List.append_nil] at h'
    exact h'
  | cons qv l ih =>
    obtain ⟨q, v⟩ := qv
    rw [List.forIn_cons, wp_bind, wp_bind]
    refine wp_newCell _ _ ?_
    rw [wp_pure]
    apply ih
    simpa [bindLoop, newCells, List.append_assoc] using h'

theorem wp_destroyObj {s : State} {Q : Mode → State → Prop} {o : Nat} {ob : Obj} {env : Env}
    (hob : s.objs[o]? = some ob) (hd : ob.destroyed = false) (hl : isLinear s.prog ob.ty = false)
    (hcaps : ((findStruct s.prog ob.ty).map (·.dropCaps)).getD [] = [])
    (hglue : ∀ body, (findStruct s.prog ob.ty).bind (·.drop) = some body →
      Q (.eval body [("self", .selfObj o)]) { s with k := .dropBody o :: s.k })
    (hnone : (findStruct s.prog ob.ty).bind (·.drop) = none →
      Q (.ret .unit) { s with objs := upd s.objs o fun x => { x with destroyed := true } }) :
    WP (destroyV env none (.obj o)) s Q := by
  unfold destroyV checkObj
  rw [wp_bind, wp_bind]
  refine wp_objAt o fun ob' hob' => ?_
  rw [hob] at hob'; cases hob'
  simp only [hd, Bool.false_eq_true, ite_false]
  rw [wp_pure, wp_bind, wp_get, wp_bind]
  refine wp_objAt o fun ob' hob' => ?_
  rw [hob] at hob'; cases hob'
  simp only [hl, Bool.false_eq_true, ite_false]
  split
  · rename_i body hb
    rw [hcaps]
    simp only [glueEnv, glueEnv.bySite]
    rw [wp_bind, wp_pure, wp_bind]
    exact wp_push _ (by rw [wp_pure]; simpa using hglue body hb)
  · rename_i hb
    rw [wp_bind]; exact wp_modifyObj _ _ (hnone hb)

theorem wp_discarded_linear {s : State} {Q : Unit → State → Prop} {o : Nat} {ob : Obj}
    (name : String) (hob : s.objs[o]? = some ob) (hl : isLinear s.prog ob.ty = true)
    (h : Q () s) : WP (discarded name (.obj o)) s Q := by
  unfold discarded
  rw [wp_bind, wp_get, wp_bind]
  refine wp_objAt o fun ob' hob' => ?_
  rw [hob] at hob'; cases hob'
  split
  · exact h
  · split
    · exact h
    · rename_i sd hsd
      have : (sd.destr == .linear) = true := by simpa [isLinear, hsd] using hl
      simp only [this, ite_true]
      exact h

theorem wp_leak_obj {s : State} {Q : Unit → State → Prop} (name : String) (o : Nat)
    (h : Q () { s with objs := upd s.objs o fun x => { x with leaked := true } }) :
    WP (leak name (.obj o)) s Q := h

theorem wp_leak_plain {s : State} {Q : Unit → State → Prop} (name : String) (v : Value)
    (ho : ∀ o, v ≠ .obj o) (hc : ∀ q, v ≠ .cont q) (hq : ∀ q, v ≠ .queue q)
    (hf : ∀ o fs, v ≠ .fobj o fs) (hb : ∀ o, v ≠ .box o) (h : Q () s) :
    WP (leak name v) s Q := by
  cases v <;> simp_all [leak] <;> exact h

theorem destroyDeep_flat {v : Value} (hv : FlatV v) : destroyDeep v = pure () := by
  cases v <;> simp_all [FlatV, destroyDeep]

theorem destroyPs_flat : ∀ (ps : List (Option Value)), FlatPs ps → destroyPs ps = pure ()
  | [], _ => rfl
  | none :: ps, h => by
      simp only [destroyPs]
      exact destroyPs_flat ps fun pl hm w hw => h pl (by simp [hm]) w hw
  | some v :: ps, h => by
      simp only [destroyPs]
      rw [destroyDeep_flat (h (some v) (by simp) v rfl), pure_bind]
      exact destroyPs_flat ps fun pl hm w hw => h pl (by simp [hm]) w hw

/-- Destroying a value that is not an enum, not an object, and not a continuation or queue
needs no state; an enum is destroyed when its declared type is not linear and its payloads
are flat. -/
theorem wp_destroyV_plain {s : State} {Q : Mode → State → Prop} {env : Env} {v : Value}
    (hl : ∀ ty vn pl, v = .enum ty vn pl → enumLinear s.prog ty = false ∧ FlatPs pl)
    (hvo : ∀ o, v ≠ .obj o) (hvc : ∀ q, v ≠ .cont q) (hvq : ∀ q, v ≠ .queue q)
    (hvf : ∀ o fs, v ≠ .fobj o fs) (hvb : ∀ o, v ≠ .box o)
    (h : Q (.ret .unit) s) : WP (destroyV env none v) s Q := by
  by_cases hen : ∃ ty vn pl, v = .enum ty vn pl
  · obtain ⟨ty, vn, pl, rfl⟩ := hen
    obtain ⟨hlin, hf⟩ := hl ty vn pl rfl
    unfold destroyV
    rw [wp_bind, wp_get]
    simp only [hlin, Bool.false_eq_true, ite_false]
    rw [destroyPs_flat pl hf, wp_bind, wp_pure, wp_pure]
    exact h
  · have hd : destroyV env none v = pure (.ret .unit) := by
      cases v <;> simp_all [destroyV]
    rw [hd, wp_pure]; exact h

/-- A halt where the run noted no frozen-referent nor `noalias` hit is the halt. -/
theorem machine_wp_haltStop {α : Type} {s : State} {Q : α → State → Prop} (m : String)
    (tr : List String) (hfz : s.frozen = none) (hna : s.noalias = none) :
    WP (haltStop m tr : M α) s Q := by
  unfold haltStop
  rw [wp_bind, wp_get]
  simp only [hfz]
  rw [wp_bind, wp_get]
  simp only [hna]
  exact wp_halt _ _

/-- A root handler's op: `Throw` unwinds to the root, `Panic`/`Fatal`/`Process` halt, the others
return `()`. -/
theorem wp_perform_root {s : State} {Q : Mode → State → Prop} {i : Nat} {inst : Inst}
    {eff : String} (op : String) (args : List Value) (hi : s.insts[i]? = some inst)
    (ha : inst.active = true) (hk : inst.kind = .root eff) (hfz : s.frozen = none)
    (hna : s.noalias = none)
    (habort : rootOp eff = .aborts → Q (.unwind ⟨i, .raise op args⟩) s)
    (hret : rootOp eff = .returns → ∀ tr, Q (.ret .unit) { s with trace := tr }) :
    WP (perform i op args) s Q := by
  unfold perform
  rw [wp_bind]
  refine wp_instAt i fun inst' hi' => ?_
  rw [hi] at hi'; cases hi'
  simp only [ha, Bool.not_true, Bool.false_eq_true, ite_false, hk]
  unfold rootOp at habort hret
  split
  · rw [wp_bind, wp_get]; exact machine_wp_haltStop _ _ hfz hna
  · rw [wp_bind, wp_get]; exact machine_wp_haltStop _ _ hfz hna
  · rw [wp_bind, wp_get]; exact machine_wp_haltStop _ _ hfz hna
  · exact habort (by first | simp | decide)
  · rw [wp_bind]; exact wp_emit _ (hret (by first | simp | decide) _)
  · rw [wp_bind]; exact wp_emit _ (hret (by first | simp | decide) _)
  · exact hret (by first | simp | decide) s.trace
  · exact hret (by first | simp | decide) s.trace
  · exact hret (by first | simp | decide) s.trace
  · exact wp_ill _

theorem wp_thenDo_fn {s : State} {Q : Mode → State → Prop} (fd : FnDecl) (ids : List Nat)
    (vs : List Value) (env : Env) (hc : fd.caps.length = ids.length)
    (hp : fd.params.length = vs.length)
    (hnb : (∀ v ∈ vs, ∀ o, v ≠ .box o) ∧ ∀ v ∈ vs, holdsBox v = false)
    (h : let cenv := (fd.caps.zip ids).foldl (fun e (q, c) => (q.name, Bind.cap c) :: e) []
      let r := bindLoop (fd.params.zip vs) s.cells.length cenv []
      WP (naEnter fd.name fd.params r.2) { s with cells := s.cells ++ newCells (fd.params.zip vs) }
        fun _ s' => Q (.eval fd.body r.1) { s' with k := .call r.2 :: s'.k }) :
    WP (thenDo (.fn fd ids) vs env) s Q := by
  unfold thenDo
  have hne : (fd.caps.length != ids.length) = false := by simp [hc]
  simp only [hne, Bool.false_eq_true, ite_false]
  rw [wp_bind]
  refine wp_bindParams _ _ _ hp ?_
  rw [wp_bind, noteParamOwners_eq hnb.1 hnb.2, wp_pure, wp_bind]
  exact wp_mono h fun _ s' hq => by rw [wp_bind]; exact wp_push _ (by rw [wp_pure]; exact hq)

theorem wp_args {s : State} {Q : Mode → State → Prop} (es : List Expr) (env : Env) (t : Then)
    (k : List Value → M Mode) (hnil : es = [] → WP (k []) s Q)
    (hcons : ∀ e rest, es = e :: rest → Q (.eval e env) { s with k := .args rest [] env t :: s.k }) :
    WP (args es env t k) s Q := by
  unfold args
  split
  · exact hnil rfl
  · rename_i e rest
    rw [wp_bind]; exact wp_push _ (hcons e rest rfl)

/-! ## One transition -/

theorem wp_stepM_eval {s : State} {Q : Unit → State → Prop} {e : Expr} {env : Env}
    (hm : s.mode = .eval e env)
    (h : WP (eval e env) { s with line := e.line } fun m s' => Q () { s' with mode := m }) :
    WP stepM s Q := by
  cases s; simp only at hm; subst hm
  unfold stepM
  rw [wp_bind, wp_get, wp_bind, wp_set, wp_bind]
  exact h

theorem wp_stepM_ret {s : State} {Q : Unit → State → Prop} {v : Value} {f : Frame}
    {k : List Frame} (hm : s.mode = .ret v) (hk : s.k = f :: k)
    (h : WP (retFrame f v) { s with k := k } fun m s' => Q () { s' with mode := m }) :
    WP stepM s Q := by
  cases s; simp only at hm hk; subst hm; subst hk
  unfold stepM
  rw [wp_bind, wp_get, wp_bind, wp_set, wp_bind]
  exact h

theorem wp_stepM_unwind {s : State} {Q : Unit → State → Prop} {u : Unwind} {f : Frame}
    {k : List Frame} (hm : s.mode = .unwind u) (hk : s.k = f :: k)
    (h : WP (unwindFrame f u) { s with k := k } fun m s' => Q () { s' with mode := m }) :
    WP stepM s Q := by
  cases s; simp only at hm hk; subst hm; subst hk
  unfold stepM
  rw [wp_bind, wp_get, wp_bind, wp_set, wp_bind]
  exact h

/-- `step` is a `stepM` run unless the stack is empty in `ret` or `unwind` mode. -/
theorem step_of_wp {s : State} {P : State → Prop}
    (hne : ∀ v, s.mode = .ret v → s.k ≠ []) (hnu : ∀ u, s.mode = .unwind u → s.k ≠ [])
    (h : WP stepM s fun _ s' => P s') :
    (∀ m d l, step s ≠ .stuck m d l) ∧ (∀ s', step s = .next s' → P s') := by
  have hstep : step s = match stepM.run s with
      | .ok ((), s') => .next s'
      | .error (.halt m tr) => .final (.halt m) tr
      | .error (.viol m d) => .stuck m d (match s.mode with | .eval e _ => e.line | _ => s.line)
      | .error (.ill w) => .illFormed w
      | .error .limit => .inconclusive := by
    unfold step
    cases hm : s.mode with
    | eval e env => rfl
    | ret v =>
      cases hk : s.k with
      | nil => exact absurd hk (hne v hm)
      | cons f k => rfl
    | unwind u =>
      cases hk : s.k with
      | nil => exact absurd hk (hnu u hm)
      | cons f k => rfl
  unfold WP at h
  rw [hstep]
  simp only [StateT.run]
  revert h
  cases stepM s with
  | ok r =>
    obtain ⟨⟨⟩, s'⟩ := r
    intro h
    exact ⟨fun _ _ _ => nofun, fun s'' h' => by cases h'; exact h⟩
  | error e =>
    cases e <;> intro h <;> first | exact absurd h id | exact ⟨fun _ _ _ => nofun, nofun⟩

end KW.Soundness
