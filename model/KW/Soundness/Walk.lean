/-
Specs of the machine's place walk for borrows (W₄ steps 5a, 5b): a borrow taken of a local
(`&x`, `&*…*x`) refers to a cell, so a dereference chain the fragment follows starts at a cell and
hops from cell to cell; on a cell root `checkAccess` is a no-op and `epochOf` is `zoneAccess`, at
the run's write stamp. A borrow of handler state (`&self.f`, 5b) refers to a field, which holds no
borrow, so a chain may end with one hop into a field; `checkAccess` skips `shared` state and passes
on an exclusive instance whose entry count is the borrow's (`Access.seen`, 5b-excl). Each slot a
walk leaves and the place it reaches are calm against the zone there (`ZoneCalm`, `ChainCalm`;
decision 6510), so `frozenAt` leaves the state as it is.
-/
module

public import KW.Soundness.Wp
public import KW.Soundness.Noalias

@[expose] public section

namespace KW.Soundness

open KW.W2

/-- No frozen-referent hit at `l` in zone `z`: `frozenAt z l whole` leaves the state as it is. -/
def ZoneCalm (s : State) (z : Zone) (l : Loc) (whole : Bool) : Prop :=
  ∀ t, z.freeze = .frozen t →
    (writesAfter s.writes t).any (fun w => l.within w || (whole && w.within l)) = false

/-- What `copyV` yields from state `s` on a value that is no object, struct or enum, and the state
after (per-borrow tags, per-borrow-tags.md): a writing borrow a walk made (`a.via ≠ 0`) is
reborrowed, with a fresh tag, a child of its own, stamped at the log's length; any other value is
itself, the state unchanged. The general form the copy lemmas (`wp_readLoc_cells`, `wp_takeVal`,
`wp_readVar`, `wp_readField`, …) are restated over. -/
def copyRes (s : State) : Value → Value × State
  | .ref l a true =>
    if a.via == 0 then (.ref l a true, s)
    else (.ref l { a with epoch := s.writes.length, via := s.parent.length + 1 } true,
      { s with parent := s.parent ++ [a.via] })
  | v => (v, s)

/-- A value no writing borrow is copied as itself. -/
theorem copyRes_noWr {s : State} {v : Value} (h : ∀ l a, v ≠ .ref l a true) : copyRes s v = (v, s) := by
  cases v with
  | ref l a w => cases w with
    | true => exact absurd rfl (h l a)
    | false => rfl
  | _ => rfl

/-- A value of a type that is no borrow is copied as itself: `copyRes_noWr` with its hypothesis
read off the value's typing, the form a kept step theorem discharges `copyRes` by. -/
theorem copyRes_of_vty {p : Program} {σ : Store} {s : State} {v : Value} {t : Ty}
    (hv : VTy p σ v t) (h : isRefTy t = false) : copyRes s v = (v, s) :=
  copyRes_noWr fun l a he => by subst he; cases t <;> simp_all [VTy, isRefTy]

/-- A walk through a reference goes on through its tag (`Zone.through`). -/
@[simp] theorem Zone.through_via (z : Zone) (a : Access) (w : Bool) (fr : Fresh) :
    (z.through a w fr).via = a.via := by
  unfold Zone.through; split <;> (try split) <;> rfl

/-- Past a handle the walk keeps its tag (`Zone.pastHandle`). -/
@[simp] theorem Zone.pastHandle_via (z : Zone) (o : Option Nat) : (z.pastHandle o).via = z.via := by
  cases o <;> rfl

theorem Zone.pastHandle_through_via (z : Zone) (a : Access) (w : Bool) (fr : Fresh) (o : Option Nat) :
    ((z.through a w fr).pastHandle o).via = a.via := by simp

/-- Past a handle no frozen-referent hit is noted that was not noted before it: into handler state
a walk keeps a frozen zone (`Zone.pastHandle`, `Fresh.own`), else it leaves it. -/
theorem zoneCalm_pastHandle {s : State} {z : Zone} {o : Option Nat} {l : Loc} {whole : Bool}
    (hz : ZoneCalm s z l whole) : ZoneCalm s (z.pastHandle o) l whole := fun t h => by
  cases o with
  | none => simp [Zone.pastHandle] at h
  | some j =>
    cases hf : z.freeze <;> simp [Zone.pastHandle, hf] at h
    subst h; exact hz _ hf

/-- Past a writing borrow from the clear zone the walk is in no shared borrow's zone. -/
theorem zoneCalm_clear_through {s : State} {l : Loc} {ep : Access} {fr : Fresh} {whole : Bool} :
    ZoneCalm s (Zone.clear.through ep true fr) l whole := fun t ht => by
  obtain ⟨e, p, i, n⟩ := ep
  cases p with
  | state o => cases o <;> cases fr <;> simp [Zone.through, Freeze.through, Zone.clear] at ht
  | _ => simp [Zone.through, Freeze.through, Zone.clear, Freeze.carried] at ht

/-- A clear zone notes no hit. -/
theorem zoneCalm_clear {s : State} {l : Loc} {whole : Bool} : ZoneCalm s Zone.clear l whole :=
  fun _ h => by simp [Zone.clear] at h

/-- The walk of `n` hops along cells from cell `c`, in zone `z` there, notes no hit at a slot it
leaves, passes borrows that record no instance (`InstsRoot` of a cell's borrow: receiver-loan's
`checkEntries` checks none), and ends in zone `z'` (a cell is never past a handle, so only the
borrows it passes move the zone). -/
def ChainCalm (s : State) : Zone → Nat → Nat → Zone → Prop
  | z, _, 0, z' => z' = z
  | z, c, n + 1, z' => ZoneCalm s z (.cell c) false ∧ ∀ cell d ep wr, s.cells[c]? = some cell →
      cell.val = some (.ref (.cell d) ep wr) →
        ep.inst = [] ∧ ChainCalm s (z.through ep wr (ep.fresh s.insts)) d n z'

/-- `checkEntries` over no instance passes. -/
theorem wp_checkEntries_nil {s : State} {wr : Bool} {Q : Unit → State → Prop} (h : Q () s) :
    WP (checkEntries wr []) s Q := by
  simp only [checkEntries]; rw [wp_pure]; exact h

/-- `checkAccess`'s second half over a borrow that records no instance passes. -/
theorem wp_checkAccess_through_nil {s : State} {ep : Access} {wr : Bool} {Q : Unit → State → Prop}
    (he : ep.inst = []) (h : Q () s) :
    WP (match ep.past with | .state _ => checkEntries wr ep.inst | _ => pure ()) s Q := by
  split
  · rw [he]; exact wp_checkEntries_nil h
  · rw [wp_pure]; exact h

/-- `*…*x`: local `x` under `k` dereferences. -/
def Place.derefs (x : String) : Nat → Place
  | 0 => .var x
  | k + 1 => .deref (Place.derefs x k)

/-- Following `n` dereferences from cell `c` reaches cell `c'`: every cell on the way is live, each
intermediate one holding a borrow of the next cell. -/
inductive CellChain (s : State) : Nat → Nat → Nat → Prop
  | zero {c : Nat} {cell : Cell} : s.cells[c]? = some cell → cell.live = true → CellChain s c 0 c
  | step {c d n c' : Nat} {cell : Cell} {ep : Access} {wr : Bool} : s.cells[c]? = some cell →
      cell.live = true →
      cell.val = some (.ref (.cell d) ep wr) → CellChain s d n c' → CellChain s c (n + 1) c'

theorem CellChain.last {s : State} {c n c' : Nat} (h : CellChain s c n c') :
    ∃ cell, s.cells[c']? = some cell ∧ cell.live = true := by
  induction h with
  | zero hc hl => exact ⟨_, hc, hl⟩
  | step _ _ _ _ ih => exact ih

-- per-borrow tags: frame lemmas

/-- A fresh tag (`naFresh par`): `parent.length + 1`, a child of `par`; only `parent` grows. -/
theorem wp_naFresh {s : State} (par : Nat) {Q : Nat → State → Prop}
    (h : Q (s.parent.length + 1) { s with parent := s.parent ++ [par] }) : WP (naFresh par) s Q := by
  unfold naFresh; exact (wp_modifyGet _).2 h

/-- What a borrow remembers reads no `parent`. -/
@[simp] theorem zoneAccess_parent (s : State) (x : List Nat) (z : Zone) (l : Loc) :
    zoneAccess { s with parent := x } z l = zoneAccess s z l := rfl

@[simp] theorem zoneCalm_parent {s : State} {x : List Nat} {z : Zone} {l : Loc} {whole : Bool} :
    ZoneCalm { s with parent := x } z l whole ↔ ZoneCalm s z l whole := Iff.rfl

@[simp] theorem chainCalm_parent {s : State} {x : List Nat} :
    ∀ {z : Zone} {c n : Nat} {z' : Zone},
      ChainCalm { s with parent := x } z c n z' ↔ ChainCalm s z c n z'
  | _, _, 0, _ => Iff.rfl
  | z, c, n + 1, z' => by
    simp only [ChainCalm]
    exact and_congr Iff.rfl (forall_congr' fun cell => forall_congr' fun d =>
      forall_congr' fun ep => forall_congr' fun wr => imp_congr_right fun _ =>
        imp_congr_right fun _ => and_congr Iff.rfl chainCalm_parent)

@[simp] theorem cellChain_parent {s : State} {x : List Nat} {c n c' : Nat} :
    CellChain { s with parent := x } c n c' ↔ CellChain s c n c' := by
  constructor <;> intro h <;> induction h with
  | zero hc hl => exact .zero hc hl
  | step hc hl hv _ ih => exact .step hc hl hv ih

/-- A copy (`copyRes`) changes at most `parent`. -/
theorem copyRes_eq (s : State) (v : Value) :
    (copyRes s v).2 = { s with parent := (copyRes s v).2.parent } := by
  unfold copyRes; split
  · split <;> rfl
  · rfl

/-- A borrow's copy is a borrow of the same place and kind, the state changed in `parent` only:
`copyRes_eq` plus the copied value's shape, for a step that goes on with the copy. -/
theorem copyRes_ref_cases (s : State) (lc : Loc) (a : Access) (wr : Bool) :
    ∃ a' par, copyRes s (.ref lc a wr) = (.ref lc a' wr, { s with parent := par }) := by
  cases wr
  · exact ⟨a, s.parent, rfl⟩
  · simp only [copyRes]
    split
    · exact ⟨a, s.parent, rfl⟩
    · exact ⟨_, _, rfl⟩

section
variable {s : State} {v : Value}
@[simp] theorem copyRes_cells : (copyRes s v).2.cells = s.cells := by rw [copyRes_eq]
@[simp] theorem copyRes_objs : (copyRes s v).2.objs = s.objs := by rw [copyRes_eq]
@[simp] theorem copyRes_insts : (copyRes s v).2.insts = s.insts := by rw [copyRes_eq]
@[simp] theorem copyRes_writes : (copyRes s v).2.writes = s.writes := by rw [copyRes_eq]
@[simp] theorem copyRes_prog : (copyRes s v).2.prog = s.prog := by rw [copyRes_eq]
@[simp] theorem copyRes_k : (copyRes s v).2.k = s.k := by rw [copyRes_eq]
@[simp] theorem copyRes_acts : (copyRes s v).2.acts = s.acts := by rw [copyRes_eq]
@[simp] theorem copyRes_noalias : (copyRes s v).2.noalias = s.noalias := by rw [copyRes_eq]
@[simp] theorem copyRes_frozen : (copyRes s v).2.frozen = s.frozen := by rw [copyRes_eq]
end

/-- `copyV` of a value that is no object or struct and whose enum payloads copy as themselves:
`copyRes`, an `&mut` a walk made reborrowed with a fresh tag. -/
theorem wp_copyV_res {s : State} {v : Value} {Q : Value → State → Prop}
    (hobj : ∀ o, v ≠ .obj o) (hfobj : ∀ o fs, v ≠ .fobj o fs)
    (henum : ∀ t x ps, v = .enum t x ps → copyPs ps = pure ps)
    (h : Q (copyRes s v).1 (copyRes s v).2) : WP (copyV v) s Q := by
  cases v with
  | obj o => exact absurd rfl (hobj o)
  | fobj o fs => exact absurd rfl (hfobj o fs)
  | enum t x ps =>
    simp only [copyV, henum t x ps rfl, pure_bind]
    exact (wp_pure _).2 h
  | ref l a w =>
    cases w with
    | false => simp only [copyV]; exact (wp_pure _).2 h
    | true =>
      simp only [copyV]
      by_cases hv : a.via = 0
      · simp only [hv, beq_self_eq_true, ite_true]
        simp only [copyRes, hv, beq_self_eq_true, ite_true] at h
        exact (wp_pure _).2 h
      · have hb : (a.via == 0) = false := by simpa using hv
        simp only [hb, Bool.false_eq_true, ite_false]
        simp only [copyRes, hb, Bool.false_eq_true, ite_false] at h
        rw [wp_bind, wp_get, wp_bind]
        exact wp_naFresh _ ((wp_pure _).2 h)
  | _ => simp only [copyV]; exact (wp_pure _).2 h

section
variable {s : State}

theorem wp_checkRoot_cell {c : Nat} {cell : Cell} {Q : Unit → State → Prop}
    (hc : s.cells[c]? = some cell) (hl : cell.live = true) (h : Q () s) :
    WP (checkRoot (.cell c)) s Q := by
  simp only [checkRoot]
  rw [wp_bind]
  refine wp_cellAt c fun cell' hc' => ?_
  rw [hc] at hc'; cases hc'
  simp only [hl, Bool.not_true, Bool.false_eq_true, ite_false]
  exact h

/-- `frozenAt` where the walk is calm: the state is unchanged. -/
theorem wp_frozenAt {z : Zone} {l : Loc} {whole : Bool} {Q : Unit → State → Prop}
    (hz : ZoneCalm s z l whole) (h : Q () s) : WP (frozenAt z l whole) s Q := by
  simp only [frozenAt]
  split
  · rename_i t ht
    rw [wp_modify]
    simp only [hz t ht, Bool.and_false, Bool.false_eq_true, ite_false]
    exact h
  · exact h

/-- Walking a calm cell chain: the state is unchanged and the walk ends at the chain's last cell,
in the zone the chain ends in. -/
theorem wp_walk_cells {c n c' : Nat} {z z' : Zone} {Q : Loc × Zone → State → Prop}
    (hch : CellChain s c n c') (hz : ChainCalm s z c n z') (h : Q (.cell c', z') s) :
    WP (walk z (.cell c) n) s Q := by
  induction hch generalizing z with
  | zero hc hl =>
    simp only [ChainCalm] at hz; subst hz
    simp only [walk]
    rw [wp_bind]
    refine wp_checkRoot_cell hc hl ?_
    simp only [enterZone, Loc.root]
    rw [wp_bind, wp_pure, wp_pure]
    exact h
  | @step c d n c' cell ep wr hc hl hv _ ih =>
    obtain ⟨hzc, hnext⟩ := hz
    simp only [walk]
    rw [wp_bind]
    refine wp_checkRoot_cell hc hl ?_
    simp only [enterZone, Loc.root]
    rw [wp_bind, wp_pure, wp_bind]
    refine wp_frozenAt hzc ?_
    simp only [slotVal]
    rw [wp_bind, wp_bind]
    refine wp_cellAt c fun cell' hc' => ?_
    rw [hc] at hc'; cases hc'
    rw [wp_pure]
    simp only [hv, checkAccess, Loc.root]
    obtain ⟨he, hn⟩ := hnext cell d ep wr hc hv
    rw [wp_bind]
    refine wp_checkAccess_through_nil he ?_
    rw [wp_bind, wp_get]
    exact ih hn h

/-- `place` of `*…*x` for a local `x` bound to cell `c`: the cell root under `k` dereferences, in
no zone. -/
theorem wp_place_derefs {env : Env} {x : String} {c : Nat} {Q : Loc × Nat × Zone → State → Prop}
    (hx : lookup env x = some (.cell c)) :
    ∀ k, Q (.cell c, k, .clear) s → WP (place env (Place.derefs x k)) s Q
  | 0, h => by simp only [Place.derefs, place, hx]; exact h
  | k + 1, h => by
    simp only [Place.derefs, place]
    rw [wp_bind]
    exact wp_place_derefs hx k (by rw [wp_pure]; exact h)

/-- `walkTo` along a calm cell chain whose last cell is calm whole in the zone the chain ends in:
the state is unchanged. -/
theorem wp_walkTo_cells {c n c' : Nat} {z z' : Zone} {Q : Loc × Zone → State → Prop}
    (hch : CellChain s c n c') (hz : ChainCalm s z c n z') (hend : ZoneCalm s z' (.cell c') true)
    (h : Q (.cell c', z') s) : WP (walkTo z (.cell c) n) s Q := by
  unfold walkTo
  rw [wp_bind]
  refine wp_walk_cells hch hz ?_
  rw [wp_bind]
  refine wp_frozenAt hend ?_
  rw [wp_pure]
  exact h

/-- `&*…*x` with `x` bound to cell `c`, whose `k`-dereference chain reaches cell `c'` calm: a borrow
of `c'` with what a borrow made in the zone the chain ends in remembers (`zoneAccess`) and a fresh
tag, a child of the zone's (`epochOf`'s `naFresh`), the tag tree grown by it. Restated for
per-borrow tags (per-borrow-tags.md). -/
theorem wp_borrow_cells {env : Env} {ln : Nat} {x : String} {c k c' : Nat} {z' : Zone}
    {Q : Mode → State → Prop}
    (hx : lookup env x = some (.cell c)) (hch : CellChain s c k c') (hz : ChainCalm s .clear c k z')
    (hend : ZoneCalm s z' (.cell c') true)
    (h : Q (.ret (.ref (.cell c') { zoneAccess s z' (.cell c') with via := s.parent.length + 1 }
      false)) { s with parent := s.parent ++ [z'.via] }) :
    WP (eval (.borrow ln (Place.derefs x k)) env) s Q := by
  -- No `&*(…).f`, whose handles are checked first (`borrowGuarded`).
  have he : eval (.borrow ln (Place.derefs x k)) env = (do
      let (l, n, z) ← place env (Place.derefs x k)
      let (l, z) ← walkTo z l n
      let epoch ← epochOf z l
      pure (.ret (.ref l epoch false))) := by
    match k with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  rw [he]
  rw [wp_bind]
  refine wp_place_derefs hx k ?_
  rw [wp_bind]
  refine wp_walkTo_cells hch hz hend ?_
  simp only [epochOf, Loc.root]
  rw [wp_bind, wp_bind, wp_get, wp_bind, wp_pure, wp_bind]
  exact wp_naFresh _ ((wp_pure _).2 h)

/-- Reading through a calm cell chain from cell `c` (zone `z`) to cell `c'` (zone `z'`, calm
there), which holds `v`, a copyable value: its copy (a fresh object for a bitcopy struct; an `&mut`
reborrowed with a fresh tag, `copyRes`), state otherwise unchanged. Non-copy values (`cont`,
`queue`, a non-copy enum, a non-bitcopy struct) are excluded by hypothesis: the checker reads only
copies through borrows. Restated for per-borrow tags over `copyRes` (per-borrow-tags.md). -/
theorem wp_readLoc_cells {c n c' : Nat} {z z' : Zone} {cell : Cell} {v : Value}
    {Q : Value → State → Prop}
    (hch : CellChain s c n c') (hz : ChainCalm s z c n z') (hend : ZoneCalm s z' (.cell c') true)
    (hc : s.cells[c']? = some cell) (hv : cell.val = some v)
    (hcont : ∀ q, v ≠ .cont q) (hqueue : ∀ q, v ≠ .queue q) (hfobj : ∀ o fs, v ≠ .fobj o fs)
    (hbox : ∀ o, v ≠ .box o)
    (henum : ∀ t x ps, v = .enum t x ps → (findEnum s.prog t).any (·.copy) = true ∧
      copyablePs ps = pure true ∧ copyPs ps = pure ps)
    (hbit : ∀ o ob, v = .obj o → s.objs[o]? = some ob → bitcopy s.prog ob.ty = true)
    (hplain : (∀ o, v ≠ .obj o) → Q (copyRes (naNote s (.cell c') z'.via false) v).1
      (copyRes (naNote s (.cell c') z'.via false) v).2)
    (hobj : ∀ o ob, v = .obj o → s.objs[o]? = some ob →
      Q (.obj s.objs.length)
        { naNote s (.cell c') z'.via false with objs := s.objs ++ [⟨ob.ty, false, false, none⟩] }) :
    WP (readLoc z (.cell c) n) s Q := by
  unfold readLoc
  rw [wp_bind]
  refine wp_walkTo_cells hch hz hend ?_
  simp only [slotVal]
  rw [wp_bind, wp_bind]
  refine wp_cellAt c' fun cell' hc' => ?_
  rw [hc] at hc'; cases hc'
  rw [wp_pure]
  simp only [hv]
  cases v with
  | enum t x ps =>
    obtain ⟨hb, hcp, hps⟩ := henum t x ps rfl
    simp only [copyable, hcp, pure_bind, Bool.and_true]
    rw [wp_bind, wp_bind, wp_get, wp_pure]
    simp only [hb, ite_true, naAccess]
    rw [wp_bind, wp_modify]
    exact wp_copyV_res (by simp) (by simp) (by rintro _ _ _ ⟨⟩; exact hps) (hplain (by simp))
  | obj o =>
    simp only [copyable]
    rw [wp_bind, wp_bind, wp_get, wp_bind]
    refine wp_objAt o fun ob hob => ?_
    rw [wp_pure]
    simp only [hbit o ob rfl hob, ite_true, copyV, naAccess]
    rw [wp_bind, wp_modify, wp_bind]
    refine wp_objAt o fun ob' hob' => ?_
    rw [naNote_objs, hob] at hob'; cases hob'
    rw [wp_bind]
    refine wp_newObj _ ?_
    rw [naNote_objs]; exact hobj o ob rfl hob
  | cont q => exact absurd rfl (hcont q)
  | queue q => exact absurd rfl (hqueue q)
  | fobj o fs => exact absurd rfl (hfobj o fs)
  | box o => exact absurd rfl (hbox o)
  | unit | int _ | bool _ | str _ | ref _ _ _ | gen _ _ _ =>
    simp only [copyable]; rw [wp_bind, wp_pure]; simp only [ite_true, naAccess]
    rw [wp_bind, wp_modify]
    exact wp_copyV_res (by simp) (by simp) (by simp) (hplain (by simp))

/-- `*…*x` (`k + 1` dereferences) with `x` bound to cell `c`, whose chain reaches cell `c'` holding a
copyable `v`: `wp_readLoc_cells` as the expression's result. Restated over `copyRes`
(per-borrow-tags.md). -/
theorem wp_readDeref_copy {env : Env} {ln : Nat} {x : String} {c k c' : Nat} {z' : Zone}
    {cell : Cell} {v : Value} {Q : Mode → State → Prop}
    (hx : lookup env x = some (.cell c)) (hch : CellChain s c (k + 1) c')
    (hz : ChainCalm s .clear c (k + 1) z') (hend : ZoneCalm s z' (.cell c') true)
    (hc : s.cells[c']? = some cell) (hv : cell.val = some v)
    (hcont : ∀ q, v ≠ .cont q) (hqueue : ∀ q, v ≠ .queue q) (hfobj : ∀ o fs, v ≠ .fobj o fs)
    (hbox : ∀ o, v ≠ .box o)
    (henum : ∀ t x ps, v = .enum t x ps → (findEnum s.prog t).any (·.copy) = true ∧
      copyablePs ps = pure true ∧ copyPs ps = pure ps)
    (hbit : ∀ o ob, v = .obj o → s.objs[o]? = some ob → bitcopy s.prog ob.ty = true)
    (hplain : (∀ o, v ≠ .obj o) → Q (.ret (copyRes (naNote s (.cell c') z'.via false) v).1)
      (copyRes (naNote s (.cell c') z'.via false) v).2)
    (hobj : ∀ o ob, v = .obj o → s.objs[o]? = some ob →
      Q (.ret (.obj s.objs.length))
        { naNote s (.cell c') z'.via false with objs := s.objs ++ [⟨ob.ty, false, false, none⟩] }) :
    WP (eval (.read ln (Place.derefs x (k + 1))) env) s Q := by
  simp only [Place.derefs, eval]
  rw [wp_bind]
  refine wp_place_derefs (k := k + 1) hx ?_
  rw [wp_bind]
  exact wp_readLoc_cells hch hz hend hc hv hcont hqueue hfobj hbox henum hbit
    (fun h => by rw [wp_pure]; exact hplain h)
    (fun o ob h1 h2 => by rw [wp_pure]; exact hobj o ob h1 h2)

/-- Walking a calm cell chain, then `m` more hops from its last cell in the zone it ends in. -/
theorem wp_walk_cells_then {c n c' m : Nat} {z z' : Zone} {Q : Loc × Zone → State → Prop}
    (hch : CellChain s c n c') (hz : ChainCalm s z c n z')
    (h : WP (walk z' (.cell c') m) s Q) : WP (walk z (.cell c) (n + m)) s Q := by
  induction hch generalizing z with
  | zero =>
    simp only [ChainCalm] at hz; subst hz
    simpa using h
  | @step c d n c' cell ep wr hc hl hv _ ih =>
    obtain ⟨hzc, hnext⟩ := hz
    rw [Nat.add_right_comm]
    simp only [walk]
    rw [wp_bind]
    refine wp_checkRoot_cell hc hl ?_
    simp only [enterZone, Loc.root]
    rw [wp_bind, wp_pure, wp_bind]
    refine wp_frozenAt hzc ?_
    simp only [slotVal]
    rw [wp_bind, wp_bind]
    refine wp_cellAt c fun cell' hc' => ?_
    rw [hc] at hc'; cases hc'
    rw [wp_pure]
    simp only [hv, checkAccess, Loc.root]
    obtain ⟨he, hn⟩ := hnext cell d ep wr hc hv
    rw [wp_bind]
    refine wp_checkAccess_through_nil he ?_
    rw [wp_bind, wp_get]
    exact ih hn h

theorem wp_checkRoot_field {i : Nat} {f : String} {inst : Inst} {Q : Unit → State → Prop}
    (hi : s.insts[i]? = some inst) (ha : inst.active = true)
    (hany : inst.fields.any (·.1 == f) = true) (h : Q () s) :
    WP (checkRoot (.field i f)) s Q := by
  simp only [checkRoot]
  rw [wp_bind]
  refine wp_instAt i fun inst' hi' => ?_
  rw [hi] at hi'; cases hi'
  simp only [ha, hany, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [wp_pure]
  exact h

/-- `checkEntry` of an instance whose handler is `shared` under a reading borrow, or whose
clause-entry count is still the borrow's, passes. -/
theorem wp_checkEntry_ok {i seen : Nat} {wr : Bool} {inst : Inst} {hd : HandlerDecl}
    {caps : List Nat} {Q : Unit → State → Prop}
    (hi : s.insts[i]? = some inst) (hk : inst.kind = .user hd caps)
    (hs : hd.shared = true ∧ wr = false ∨ inst.entries = seen) (h : Q () s) :
    WP (checkEntry i seen wr) s Q := by
  simp only [checkEntry]
  rw [wp_bind]
  refine wp_instAt i fun inst' hi' => ?_
  rw [hi] at hi'; cases hi'
  have hno : (decide (inst.entries > seen) && (wr || !hd.shared)) = false := by
    rcases hs with ⟨hs, hw⟩ | hs
    · simp [hs, hw]
    · simp [hs]
  simp only [hk, hno, Bool.false_eq_true, ite_false]
  rw [wp_pure]; exact h

/-- `checkEntries` over entries all of instance `i` at count `seen`, which `checkEntry` passes. -/
theorem wp_checkEntries_root {i seen : Nat} {wr : Bool} {inst : Inst} {hd : HandlerDecl}
    {caps : List Nat} {Q : Unit → State → Prop}
    (hi : s.insts[i]? = some inst) (hk : inst.kind = .user hd caps)
    (hs : hd.shared = true ∧ wr = false ∨ inst.entries = seen) (h : Q () s) :
    ∀ {es : List (Nat × Nat)}, (∀ j c, (j, c) ∈ es → c = seen ∧ j = i) →
      WP (checkEntries wr es) s Q
  | [], _ => wp_checkEntries_nil h
  | (j, c) :: es, hes => by
    obtain ⟨hc, hj⟩ := hes j c List.mem_cons_self
    subst hc hj
    simp only [checkEntries]
    rw [wp_bind]
    exact wp_checkEntry_ok hi hk hs
      (wp_checkEntries_root hi hk hs h fun j c hm => hes j c (List.mem_cons_of_mem _ hm))

/-- `checkAccess` of a borrow rooted at field `f` of instance `i`, recording no instance but `i` at
its count (`InstsRoot`), whose handler is `shared` under a reading borrow or not entered since,
passes. -/
theorem wp_checkAccess_field {l : Loc} {i : Nat} {f : String} {ep : Access} {wr : Bool}
    {inst : Inst} {hd : HandlerDecl} {caps : List Nat} {Q : Unit → State → Prop}
    (hl : l.root = .field i f) (hi : s.insts[i]? = some inst) (hk : inst.kind = .user hd caps)
    (hs : hd.shared = true ∧ wr = false ∨ inst.entries = ep.seen)
    (hins : ∀ j c, (j, c) ∈ ep.inst → c = ep.seen ∧ j = i) (h : Q () s) :
    WP (checkAccess l ep wr) s Q := by
  simp only [checkAccess, hl]
  rw [wp_bind]
  refine wp_checkEntry_ok hi hk hs ?_
  split
  · exact wp_checkEntries_root hi hk hs h hins
  · rw [wp_pure]; exact h

/-- One hop from a live cell, calm in zone `z`, holding a borrow of field `f` of an active instance
that has the field, whose handler is `shared` and the borrow not writing, or whose clause-entry
count is still the borrow's: `checkAccess` passes, and the walk ends at the field, past a
handle. -/
theorem wp_walk_field1 {c i : Nat} {f : String} {ep : Access} {wr : Bool} {z : Zone} {cell : Cell}
    {inst : Inst} {hd : HandlerDecl} {caps : List Nat} {Q : Loc × Zone → State → Prop}
    (hc : s.cells[c]? = some cell) (hl : cell.live = true) (hzc : ZoneCalm s z (.cell c) false)
    (hv : cell.val = some (.ref (.field i f) ep wr)) (hi : s.insts[i]? = some inst)
    (hk : inst.kind = .user hd caps) (hs : hd.shared = true ∧ wr = false ∨ inst.entries = ep.seen)
    (hins : ∀ j c, (j, c) ∈ ep.inst → c = ep.seen ∧ j = i)
    (ha : inst.active = true) (hany : inst.fields.any (·.1 == f) = true)
    (h : Q (.field i f, (z.through ep wr (ep.fresh s.insts)).pastHandle (some (instId i))) s) :
    WP (walk z (.cell c) 1) s Q := by
  simp only [walk]
  rw [wp_bind]
  refine wp_checkRoot_cell hc hl ?_
  simp only [enterZone, Loc.root]
  rw [wp_bind, wp_pure, wp_bind]
  refine wp_frozenAt hzc ?_
  simp only [slotVal]
  rw [wp_bind, wp_bind]
  refine wp_cellAt c fun cell' hc' => ?_
  rw [hc] at hc'; cases hc'
  rw [wp_pure]
  simp only [hv]
  rw [wp_bind]
  refine wp_checkAccess_field rfl hi hk hs hins ?_
  rw [wp_bind, wp_get, wp_bind]
  refine wp_checkRoot_field hi ha hany ?_
  simp only [Loc.root]
  rw [wp_bind, wp_pure, wp_pure]
  exact h

/-- `&self.f` with `self` bound to an active instance that has field `f`: a borrow of the field at
the run's write stamp, of the instance's state, at its clause-entry count, with a fresh tag, a
child of tag `0`, the tag tree grown by it. Restated for per-borrow tags (per-borrow-tags.md). -/
theorem wp_borrow_self {env : Env} {ln i : Nat} {f : String} {inst : Inst}
    {Q : Mode → State → Prop} (hx : lookup env "self" = some (.selfInst i))
    (hi : s.insts[i]? = some inst) (ha : inst.active = true)
    (hany : inst.fields.any (·.1 == f) = true)
    (h : Q (.ret (.ref (.field i f) ⟨s.writes.length, .state .own,
        (Insts.one (instId i)).map fun j => (j, entriesAt s j), inst.entries,
        finAt s (Insts.one (instId i)), s.parent.length + 1⟩ false))
      { s with parent := s.parent ++ [0] }) :
    WP (eval (.borrow ln (.selfField f)) env) s Q := by
  simp only [eval, place, hx]
  rw [wp_bind, wp_pure]
  dsimp only
  unfold walkTo
  rw [wp_bind, wp_bind]
  simp only [walk]
  rw [wp_bind]
  refine wp_checkRoot_field hi ha hany ?_
  simp only [enterZone, Loc.root]
  rw [wp_bind, wp_pure, wp_pure, wp_bind]
  refine wp_frozenAt (zoneCalm_pastHandle zoneCalm_clear) ?_
  rw [wp_pure]
  simp only [epochOf, Loc.root]
  rw [wp_bind, wp_bind]
  refine wp_instAt i fun inst' hi' => ?_
  rw [hi] at hi'; cases hi'
  rw [wp_bind, wp_get, wp_bind, wp_pure, wp_bind]
  refine wp_naFresh _ ((wp_pure _).2 ((wp_pure _).2 ?_))
  simpa [zoneAccess, zonePast, Zone.pastHandle, Zone.clear, mergeInst, Freeze.carried] using h

/-- Reading `*…*x` (`k + 1` dereferences, `x` bound to cell `c`) whose chain reaches cell `c'`, which
holds a borrow of field `f` of an active instance, `shared` or entered no more since the borrow,
present with a copyable value `v`: its copy (`copyRes`: an `&mut` reborrowed with a fresh tag),
state otherwise unchanged. Restated over `copyRes` (per-borrow-tags.md). -/
theorem wp_readDeref_field {env : Env} {ln : Nat} {x : String} {c k c' i : Nat} {f : String}
    {ep : Access} {wr : Bool} {z' : Zone} {cell : Cell} {inst : Inst} {hd : HandlerDecl}
    {caps : List Nat} {v : Value}
    {Q : Mode → State → Prop}
    (hx : lookup env x = some (.cell c)) (hch : CellChain s c k c')
    (hz : ChainCalm s .clear c k z') (hzc : ZoneCalm s z' (.cell c') false)
    (hc : s.cells[c']? = some cell) (hl : cell.live = true)
    (hrv : cell.val = some (.ref (.field i f) ep wr)) (hi : s.insts[i]? = some inst)
    (hk : inst.kind = .user hd caps) (hs : hd.shared = true ∧ wr = false ∨ inst.entries = ep.seen)
    (hins : ∀ j c, (j, c) ∈ ep.inst → c = ep.seen ∧ j = i)
    (hend : ZoneCalm s (z'.through ep wr (ep.fresh s.insts)) (.field i f) true)
    (ha : inst.active = true)
    (hany : inst.fields.any (·.1 == f) = true) (hv : FieldAt inst f = some v)
    (hcont : ∀ q, v ≠ .cont q) (hqueue : ∀ q, v ≠ .queue q) (hfobj : ∀ o fs, v ≠ .fobj o fs)
    (hbox : ∀ o, v ≠ .box o)
    (henum : ∀ t x ps, v = .enum t x ps → (findEnum s.prog t).any (·.copy) = true ∧
      copyablePs ps = pure true ∧ copyPs ps = pure ps)
    (hbit : ∀ o ob, v = .obj o → s.objs[o]? = some ob → bitcopy s.prog ob.ty = true)
    (hplain : (∀ o, v ≠ .obj o) → Q (.ret (copyRes (naNote s (.field i f) ep.via false) v).1)
      (copyRes (naNote s (.field i f) ep.via false) v).2)
    (hobj : ∀ o ob, v = .obj o → s.objs[o]? = some ob →
      Q (.ret (.obj s.objs.length))
        { naNote s (.field i f) ep.via false with objs := s.objs ++ [⟨ob.ty, false, false, none⟩] }) :
    WP (eval (.read ln (Place.derefs x (k + 1))) env) s Q := by
  simp only [Place.derefs, eval]
  rw [wp_bind]
  refine wp_place_derefs (k := k + 1) hx ?_
  rw [wp_bind]
  unfold readLoc walkTo
  rw [wp_bind, wp_bind]
  refine wp_walk_cells_then hch hz (wp_walk_field1 hc hl hzc hrv hi hk hs hins ha hany ?_)
  rw [wp_bind]
  refine wp_frozenAt (zoneCalm_pastHandle hend) ?_
  rw [wp_pure]
  simp only [slotVal]
  rw [wp_bind, wp_bind]
  refine wp_instAt i fun inst' hi' => ?_
  rw [hi] at hi'; cases hi'
  rw [wp_pure]
  have hv' : ((inst.fields.find? (·.1 == f)).bind (·.2)) = some v := hv
  simp only [hv']
  cases v with
  | enum t x ps =>
    obtain ⟨hb, hcp, hps⟩ := henum t x ps rfl
    simp only [copyable, hcp, pure_bind, Bool.and_true]
    rw [wp_bind, wp_bind, wp_get, wp_pure]
    simp only [hb, ite_true, naAccess, Zone.pastHandle_through_via]
    rw [wp_bind, wp_modify]
    exact wp_copyV_res (by simp) (by simp) (by rintro _ _ _ ⟨⟩; exact hps)
      ((wp_pure _).2 (hplain (by simp)))
  | obj o =>
    simp only [copyable]
    rw [wp_bind, wp_bind, wp_get, wp_bind]
    refine wp_objAt o fun ob hob => ?_
    rw [wp_pure]
    simp only [hbit o ob rfl hob, ite_true, copyV, naAccess, Zone.pastHandle_through_via]
    rw [wp_bind, wp_modify, wp_bind]
    refine wp_objAt o fun ob' hob' => ?_
    rw [naNote_objs, hob] at hob'; cases hob'
    rw [wp_bind]
    exact wp_newObj _ (by rw [wp_pure, naNote_objs]; exact hobj o ob rfl hob)
  | cont q => exact absurd rfl (hcont q)
  | queue q => exact absurd rfl (hqueue q)
  | fobj o fs => exact absurd rfl (hfobj o fs)
  | box o => exact absurd rfl (hbox o)
  | unit | int _ | bool _ | str _ | ref _ _ _ | gen _ _ _ =>
    simp only [copyable]; rw [wp_bind, wp_pure]
    simp only [ite_true, naAccess, Zone.pastHandle_through_via]
    rw [wp_bind, wp_modify]
    exact wp_copyV_res (by simp) (by simp) (by simp) ((wp_pure _).2 (hplain (by simp)))

end


/-! ### Payload borrows (step 6a) -/

/-- `locVal` of payload `j` of variant `x` of a live cell that holds that variant, its payload
present: the payload, state unchanged. -/
theorem wp_locVal_payload {d j : Nat} {x : String} {cell : Cell} {ty : String}
    {ps : List (Option Value)} {v : Value} {Q : Option Value → State → Prop}
    (hd : s.cells[d]? = some cell) (hl : cell.live = true)
    (hv : cell.val = some (.enum ty x ps)) (hj : ps[j]? = some (some v)) (h : Q (some v) s) :
    WP (locVal (.payload (.cell d) x j)) s Q := by
  simp only [locVal]
  rw [wp_bind, wp_bind]
  refine wp_cellAt d fun cell' hc' => ?_
  rw [hd] at hc'; cases hc'
  simp only [hl, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [wp_pure]
  simp only [hv, bne_self_eq_false, Bool.false_eq_true, ite_false, hj]
  exact h

/-- One hop from a live cell holding a borrow of payload `j` of variant `x` of a live cell that
holds that variant with the payload present: `checkAccess` is a no-op on a cell root, and the walk
ends at the payload. -/
theorem wp_walk_payload1 {c d j : Nat} {ep : Access} {wr : Bool} {x : String} {z : Zone}
    {cell cell' : Cell}
    {ty : String} {ps : List (Option Value)} {v : Value} {Q : Loc × Zone → State → Prop}
    (hc : s.cells[c]? = some cell) (hl : cell.live = true) (hzc : ZoneCalm s z (.cell c) false)
    (hrv : cell.val = some (.ref (.payload (.cell d) x j) ep wr)) (he : ep.inst = [])
    (hd : s.cells[d]? = some cell') (hld : cell'.live = true)
    (hdv : cell'.val = some (.enum ty x ps)) (hj : ps[j]? = some (some v))
    (h : Q (.payload (.cell d) x j, z.through ep wr (ep.fresh s.insts)) s) :
    WP (walk z (.cell c) 1) s Q := by
  simp only [walk]
  rw [wp_bind]
  refine wp_checkRoot_cell hc hl ?_
  simp only [enterZone, Loc.root]
  rw [wp_bind, wp_pure, wp_bind]
  refine wp_frozenAt hzc ?_
  simp only [slotVal]
  rw [wp_bind, wp_bind]
  refine wp_cellAt c fun cell2 hc2 => ?_
  rw [hc] at hc2; cases hc2
  rw [wp_pure]
  simp only [hrv, checkAccess, Loc.root]
  rw [wp_bind]
  refine wp_checkAccess_through_nil he ?_
  rw [wp_bind, wp_get, wp_bind]
  simp only [checkRoot]
  rw [show discard (locVal (.payload (.cell d) x j)) =
    (locVal (.payload (.cell d) x j) >>= fun _ => pure PUnit.unit) from rfl, wp_bind]
  refine wp_locVal_payload hd hld hdv hj ?_
  rw [wp_pure, wp_bind, wp_pure, wp_pure]
  exact h

/-- Reading `*…*x` (`k + 1` dereferences, `x` bound to cell `c`) whose calm chain reaches cell `c'`,
which holds a borrow of payload `j` of variant `x'` of a live cell `d` still holding that variant,
calm in the zone past that borrow: the payload, a scalar, state unchanged (step 6a). -/
theorem wp_readDeref_payload {env : Env} {ln : Nat} {y : String} {c k c' d j : Nat} {ep : Access}
    {wr : Bool}
    {x : String} {z' : Zone}
    {cell cell' : Cell} {ty : String} {ps : List (Option Value)} {v : Value} {t : Ty}
    {Q : Mode → State → Prop}
    (hy : lookup env y = some (.cell c)) (hch : CellChain s c k c')
    (hz : ChainCalm s .clear c k z') (hzc : ZoneCalm s z' (.cell c') false)
    (hend : ZoneCalm s (z'.through ep wr (ep.fresh s.insts)) (.payload (.cell d) x j) true)
    (hc : s.cells[c']? = some cell) (hl : cell.live = true)
    (hrv : cell.val = some (.ref (.payload (.cell d) x j) ep wr)) (he : ep.inst = [])
    (hd : s.cells[d]? = some cell') (hld : cell'.live = true)
    (hdv : cell'.val = some (.enum ty x ps)) (hj : ps[j]? = some (some v))
    (hsc : ScalarVTy v t) (h : Q (.ret v) (naNote s (.payload (.cell d) x j) ep.via false)) :
    WP (eval (.read ln (Place.derefs y (k + 1))) env) s Q := by
  simp only [Place.derefs, eval]
  rw [wp_bind]
  refine wp_place_derefs (k := k + 1) hy ?_
  rw [wp_bind]
  unfold readLoc walkTo
  rw [wp_bind, wp_bind]
  refine wp_walk_cells_then hch hz (wp_walk_payload1 hc hl hzc hrv he hd hld hdv hj ?_)
  rw [wp_bind]
  refine wp_frozenAt hend ?_
  rw [wp_pure]
  simp only [slotVal]
  rw [wp_bind]
  refine wp_locVal_payload hd hld hdv hj ?_
  cases v <;> cases t <;> simp only [ScalarVTy] at hsc
  all_goals
    simp only [copyable]; rw [wp_bind, wp_pure]
    simp only [ite_true, copyV, naAccess, Zone.through_via]
    rw [wp_bind, wp_modify, wp_pure, wp_pure]; exact h

/-! ### Field payload borrows (step 6d) -/

/-- `locVal` of payload `j` of variant `x` of field `f` of an active instance holding that variant
with the payload present: the payload, state unchanged. -/
theorem wp_locVal_fpayload {i j : Nat} {f x : String} {inst : Inst} {ty : String}
    {ps : List (Option Value)} {v : Value} {Q : Option Value → State → Prop}
    (hi : s.insts[i]? = some inst) (ha : inst.active = true)
    (hv : FieldAt inst f = some (.enum ty x ps)) (hj : ps[j]? = some (some v)) (h : Q (some v) s) :
    WP (locVal (.payload (.field i f) x j)) s Q := by
  obtain ⟨⟨n, o⟩, hfe, he⟩ := Option.bind_eq_some_iff.mp hv
  simp only at he; subst he
  simp only [locVal]
  rw [wp_bind, wp_bind]
  refine wp_instAt i fun inst' hi' => ?_
  rw [hi] at hi'; cases hi'
  simp only [ha, Bool.not_true, Bool.false_eq_true, ite_false]
  simp only [hfe]
  rw [wp_pure]
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, hj]
  exact h

/-- One hop from a live cell, calm in zone `z`, holding a borrow of payload `j` of variant `x` of
field `f` of an active instance, `shared` with the borrow not writing or entered no more since the
borrow, that holds that variant with the payload present: `checkAccess` passes, and the walk ends
at the payload, past a handle. -/
theorem wp_walk_fpayload1 {c i j : Nat} {ep : Access} {wr : Bool} {f x : String} {z : Zone}
    {cell : Cell}
    {inst : Inst} {hd : HandlerDecl} {caps : List Nat} {ty : String} {ps : List (Option Value)}
    {v : Value} {Q : Loc × Zone → State → Prop}
    (hc : s.cells[c]? = some cell) (hl : cell.live = true) (hzc : ZoneCalm s z (.cell c) false)
    (hrv : cell.val = some (.ref (.payload (.field i f) x j) ep wr)) (hi : s.insts[i]? = some inst)
    (hk : inst.kind = .user hd caps) (hs : hd.shared = true ∧ wr = false ∨ inst.entries = ep.seen)
    (hins : ∀ j' c, (j', c) ∈ ep.inst → c = ep.seen ∧ j' = i)
    (ha : inst.active = true)
    (hv : FieldAt inst f = some (.enum ty x ps)) (hj : ps[j]? = some (some v))
    (h : Q (.payload (.field i f) x j,
      (z.through ep wr (ep.fresh s.insts)).pastHandle (some (instId i))) s) :
    WP (walk z (.cell c) 1) s Q := by
  simp only [walk]
  rw [wp_bind]
  refine wp_checkRoot_cell hc hl ?_
  simp only [enterZone, Loc.root]
  rw [wp_bind, wp_pure, wp_bind]
  refine wp_frozenAt hzc ?_
  simp only [slotVal]
  rw [wp_bind, wp_bind]
  refine wp_cellAt c fun cell2 hc2 => ?_
  rw [hc] at hc2; cases hc2
  rw [wp_pure]
  simp only [hrv]
  rw [wp_bind]
  refine wp_checkAccess_field rfl hi hk hs hins ?_
  rw [wp_bind, wp_get, wp_bind]
  simp only [checkRoot]
  rw [show discard (locVal (.payload (.field i f) x j)) =
    (locVal (.payload (.field i f) x j) >>= fun _ => pure PUnit.unit) from rfl, wp_bind]
  refine wp_locVal_fpayload hi ha hv hj ?_
  simp only [Loc.root]
  rw [wp_pure, wp_bind, wp_pure, wp_pure]
  exact h

/-- Reading `*…*y` (`k + 1` dereferences, `y` bound to cell `c`) whose chain reaches cell `c'`,
which holds a borrow of payload `j` of variant `x` of field `f` of an active instance entered no
more since the borrow, still holding that variant: the payload, a scalar, state unchanged
(step 6d). -/
theorem wp_readDeref_fpayload {env : Env} {ln : Nat} {y : String} {c k c' i j : Nat} {ep : Access}
    {wr : Bool}
    {f x : String} {z' : Zone} {cell : Cell} {inst : Inst} {hd : HandlerDecl} {caps : List Nat}
    {ty : String} {ps : List (Option Value)} {v : Value} {t : Ty} {Q : Mode → State → Prop}
    (hy : lookup env y = some (.cell c)) (hch : CellChain s c k c')
    (hz : ChainCalm s .clear c k z') (hzc : ZoneCalm s z' (.cell c') false)
    (hc : s.cells[c']? = some cell) (hl : cell.live = true)
    (hrv : cell.val = some (.ref (.payload (.field i f) x j) ep wr)) (hi : s.insts[i]? = some inst)
    (hk : inst.kind = .user hd caps) (hs : hd.shared = true ∧ wr = false ∨ inst.entries = ep.seen)
    (hins : ∀ j' c, (j', c) ∈ ep.inst → c = ep.seen ∧ j' = i)
    (hend : ZoneCalm s (z'.through ep wr (ep.fresh s.insts)) (.payload (.field i f) x j) true)
    (ha : inst.active = true)
    (hv : FieldAt inst f = some (.enum ty x ps)) (hj : ps[j]? = some (some v))
    (hsc : ScalarVTy v t) (h : Q (.ret v) (naNote s (.payload (.field i f) x j) ep.via false)) :
    WP (eval (.read ln (Place.derefs y (k + 1))) env) s Q := by
  simp only [Place.derefs, eval]
  rw [wp_bind]
  refine wp_place_derefs (k := k + 1) hy ?_
  rw [wp_bind]
  unfold readLoc walkTo
  rw [wp_bind, wp_bind]
  refine wp_walk_cells_then hch hz (wp_walk_fpayload1 hc hl hzc hrv hi hk hs hins ha hv hj ?_)
  rw [wp_bind]
  refine wp_frozenAt (zoneCalm_pastHandle hend) ?_
  rw [wp_pure]
  simp only [slotVal]
  rw [wp_bind]
  refine wp_locVal_fpayload hi ha hv hj ?_
  cases v <;> cases t <;> simp only [ScalarVTy] at hsc
  all_goals
    simp only [copyable]; rw [wp_bind, wp_pure]
    simp only [ite_true, copyV, naAccess, Zone.pastHandle_through_via]
    rw [wp_bind, wp_modify, wp_pure, wp_pure]; exact h

end KW.Soundness
