/-
Facts the transition proofs share: store changes as `StoreAgree`, value shapes, environments,
`chkArgs` inversion, and the environment a call builds.
-/
module

public import KW.Soundness.Objs

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert} {g : Ghost}

/-! ## Store changes -/

theorem storeAgree_append {S : Nat → Prop} {cells : List Cell} (new : List Cell) (objs : List Obj)
    (insts : List Inst) (pairs : Ghost) (conts : List Cont) {writes : List Loc}
    {acts acts' : List Act} {par par' wv wv' : List Nat}
    (h : ∀ c, S c → c < cells.length) (hn : ∀ cell ∈ new, ∀ k, cell.val ≠ some (.cont k)) :
    StoreAgree S ⟨cells, objs, insts, pairs, conts, writes, acts, par, wv⟩
      ⟨cells ++ new, objs, insts, pairs, conts, writes, acts', par', wv'⟩ := by
  refine ⟨fun c hc => List.getElem?_append_left (h c hc), ObjsLe.of_objs rfl (by simp)
    (Nat.le_refl _), InstsLe.refl _,
    fun c cell hc => ⟨cell, ?_, .inl rfl⟩, fun _ ob h => ⟨ob, h, id, id⟩, rfl,
    fun c cell _ hc _ _ => ?_, fun c cell' k hc hv => ?_, fun _ _ => ⟨fun _ _ h => h, fun _ _ _ h => h⟩,
    WritesOff.refl _ _⟩
  · simp only at hc ⊢; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]; exact hc
  · simp only at hc ⊢; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]; exact hc
  · simp only at hc ⊢
    by_cases hlt : c < cells.length
    · rw [List.getElem?_append_left hlt] at hc; exact ⟨cell', hc, rfl⟩
    · rw [List.getElem?_append_right (by omega)] at hc
      exact absurd hv (hn cell' (List.mem_of_getElem? hc) k)

/-- Killing cells keeps them, removing their values; one holding no continuation stays one. -/
theorem killCells_spec : ∀ (l : List Nat) (cells : List Cell) (c : Nat) (cell : Cell),
    cells[c]? = some cell → ∃ cell', (killCells cells l)[c]? = some cell' ∧
      (cell'.val = cell.val ∨ cell'.val = none) ∧ (c ∉ l → cell' = cell)
  | [], _, _, cell, h => ⟨cell, h, .inl rfl, fun _ => rfl⟩
  | x :: l, cells, c, cell, h => by
    have h1 : (killCell cells x)[c]? = some (if c = x then { cell with live := false, val := none }
        else cell) := by
      simp only [killCell, getElem?_upd]; split <;> simp_all
    obtain ⟨cell', h2, h3, h4⟩ := killCells_spec l _ c _ h1
    refine ⟨cell', h2, ?_, fun hc => ?_⟩
    · by_cases hcx : c = x
      · simp only [hcx, ite_true] at h3; rcases h3 with h3 | h3 <;> exact .inr h3
      · simp only [hcx, ite_false] at h3; exact h3
    · have hcx : c ≠ x := fun e => hc (e ▸ List.mem_cons_self ..)
      rw [h4 (fun h => hc (List.mem_cons_of_mem _ h))]; simp [hcx]

theorem storeAgree_kill {S : Nat → Prop} (cells : List Cell) (l : List Nat) (objs : List Obj)
    (insts : List Inst) (pairs : Ghost) (conts : List Cont) {writes : List Loc}
    {acts acts' : List Act} {par par' wv wv' : List Nat} (h : ∀ c, S c → c ∉ l)
    (hk : ∀ c ∈ l, ∀ cell k, cells[c]? = some cell → cell.val ≠ some (.cont k)) :
    StoreAgree S ⟨cells, objs, insts, pairs, conts, writes, acts, par, wv⟩
      ⟨killCells cells l, objs, insts, pairs, conts, writes, acts', par', wv'⟩ := by
  refine ⟨fun c hc => killCells_other cells l c (h c hc),
    ObjsLe.of_objs rfl (by simp [length_killCells]) (Nat.le_refl _), InstsLe.refl _,
    fun c cell hc => ?_, fun _ ob h => ⟨ob, h, id, id⟩, rfl, fun c cell k hc hv _ => ?_,
    fun c cell' k hc hv => ?_, fun _ _ => ⟨fun _ _ h => h, fun _ _ _ h => h⟩, WritesOff.refl _ _⟩
  · obtain ⟨cell', h1, h2, -⟩ := killCells_spec l cells c cell hc
    exact ⟨cell', h1, h2⟩
  · obtain ⟨cell', h1, -, h3⟩ := killCells_spec l cells c cell hc
    by_cases hcl : c ∈ l
    · exact absurd hv (hk c hcl cell k hc)
    · simp only; rw [h1, h3 hcl]
  · simp only at hc
    by_cases hlt : c < cells.length
    · obtain ⟨cell, hc0⟩ : ∃ cell, cells[c]? = some cell := ⟨_, List.getElem?_eq_getElem hlt⟩
      obtain ⟨cell'', h1, h2, -⟩ := killCells_spec l cells c cell hc0
      rw [h1] at hc; cases hc
      rcases h2 with h2 | h2
      · exact ⟨cell, hc0, h2.symm⟩
      · rw [h2] at hv; cases hv
    · have : (killCells cells l)[c]? = none := by
        rw [List.getElem?_eq_none]; rw [length_killCells]; omega
      rw [this] at hc; cases hc

theorem storeAgree_objs_upd {S : Nat → Prop} (cells : List Cell) (objs : List Obj)
    (insts : List Inst) (pairs : Ghost) (conts : List Cont) {writes : List Loc}
    {acts acts' : List Act} {par par' wv wv' : List Nat} (o : Nat) (f : Obj → Obj)
    (hf : ∀ x, (f x).ty = x.ty)
    (hfl : ∀ x, (x.destroyed = true → (f x).destroyed = true) ∧ (x.leaked = true → (f x).leaked = true)) :
    StoreAgree S ⟨cells, objs, insts, pairs, conts, writes, acts, par, wv⟩
      ⟨cells, upd objs o f, insts, pairs, conts, writes, acts', par', wv'⟩ := by
  refine ⟨fun _ _ => rfl, ⟨fun o' ob h => ?_, Nat.le_refl _, Nat.le_refl _⟩, InstsLe.refl _,
    fun _ cell h => ⟨cell, h, .inl rfl⟩,
    fun o' ob h => ?_, rfl, fun _ _ _ h _ _ => h, fun _ cell _ h _ => ⟨cell, h, rfl⟩,
    fun _ _ => ⟨fun _ _ h => h, fun _ _ _ h => h⟩, WritesOff.refl _ _⟩
  · simp only [getElem?_upd]
    split
    · exact ⟨f ob, by simp [h], hf ob⟩
    · exact ⟨ob, h, rfl⟩
  · simp only [getElem?_upd]
    split
    · exact ⟨f ob, by simp [h], (hfl ob).1, (hfl ob).2⟩
    · exact ⟨ob, h, id, id⟩

theorem storeAgree_objs_append {S : Nat → Prop} (cells : List Cell) (objs : List Obj)
    (insts : List Inst) (pairs : Ghost) (conts : List Cont) {writes : List Loc}
    {acts acts' : List Act} {par par' wv wv' : List Nat} (new : Obj) :
    StoreAgree S ⟨cells, objs, insts, pairs, conts, writes, acts, par, wv⟩
      ⟨cells, objs ++ [new], insts, pairs, conts, writes, acts', par', wv'⟩ := by
  refine ⟨fun _ _ => rfl, ⟨fun o ob h => ⟨ob, ?_, rfl⟩, Nat.le_refl _, Nat.le_refl _⟩,
    InstsLe.refl _,
    fun _ cell h => ⟨cell, h, .inl rfl⟩, fun o ob h => ⟨ob, ?_, id, id⟩, rfl,
    fun _ _ _ h _ _ => h, fun _ cell _ h _ => ⟨cell, h, rfl⟩, fun _ _ => ⟨fun _ _ h => h, fun _ _ _ h => h⟩,
    WritesOff.refl _ _⟩
  · simp only at h ⊢; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  · simp only at h ⊢; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h

/-- A step that logs no write writes none of the cells `S` keeps. -/
theorem sf_writesOff_eq {S : Nat → Prop} {σ σ' : Store} (h : σ'.writes = σ.writes) :
    WritesOff S σ σ' :=
  ⟨[], by rw [h]; rfl, fun _ h => nomatch h⟩

/-- A location holds in a store whose cells only lost values (instances kept) what it held
before. -/
theorem sf_locHolds_back {σ σ' : Store}
    (hc : ∀ (c : Nat) (cell' : Cell), σ'.cells[c]? = some cell' → cell'.val = none ∨
      σ.cells[c]? = some cell')
    (hi : σ'.insts = σ.insts) : ∀ {l : Loc} {v : Value}, LocHolds σ' l v → LocHolds σ l v
  | .cell c, _, ⟨cell, h1, h2, h3⟩ => by
    rcases hc c cell h1 with h | h
    · rw [h] at h3; cases h3
    · exact ⟨cell, h, h2, h3⟩
  | .field i f, _, ⟨inst, h1, h2, h3⟩ => ⟨inst, by rw [← hi]; exact h1, h2, h3⟩
  | .obj _, _, h => h
  | .payload _ _ _, _, ⟨ty, ps, h1, h2⟩ => ⟨ty, ps, sf_locHolds_back hc hi h1, h2⟩
  | .member _ _, _, ⟨o, fs, j, h1, h2⟩ => ⟨o, fs, j, sf_locHolds_back hc hi h1, h2⟩
  | .box _, _, h => h

/-- A borrow stays frozen-OK across a step that logs no write and only removes cell values. -/
theorem sf_frozenOK_back {σ σ' : Store} {v : Value}
    (hc : ∀ (c : Nat) (cell' : Cell), σ'.cells[c]? = some cell' → cell'.val = none ∨
      σ.cells[c]? = some cell')
    (hi : σ'.insts = σ.insts) (hwr : σ'.writes = σ.writes) (h : FrozenOK σ v) : FrozenOK σ' v :=
  ⟨h.1, fun l ep hv he hr => ⟨by rw [hwr]; exact (h.2.1 l ep hv he hr).1,
    fun v' hl => (h.2.1 l ep hv he hr).2 v' (sf_locHolds_back hc hi hl)⟩,
    fun l ep i f hv hr hp hx he => by
      rw [hwr]; exact h.2.2 l ep i f hv hr hp (by unfold Excl at hx ⊢; rwa [hi] at hx)
        (by rwa [hi] at he)⟩

/-- A location rooted outside handler state holds in a store that keeps every cell what it
held. -/
theorem sf_locHolds_fwd {σ σ' : Store}
    (hc : ∀ (c : Nat) (cell : Cell), σ.cells[c]? = some cell → σ'.cells[c]? = some cell) :
    ∀ {l : Loc} {v : Value}, (∀ i f, l.root ≠ .field i f) → LocHolds σ l v → LocHolds σ' l v
  | .cell c, _, _, ⟨cell, h1, h2, h3⟩ => ⟨cell, hc c cell h1, h2, h3⟩
  | .field i f, _, hr, _ => absurd rfl (hr i f)
  | .obj _, _, _, h => h
  | .payload _ _ _, _, hr, ⟨ty, ps, h1, h2⟩ => ⟨ty, ps, sf_locHolds_fwd hc hr h1, h2⟩
  | .member _ _, _, hr, ⟨o, fs, j, h1, h2⟩ => ⟨o, fs, j, sf_locHolds_fwd hc hr h1, h2⟩
  | .box _, _, _, h => h

/-- A borrow frozen-OK in a store that grew cells (and logged no write) was so before, where the
instances whose state it borrows kept their kinds and clause-entry counts (`FzKeep σ' σ`). -/
theorem sf_frozenOK_of_fwd {σ σ' : Store} {v : Value}
    (hc : ∀ (c : Nat) (cell : Cell), σ.cells[c]? = some cell → σ'.cells[c]? = some cell)
    (hwr : σ'.writes = σ.writes) (hz : FzKeep σ' σ v) (h : FrozenOK σ' v) : FrozenOK σ v :=
  ⟨h.1, fun l ep hv he hr => ⟨by rw [← hwr]; exact (h.2.1 l ep hv he hr).1,
    fun v' hl => (h.2.1 l ep hv he hr).2 v' (sf_locHolds_fwd hc hr hl)⟩,
    fun l ep i f hv hr hp hx he => by
      obtain ⟨hx', he'⟩ := hz.field hv hr hx he
      rw [← hwr]; exact h.2.2 l ep i f hv hr hp hx' he'⟩

/-- A cell whose value needs no destruction holds no continuation. -/
theorem cellSafe_noCont {σ : Store} {c : Nat} (h : CellSafe p σ c) :
    ∀ cell k, σ.cells[c]? = some cell → cell.val ≠ some (.cont k) := by
  intro cell k hc hv
  obtain ⟨cell', h1, h2⟩ := h
  rw [hc] at h1; cases h1
  exact (h2 _ hv).1

/-! ## Scope invariants -/

/-- A frame that keeps no instance in scope and holds no loan. -/
def liveFree : Frame → Bool
  | .withOuter _ | .finally .. | .clause .. => false
  | _ => true

theorem liveFree_of_plain {f : Frame} (h : frameInst f = []) : liveFree f = true := by
  cases f <;> simp_all [frameInst, liveFree]

theorem live_cons_free {insts : List Inst} {f : Frame} {k : List Frame} {x : Nat}
    (hf : liveFree f = true) : Live insts (f :: k) x ↔ Live insts k x := by
  cases f <;> simp_all [Live, liveFree]

theorem live_append_free {insts : List Inst} {x : Nat} :
    ∀ {push k : List Frame}, (∀ f ∈ push, liveFree f = true) →
      (Live insts (push ++ k) x ↔ Live insts k x)
  | [], _, _ => Iff.rfl
  | f :: push, k, h => by
    rw [List.cons_append, live_cons_free (h f (by simp))]
    exact live_append_free fun g hg => h g (by simp [hg])

theorem live_append_plain {insts : List Inst} {x : Nat} {push k : List Frame}
    (h : ∀ f ∈ push, frameInst f = []) : Live insts (push ++ k) x ↔ Live insts k x :=
  live_append_free fun f hf => liveFree_of_plain (h f hf)

/-- What is in scope stays in scope under more frames. -/
theorem live_append {insts : List Inst} {x : Nat} :
    ∀ {pre k : List Frame}, Live insts k x → Live insts (pre ++ k) x
  | _, _, .inl h => .inl h
  | _, _, .inr (.inl h) => .inr (.inl (List.mem_append_right _ h))
  | _, _, .inr (.inr ⟨v, h⟩) => .inr (.inr ⟨v, List.mem_append_right _ h⟩)

theorem scoped_append {insts : List Inst} :
    ∀ {pre k : List Frame}, Scoped insts (pre ++ k) → Scoped insts k
  | [], _, h => h
  | _ :: pre, _, h => scoped_append (pre := pre) h.2.2

theorem scoped_push {insts : List Inst} {k : List Frame} :
    ∀ {push : List Frame}, (∀ f ∈ push, frameInst f = []) →
      (∀ f ∈ push, ∀ x ∈ frameCaps f, Live insts k x) → Scoped insts k →
      Scoped insts (push ++ k)
  | [], _, _, h => h
  | f :: push, hp, hc, h => by
    have hf : frameInst f = [] := hp f (by simp)
    refine ⟨fun x hx => (live_append_plain fun g hg => hp g (by simp [hg])).mpr
      (hc f (by simp) x hx), ?_, scoped_push (fun g hg => hp g (by simp [hg]))
        (fun g hg => hc g (by simp [hg])) h⟩
    cases f <;> simp_all [FrameScoped, frameInst]

/-- A clause frame in `push ++ base` with `push` free of clause frames is in `base`. -/
theorem split_plain {a : Frame} (ha : frameInst a ≠ []) :
    ∀ {push base pre post : List Frame}, (∀ f ∈ push, frameInst f = []) →
      pre ++ a :: post = push ++ base → ∃ preB, base = preB ++ a :: post ∧ pre = push ++ preB
  | [], base, pre, post, _, h => ⟨pre, h.symm, rfl⟩
  | f :: push, base, [], post, hp, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ hp f (by simp)) ha
  | f :: push, base, g :: pre, post, hp, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨preB, h1, h2⟩ := split_plain ha (fun g hg => hp g (by simp [hg])) h.2
    exact ⟨preB, h1, by rw [h.1, h2]; rfl⟩

/-- A store change that keeps the continuations and the cells holding them, and only adds cells;
it keeps the program and every object's type (what handler state's typing reads). -/
structure Kept (s s' : State) : Prop where
  conts : s'.conts = s.conts
  contc : ∀ (c : Nat) (cell : Cell) (k : Nat), s.cells[c]? = some cell →
    cell.val = some (.cont k) → k < s.conts.length → s'.cells[c]? = some cell
  holds : ∀ (c : Nat) (cell' : Cell) (k : Nat), s'.cells[c]? = some cell' →
    cell'.val = some (.cont k) → ∃ cell : Cell, s.cells[c]? = some cell ∧ cell.val = cell'.val
  len : s.cells.length ≤ s'.cells.length
  prog : s'.prog = s.prog
  objs : ∀ (o : Nat) (ob : Obj), s.objs[o]? = some ob → ∃ ob' : Obj, s'.objs[o]? = some ob' ∧
    ob'.ty = ob.ty

/-- What handler state's typing (`FieldInv`) reads of a step's store: the program, every
object's type, no fewer cells. -/
structure StoreKept (s s' : State) : Prop where
  prog : s'.prog = s.prog
  objs : ∀ (o : Nat) (ob : Obj), s.objs[o]? = some ob → ∃ ob' : Obj, s'.objs[o]? = some ob' ∧
    ob'.ty = ob.ty
  len : s.cells.length ≤ s'.cells.length

theorem Kept.store {s s' : State} (h : Kept s s') : StoreKept s s' := ⟨h.prog, h.objs, h.len⟩

theorem StoreKept.refl (s : State) : StoreKept s s :=
  ⟨rfl, fun _ ob h => ⟨ob, h, rfl⟩, Nat.le_refl _⟩

/-- What a `StoreKept` change keeps of the store, given no fewer instances. -/
theorem StoreKept.objsLe {s s' : State} (hk : StoreKept s s')
    (hi : s.insts.length ≤ s'.insts.length) (g g' : Ghost) :
    ObjsLe (s.store g) (s'.store g') :=
  ⟨hk.objs, hk.len, hi⟩

/-- `Kept` reads no frame. -/
theorem Kept.virt {s s' : State} (h : Kept s s') (A B : List Frame) :
    Kept { s with k := A } { s' with k := B } :=
  ⟨h.conts, h.contc, h.holds, h.len, h.prog, h.objs⟩

/-- `StoreKept` reads no frame. -/
theorem StoreKept.virt {s s' : State} (h : StoreKept s s') (A B : List Frame) :
    StoreKept { s with k := A } { s' with k := B } :=
  ⟨h.prog, h.objs, h.len⟩

/-- `FieldAt` reads only the fields. -/
theorem fieldAt_of_fields {a b : Inst} (h : a.fields = b.fields) (f : String) :
    FieldAt a f = FieldAt b f := by
  simp [FieldAt, h]

/-- `FieldInv` at one instance. -/
def FieldInvAt (s : State) (x : Nat) (inst : Inst) : Prop :=
  match inst.kind with
  | .root _ => inst.fields = []
  | .user h _ =>
    inst.fields.map (·.1) = h.fields.map (·.name) ∧ (h.fields.map (·.name)).Nodup ∧
    (∀ q ∈ h.fields, ∀ v, FieldAt inst q.name = some v →
      VTy s.prog (s.store Ghost.none) v q.ty) ∧
    (inst.active = true → ∀ q ∈ h.fields, copyTy s.prog q.ty = true →
      ∃ v, FieldAt inst q.name = some v) ∧
    (Frame.withOuter x ∈ s.k → ∀ q ∈ h.fields, ∃ v, FieldAt inst q.name = some v) ∧
    (inst.active = true → h.finBody = none → ∀ q ∈ h.fields, ∃ v, FieldAt inst q.name = some v)

theorem fieldInv_iff {s : State} :
    FieldInv s ↔ ∀ x inst, s.insts[x]? = some inst → FieldInvAt s x inst := Iff.rfl

/-- An instance keeps `FieldInvAt` across a step that keeps the program and the objects' types,
and keeps its kind and fields, activates it not, and adds no `withOuter` frame of it. -/
theorem fieldInvAt_of {s s' : State} (hk : StoreKept s s')
    (hlen : s.insts.length ≤ s'.insts.length)
    {x : Nat} {inst inst' : Inst} (hkd : inst'.kind = inst.kind) (hfl : inst'.fields = inst.fields)
    (hact : inst'.active = true → inst.active = true)
    (hwo : Frame.withOuter x ∈ s'.k → Frame.withOuter x ∈ s.k)
    (h : FieldInvAt s x inst) : FieldInvAt s' x inst' := by
  have hFA := fieldAt_of_fields hfl
  unfold FieldInvAt at h ⊢
  rw [hkd]
  cases hkk : inst.kind with
  | root e => simp only [hkk] at h; rw [hfl]; exact h
  | user hd caps =>
    simp only [hkk] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨hfl ▸ h1, h2, fun q hq v hv => ?_, fun ha q hq hc => ?_, fun hw q hq => ?_,
      fun ha hf q hq => ?_⟩
    · rw [hFA] at hv; rw [hk.prog]; exact vty_mono (hk.objsLe hlen _ _) (h3 q hq v hv)
    · rw [hFA]; exact h4 (hact ha) q hq (hk.prog ▸ hc)
    · rw [hFA]; exact h5 (hwo hw) q hq
    · rw [hFA]; exact h6 (hact ha) hf q hq

/-- Handler state survives a step that keeps the program, the objects' types and every
instance's kind and fields, activates none, and adds no `withOuter` frame. -/
theorem fieldInv_of {s s' : State} (hk : StoreKept s s') (hlen : s.insts.length ≤ s'.insts.length)
    (hi : ∀ (x : Nat) (inst' : Inst), s'.insts[x]? = some inst' → ∃ inst : Inst,
      s.insts[x]? = some inst ∧ inst'.kind = inst.kind ∧ inst'.fields = inst.fields ∧
      (inst'.active = true → inst.active = true))
    (hwo : ∀ x, Frame.withOuter x ∈ s'.k → Frame.withOuter x ∈ s.k)
    (h : FieldInv s) : FieldInv s' := by
  intro x inst' hx
  obtain ⟨inst, h0, hkd, hfl, hact⟩ := hi x inst' hx
  exact fieldInvAt_of hk hlen hkd hfl hact (hwo x) (h x inst h0)

/-- A step that leaves the instances alone, pops frames that keep nothing in scope and pushes
plain frames whose code, like the new mode's, names only what the popped frames and old mode
named. -/
theorem invV_step {s s' : State} {pop push base : List Frame} (hi : s'.insts = s.insts)
    (hk : s.k = pop ++ base) (hk' : s'.k = push ++ base) (hpop : ∀ f ∈ pop, liveFree f = true)
    (hpush : ∀ f ∈ push, frameInst f = [])
    (hU : ∀ x, (x ∈ modeCaps s'.mode ∨ ∃ f ∈ push, x ∈ frameCaps f) →
      x ∈ modeCaps s.mode ∨ ∃ f ∈ pop, x ∈ frameCaps f)
    (hkept : StoreKept s s') (hsc : ScopeV s) : ScopeV s' := by
  obtain ⟨ha, hl, hfl⟩ := hsc
  have hlive : ∀ x, Live s'.insts s'.k x ↔ Live s.insts base x := fun x => by
    rw [hk', hi]; exact live_append_plain hpush
  have hlive0 : ∀ x, Live s.insts s.k x ↔ Live s.insts base x := fun x => by
    rw [hk]; exact live_append_free hpop
  have hsb : Scoped s.insts base := scoped_append (hk ▸ ha.stack)
  -- what the old mode and the popped frames name is in scope below them
  have hold : ∀ x, (x ∈ modeCaps s.mode ∨ ∃ f ∈ pop, x ∈ frameCaps f) → Live s.insts base x := by
    rintro x (hx | ⟨f, hf, hx⟩)
    · exact (hlive0 x).mp (ha.mode x hx)
    · have hs := ha.stack
      rw [hk] at hs
      obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hf
      have hs2 : Scoped s.insts (f :: (l2 ++ base)) := scoped_append (pre := l1) (by simpa using hs)
      exact (live_append_free fun g hg => hpop g (by simp [hg])).mp (hs2.1 x hx)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, fieldInv_of hkept (by rw [hi]; exact Nat.le_refl _)
    (fun x inst' h => ⟨inst', hi ▸ h, rfl, rfl, id⟩) (fun x hw => ?_) hfl⟩
  · rw [hk', hi]
    exact scoped_push hpush (fun f hf x hx => hold x (hU x (.inr ⟨f, hf, hx⟩))) hsb
  · intro x hx; exact (hlive x).mpr (hold x (hU x (.inl hx)))
  · intro x hx; rw [hi]; exact ha.active x ((hlive0 x).mpr ((hlive x).mp hx))
  · intro x inst h caps h1 h2; rw [hi] at h1; exact ha.below x inst h caps h1 h2
  · intro i inst h' caps' h1 hk1 hsh h2
    rw [hi] at h1
    obtain ⟨op, cs, ex, hm⟩ := hl.loan i inst h' caps' h1 hk1 hsh h2
    rw [hk] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact absurd (hpop _ hm) (by simp [liveFree])
    · exact ⟨op, cs, ex, by rw [hk']; exact List.mem_append_right _ hm⟩
  · intro pre i op cs ex post hs
    rw [hk'] at hs
    obtain ⟨preB, hb, hpre⟩ := split_plain (a := .clause i op cs ex) (by simp [frameInst]) hpush hs.symm
    obtain ⟨N, h1, h2, h3, h4, h5⟩ := hl.above (pop ++ preB) i op cs ex post (by rw [hk, hb]; simp)
    have hin : ∀ x, (x ∈ modeCaps s.mode ∨ ∃ f ∈ pop, x ∈ frameCaps f) → x < i ∨ N ≤ x := by
      rintro x (hx | ⟨f, hf, hx⟩)
      · exact h4 x hx
      · exact h3 f (List.mem_append_left _ hf) x (List.mem_append_left _ hx)
    refine ⟨N, h1, by rw [hi]; exact h2, fun f hf x hx => ?_, fun x hx => hin x (hU x (.inl hx)),
      fun x inst h caps hx h' => h5 x inst h caps hx (by rw [← hi]; exact h')⟩
    rw [hpre] at hf
    rcases List.mem_append.mp hf with hf | hf
    · rw [hpush f hf, List.append_nil] at hx
      exact hin x (hU x (.inr ⟨f, hf, hx⟩))
    · exact h3 f (List.mem_append_right _ hf) x hx
  · rw [hk'] at hw; rw [hk]
    rcases List.mem_append.mp hw with hw | hw
    · exact absurd (hpush _ hw) (by simp [frameInst])
    · exact List.mem_append_right _ hw

/-! ### The logical stack (W₃) -/

theorem Kept.of_agree {S : Nat → Prop} {s s' : State} (h : StoreAgree S (s.store g) (s'.store g))
    (hp : s'.prog = s.prog := by rfl) : Kept s s' :=
  ⟨h.conts, h.contc, h.holds, h.length, hp, h.objs.ty⟩

theorem Kept.of_eq {s s' : State} (hc : s'.cells = s.cells) (hk : s'.conts = s.conts)
    (hp : s'.prog = s.prog := by rfl)
    (ho : ∀ (o : Nat) (ob : Obj), s.objs[o]? = some ob → ∃ ob' : Obj, s'.objs[o]? = some ob' ∧
      ob'.ty = ob.ty := by exact fun _ ob h => ⟨ob, h, rfl⟩) :
    Kept s s' :=
  ⟨hk, fun c cell k h _ _ => by rw [hc]; exact h,
    fun c cell' k h _ => ⟨cell', by rw [← hc]; exact h, rfl⟩, by rw [hc]; exact Nat.le_refl _, hp,
    ho⟩

/-- One fresh object appended keeps every object's type. -/
theorem objs_append_ty {objs : List Obj} (new : Obj) :
    ∀ (o : Nat) (ob : Obj), objs[o]? = some ob → ∃ ob' : Obj, (objs ++ [new])[o]? = some ob' ∧
      ob'.ty = ob.ty :=
  fun _ ob h => ⟨ob, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h,
    rfl⟩

theorem ClauseAlloc.mono {s s' : State} (hl : s.cells.length ≤ s'.cells.length) {f : Frame}
    (h : ClauseAlloc s f) : ClauseAlloc s' f :=
  fun i op cs ex hf c hc => Nat.lt_of_lt_of_le (h i op cs ex hf c hc) hl

theorem clauseAlloc_of {s : State} {f : Frame} (h : frameInst f = [] ∨ liveFree f = true) :
    ClauseAlloc s f := by
  intro i op cs ex hf; subst hf; rcases h with h | h <;> simp [frameInst, liveFree] at h

/-- A continuation a cell holds exists, so one made later is in no cell. -/
theorem kept_contBound {s s' : State} (hk : Kept s s')
    (hG : ∀ (b : Nat) (cell : Cell) (c : Nat), s.cells[b]? = some cell →
      cell.val = some (.cont c) → c < s.conts.length) :
    ∀ (b : Nat) (cell : Cell) (c : Nat), s'.cells[b]? = some cell →
      cell.val = some (.cont c) → c < s'.conts.length := fun b cell c h hv => by
  rw [hk.conts]
  obtain ⟨cell0, h0, hv0⟩ := hk.holds b cell c h hv
  exact hG b cell0 c h0 (hv0.trans hv)

/-- Instances keep their kinds; any new one comes after the old. -/
def InstsKept (s s' : State) : Prop :=
  (∀ (i : Nat) (inst : Inst), s.insts[i]? = some inst →
    ∃ inst' : Inst, s'.insts[i]? = some inst' ∧ inst'.kind = inst.kind) ∧
  (∀ (i : Nat) (inst' : Inst), s'.insts[i]? = some inst' → i < s.insts.length →
    ∃ inst : Inst, s.insts[i]? = some inst ∧ inst.kind = inst'.kind)

theorem InstsKept.of_eq {s s' : State} (hi : s'.insts = s.insts) : InstsKept s s' :=
  ⟨fun i inst h => ⟨inst, by rw [hi]; exact h, rfl⟩,
    fun i inst' h _ => ⟨inst', by rw [← hi]; exact h, rfl⟩⟩

/-- A frame the logical stack keeps as it is. -/
def PlainF (s : State) (f : Frame) : Prop :=
  (∀ i l cn, f ≠ .resumeRet i l cn) ∧ ∀ F, ¬ FreshAt s f F

theorem plainF_of {s : State} {f : Frame} (h1 : frameInst f = [] ∨ liveFree f = true)
    (h2 : ∀ i l cn, f ≠ .resumeRet i l cn) : PlainF s f := by
  refine ⟨h2, fun F ⟨i, op, cs, ex, b, c, hf, _⟩ => ?_⟩
  subst hf; rcases h1 with h1 | h1 <;> simp [frameInst, liveFree] at h1

theorem freshAt_fwd {s s' : State} (hk : Kept s s') (hi : InstsKept s s') {f : Frame}
    {F : List Frame} (h : FreshAt s f F) : FreshAt s' f F := by
  obtain ⟨i, op, cs, ex, b, c, hf, ⟨inst, h0, caps, cl, h1, h2, h3, h4⟩, hb, ⟨cell, hc, hv⟩, hF⟩ := h
  obtain ⟨inst', h1', e'⟩ := hi.1 i inst h1
  have hlt : c < s.conts.length := (List.getElem?_eq_some_iff.mp hF).1
  exact ⟨i, op, cs, ex, b, c, hf, ⟨inst', h0, caps, cl, h1', e'.trans h2, h3, h4⟩, hb,
    ⟨cell, hk.contc b cell c hc hv hlt, hv⟩, by rw [hk.conts]; exact hF⟩

theorem freshAt_back {s s' : State} (hk : Kept s s') (hi : InstsKept s s')
    (hci : ∀ (c : Nat) (F : List Frame) (i : Nat), s.conts[c]? = some ⟨some F, i, .fresh⟩ →
      i < s.insts.length) {f : Frame} {F : List Frame} (h : FreshAt s' f F) : FreshAt s f F := by
  obtain ⟨i, op, cs, ex, b, c, hf, ⟨inst', h0, caps, cl, h1, h2, h3, h4⟩, hb, ⟨cell', hc, hv⟩, hF⟩ := h
  rw [hk.conts] at hF
  obtain ⟨inst, h1', e'⟩ := hi.2 i inst' h1 (hci c F i hF)
  obtain ⟨cell, hc0, hv0⟩ := hk.holds b cell' c hc hv
  exact ⟨i, op, cs, ex, b, c, hf, ⟨inst, h0, caps, cl, h1', e'.trans h2, h3, h4⟩, hb,
    ⟨cell, hc0, hv0.trans hv⟩, hF⟩

theorem expand_mono {s s' : State} (hk : Kept s s') (hi : InstsKept s s')
    (hci : ∀ (c : Nat) (F : List Frame) (i : Nat), s.conts[c]? = some ⟨some F, i, .fresh⟩ →
      i < s.insts.length) {k L : List Frame} (h : Expand s k L) : Expand s' k L := by
  induction h with
  | nil => exact .nil
  | plain h1 h2 h3 _ ih =>
    exact .plain h1 (fun F hF => h2 F (freshAt_back hk hi hci hF)) (h3.mono hk.len) ih
  | bridge h1 h2 h3 _ ih =>
    exact .bridge h1 (fun F hF => h2 F (freshAt_back hk hi hci hF)) (h3.mono hk.len) ih
  | fresh h1 h2 _ _ ih1 ih2 => exact .fresh (freshAt_fwd hk hi h1) (h2.mono hk.len) ih1 ih2

theorem expand_cons_plain {s : State} {f : Frame} {k L : List Frame} (h : Expand s (f :: k) L)
    (hp : PlainF s f) : ∃ L', L = f :: L' ∧ Expand s k L' := by
  generalize hx : f :: k = x at h
  cases h with
  | nil => cases hx
  | plain _ _ _ hk =>
    injection hx with h1 h2; subst h1 h2; exact ⟨_, rfl, hk⟩
  | bridge => injection hx with h1 h2; subst h1; exact absurd rfl (hp.1 _ _ _)
  | fresh hF => injection hx with h1 h2; subst h1; exact absurd hF (hp.2 _)

theorem expand_append_plain {s : State} :
    ∀ {pop base L : List Frame}, Expand s (pop ++ base) L → (∀ f ∈ pop, PlainF s f) →
      ∃ Lb, L = pop ++ Lb ∧ Expand s base Lb
  | [], _, L, h, _ => ⟨L, rfl, h⟩
  | f :: pop, base, L, h, hp => by
    obtain ⟨L', rfl, hk⟩ := expand_cons_plain h (hp f (by simp))
    obtain ⟨Lb, rfl, hb⟩ := expand_append_plain hk (fun g hg => hp g (by simp [hg]))
    exact ⟨Lb, rfl, hb⟩

theorem expand_push {s : State} {base Lb : List Frame} (h : Expand s base Lb) :
    ∀ {push : List Frame}, (∀ f ∈ push, PlainF s f) → (∀ f ∈ push, ClauseAlloc s f) →
      Expand s (push ++ base) (push ++ Lb)
  | [], _, _ => h
  | f :: push, hp, ha => .plain (hp f (by simp)).1 (hp f (by simp)).2 (ha f (by simp))
      (expand_push h (fun g hg => hp g (by simp [hg])) fun g hg => ha g (by simp [hg]))

/-- `invV_step` for the logical stack: the popped and pushed frames are its own, and the
continuations with the cells holding them stay. -/
theorem inv_step {s s' : State} {pop push base : List Frame} (hi : s'.insts = s.insts)
    (hk : s.k = pop ++ base) (hk' : s'.k = push ++ base) (hpop : ∀ f ∈ pop, liveFree f = true)
    (hpush : ∀ f ∈ push, frameInst f = [])
    (hU : ∀ x, (x ∈ modeCaps s'.mode ∨ ∃ f ∈ push, x ∈ frameCaps f) →
      x ∈ modeCaps s.mode ∨ ∃ f ∈ pop, x ∈ frameCaps f)
    (hkept : Kept s s') (hpopR : ∀ f ∈ pop, ∀ i l cn, f ≠ .resumeRet i l cn)
    (hpushR : ∀ f ∈ push, ∀ i l cn, f ≠ .resumeRet i l cn)
    (hsc : ScopeInv s) : ScopeInv s' := by
  obtain ⟨L, hE, hV, hci, hG⟩ := hsc
  rw [hk] at hE
  obtain ⟨Lb, rfl, hEb⟩ := expand_append_plain hE
    (fun f hf => plainF_of (.inr (hpop f hf)) (hpopR f hf))
  refine ⟨push ++ Lb, ?_, invV_step (s := { s with k := pop ++ Lb })
    (s' := { s' with k := push ++ Lb }) hi rfl rfl hpop hpush hU (hkept.store.virt _ _) hV,
    fun c F i h => ?_,
    kept_contBound hkept hG⟩
  · rw [hk']
    exact expand_push (expand_mono hkept (InstsKept.of_eq hi) hci hEb)
      (fun f hf => plainF_of (.inl (hpush f hf)) (hpushR f hf))
      (fun f hf => clauseAlloc_of (.inl (hpush f hf)))
  · rw [hi]; exact hci c F i (by rw [← hkept.conts]; exact h)

/-- A step that keeps the instances and the stack, and whose new mode names no more. -/
theorem inv_same {s s' : State} (hi : s'.insts = s.insts) (hk : s'.k = s.k)
    (hm : ∀ x ∈ modeCaps s'.mode, x ∈ modeCaps s.mode) (hkept : Kept s s') (h : ScopeInv s) :
    ScopeInv s' :=
  inv_step (pop := []) (push := []) hi rfl hk (by simp) (by simp)
    (by rintro x (hx | ⟨f, hf, -⟩); exact .inl (hm x hx); simp at hf) hkept (by simp) (by simp) h

/-- A step to a returned value that keeps the instances and the stack. -/
theorem inv_ret {s s' : State} {v : Value} (hi : s'.insts = s.insts) (hk : s'.k = s.k)
    (hm : s'.mode = .ret v) (hkept : Kept s s') (h : ScopeInv s) : ScopeInv s' :=
  inv_same hi hk (by intro x hx; rw [hm] at hx; simp [modeCaps] at hx) hkept h

/-- A returned value meets plain frame `f`, which is replaced by plain frames `push` and code
naming no more than `f`. -/
theorem inv_pop {s s' : State} {v : Value} {f : Frame} {push k : List Frame}
    (hi : s'.insts = s.insts) (_hm : s.mode = .ret v) (hk : s.k = f :: k) (hk' : s'.k = push ++ k)
    (hf : liveFree f = true) (hpush : ∀ g ∈ push, frameInst g = [])
    (hU : ∀ x, (x ∈ modeCaps s'.mode ∨ ∃ g ∈ push, x ∈ frameCaps g) → x ∈ frameCaps f)
    (hkept : Kept s s') (hfR : ∀ i l cn, f ≠ .resumeRet i l cn)
    (hpushR : ∀ g ∈ push, ∀ i l cn, g ≠ .resumeRet i l cn)
    (h : ScopeInv s) : ScopeInv s' :=
  inv_step (pop := [f]) hi (by rw [hk]; rfl) hk' (by simpa using hf) hpush
    (fun x hx => .inr ⟨f, by simp, hU x hx⟩) hkept (by simpa using hfR) hpushR h

/-- A handler's capabilities are older than it. -/
theorem ScopeInv.below {s : State} (h : ScopeInv s) : ∀ (x : Nat) inst hd caps,
    s.insts[x]? = some inst → inst.kind = .user hd caps → ∀ y ∈ caps, y < x := by
  obtain ⟨L, -, hV, -⟩ := h
  exact hV.ambient.below

/-- The logical stack keeps every `withOuter` frame of the machine's. -/
theorem expand_withOuter {s : State} {x : Nat} {k L : List Frame} (h : Expand s k L) :
    Frame.withOuter x ∈ k → Frame.withOuter x ∈ L := by
  induction h with
  | nil => exact id
  | plain _ _ _ _ ih =>
    intro hw
    rcases List.mem_cons.mp hw with h | h
    · rw [h]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)
  | bridge hCP _ _ _ ih =>
    intro hw
    rcases List.mem_cons.mp hw with h | h
    · cases h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨cs', h'⟩ := hCP _ h; cases h'
    rcases List.mem_cons.mp h with h | h
    · cases h
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h))
  | fresh hF _ _ _ _ ih2 =>
    intro hw
    rcases List.mem_cons.mp hw with h | h
    · obtain ⟨_, _, _, _, _, _, he, _⟩ := hF; rw [← h] at he; cases he
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih2 h))

theorem ScopeInv.fields {s : State} (h : ScopeInv s) : FieldInv s := by
  obtain ⟨L, hE, hV, -⟩ := h
  exact fieldInv_of (s := { s with k := L }) ⟨rfl, fun _ ob h => ⟨ob, h, rfl⟩, Nat.le_refl _⟩
    (Nat.le_refl _)
    (fun x inst' h => ⟨inst', h, rfl, rfl, id⟩) (fun x hw => expand_withOuter hE hw) hV.fields

/-- What the scoping says of a frame on top of the stack that the logical stack keeps. -/
theorem ScopeInv.top {s : State} {f : Frame} {k : List Frame} (h : ScopeInv s) (hk : s.k = f :: k)
    (hf : PlainF s f) : ∃ Lb, Expand s k Lb ∧ (∀ x ∈ frameCaps f, Live s.insts Lb x) ∧
      FrameScoped s.insts f Lb := by
  obtain ⟨L, hE, hV, -⟩ := h
  rw [hk] at hE
  obtain ⟨Lb, rfl, hEb⟩ := expand_cons_plain hE hf
  exact ⟨Lb, hEb, hV.ambient.stack.1, hV.ambient.stack.2.1⟩

theorem lookup_cons_ne {x n : String} {b0 b : Bind} {env : Env}
    (h : lookup ((x, b0) :: env) n = some b) (hb : b ≠ b0) : x ≠ n ∧ lookup env n = some b := by
  by_cases hx : x = n
  · subst hx; simp [lookup] at h; exact absurd h.symm hb
  · refine ⟨hx, ?_⟩
    have : (x == n) = false := by simpa using hx
    simpa [lookup, List.find?_cons, this] using h

/-- A name bound to a cell is no abort target: `TgtOf` looks past it. -/
theorem tgtOf_cell {σ : Store} {x n : String} {e : Entry} {Γ : Ctx} {c t : Nat} {env : Env}
    {O : List String} (h : TgtOf σ ((x, e) :: Γ) ((x, .cell c) :: env) n O t) :
    x ≠ n ∧ TgtOf σ Γ env n O t := by
  rcases h with ⟨i, s, hli, hf, hti⟩ | ⟨i, hli, hti⟩
  · obtain ⟨hne, hl'⟩ := lookup_cons_ne hli (by simp)
    have hne' : (x == n) = false := by simpa using hne
    simp only [Ctx.capSig_cons, hne', Bool.false_eq_true, ↓reduceIte] at hf
    exact ⟨hne, .inl ⟨i, s, hl', hf, hti⟩⟩
  · obtain ⟨hne, hl'⟩ := lookup_cons_ne hli (by simp)
    exact ⟨hne, .inr ⟨i, hl', hti⟩⟩

theorem valOK_cell {σ : Store} {x : String} {c : Nat} {env : Env} {r : Arr}
    (h : ValOK p C σ env r) : ValOK p C σ ((x, .cell c) :: env) r :=
  fun hn i hli => h hn i (lookup_cons_ne hli (by simp)).2

/-- Code in a new `let` scope aborts to the scope end, which owes nothing at an abort point that
owes nothing unguarded to its target, and then on through what follows it (`U`). -/
theorem abOKw_cells {σ : Store} {U : Nat → Ctx → Env → Prop} {A : List Arr} {Γ : Ctx} {env : Env}
    {x : String} {T : Ty} {b : Bool} {c : Nat}
    (h : AbOKw p C σ (fun t Γa => U t Γa env) (A.map Arr.tail) Γ env) :
    AbOKw p C σ (fun t Γa => ∃ env1 Γ1, CellsPre (fun e => e.free p = true) [c]
      ((x, .cell c) :: env) Γa env1 Γ1 ∧ U t Γ1 env1) A ((x, .loc T b) :: Γ) ((x, .cell c) :: env) := by
  refine ⟨fun i hi => h.1 i (by simpa [envCaps] using hi), fun r hr => ?_⟩
  have hr' := h.2 r.tail (List.mem_map_of_mem hr)
  refine ⟨valOK_cell hr'.1, fun Γa hg hl hf t ht => ?_⟩
  obtain ⟨hne, ht'⟩ := tgtOf_cell ht
  match Γa, hg, r, hl, hr' with
  | (y, a) :: Γa', ⟨hy, ha, hg'⟩, ⟨n, (_, _) :: rest, val, ops⟩, ⟨_, _, hl'⟩, hr' =>
    subst hy
    have hf' : a.guarded p = true ∧ Ctx.abortFreeTo p Γa' n = true := by
      simpa [Ctx.abortFreeTo, hne] using hf
    exact ⟨env, Γa', ⟨y, a, env, Γa', rfl, rfl, Entry.free_of_gle ha hf'.1, rfl, rfl⟩,
      hr'.2 Γa' hg' hl' hf'.2 t ht'⟩

/-- Code in a new `let` scope aborts to the scope end, which owes nothing at an abort point that
owes nothing unguarded to its target, and then on through the enclosing abort path. -/
theorem abOK_cells {σ : Store} {A : List Arr} {Γ : Ctx} {env : Env} {w n : Nat} {k : List Frame}
    {x : String} {T : Ty} {b : Bool} {c : Nat} (h : AbOK p C σ (A.map Arr.tail) Γ env w n k) :
    AbOK p C σ A ((x, .loc T b) :: Γ) ((x, .cell c) :: env) w n (.cells [c] :: k) :=
  abOKw_mono (InstsLe.refl σ) (fun t Γa h => by rw [UTy]; exact .inl h)
    (abOKw_cells (U := fun t Γa env => UTy p C σ t Γa env w n k) h)

/-- The cells a `CellsPre` chain names are the front of the environment's cells. -/
theorem cellsPre_cellsOf {P : Entry → Prop} :
    ∀ {L : List Nat} {env : Env} {Γ : Ctx} {env0 : Env} {Γ0 : Ctx},
      CellsPre P L env Γ env0 Γ0 → cellsOf env = L ++ cellsOf env0
  | [], _, _, _, _, h => by
    obtain ⟨rfl, -⟩ := h
    rfl
  | c :: L, _, _, _, _, h => by
    obtain ⟨x, e, env', Γ', rfl, -, -, h⟩ := h
    simp only [cellsOf, List.cons_append, cellsPre_cellsOf h]

/-- The context `Γ` realized by `env` is realized by the environment `env0` below a `CellsPre`
chain. -/
theorem cellsPre_real {P : Entry → Prop} {σ : Store} :
    ∀ {L : List Nat} {env : Env} {Γ : Ctx} {env0 : Env} {Γ0 : Ctx},
      CellsPre P L env Γ env0 Γ0 → Real p C σ Γ env → Real p C σ Γ0 env0
  | [], _, _, _, _, h, hr => by
    obtain ⟨rfl, rfl⟩ := h
    exact hr
  | c :: L, _, _, _, _, h, hr => by
    obtain ⟨x, e, env', Γ', rfl, rfl, _, h⟩ := h
    obtain ⟨-, -, hr'⟩ := hr
    exact cellsPre_real h hr'

/-- Every cell a `CellsPre` chain names is safe to end, given that each named entry, realized
as a cell, is safe under `P`. -/
theorem cellsPre_safe {P : Entry → Prop} {σ : Store}
    (hs : ∀ e c, EntryReal p C σ e (.cell c) → P e → CellSafe p σ c) :
    ∀ {L : List Nat} {env : Env} {Γ : Ctx} {env0 : Env} {Γ0 : Ctx},
      CellsPre P L env Γ env0 Γ0 → Real p C σ Γ env → ∀ c ∈ L, CellSafe p σ c
  | [], _, _, _, _, _, _, c, hc => by simp at hc
  | c' :: L, _, _, _, _, h, hr, c, hc => by
    obtain ⟨x, e, env', Γ', rfl, rfl, hf, h⟩ := h
    obtain ⟨-, hent, hr'⟩ := hr
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hs e _ hent hf
    · exact cellsPre_safe hs h hr' c hc

/-! ## Values -/

theorem vty_bool {σ : Store} {v : Value} (h : VTy p σ v .bool) : ∃ b, v = .bool b := by
  cases v <;> simp_all [VTy]

theorem vty_int {σ : Store} {v : Value} (h : VTy p σ v .int) : ∃ n, v = .int n := by
  cases v <;> simp_all [VTy]

theorem vty_str {σ : Store} {v : Value} (h : VTy p σ v .str) : ∃ x, v = .str x := by
  cases v <;> simp_all [VTy]

theorem vty_unit {σ : Store} {v : Value} (h : VTy p σ v .unit) : v = .unit := by
  cases v <;> simp_all [VTy]

theorem vty_binop {σ : Store} (op : BinOp) (x y : Int) : VTy p σ (binop op x y) (binTy op) := by
  cases op <;> simp [binop, binTy, VTy]

/-! ## Environments -/

theorem envOK_cons {w c : Nat} {env : Env} (x : String) (henv : EnvOK w env)
    (hlt : ∀ c' ∈ cellsOf env, c' < c) (hw : w ≤ c) : EnvOK w ((x, .cell c) :: env) := by
  refine ⟨?_, ?_⟩
  · simp only [cellsOf, List.pairwise_cons]
    exact ⟨fun c' hc' => hlt c' hc', henv.1⟩
  · intro c' hc'
    simp only [cellsOf, List.mem_cons] at hc'
    rcases hc' with rfl | hc'
    · exact hw
    · exact henv.2 c' hc'

/-! ## Inverting `chkArgs` -/

theorem chkArgs_nil {Γ : Ctx} {done ts : List Ty} {r : Ctx × List Arr × Bool × List Node}
    (h : chkArgs p C Γ done ts [] = some r) : ts = [] ∧ r = (Γ, [], false, []) := by
  cases ts with
  | nil => simp [chkArgs] at h; exact ⟨rfl, h.symm⟩
  | cons t ts => simp [chkArgs] at h

theorem drop_cons {ts : List Ty} {n : Nat} {t : Ty} {ts' : List Ty} (h : ts.drop n = t :: ts') :
    ts[n]? = some t ∧ ts.take n ++ [t] = ts.take (n + 1) ∧ ts.drop (n + 1) = ts' ∧ n < ts.length := by
  have h1 : ts[n]? = some t := by
    have := List.getElem?_drop (xs := ts) (i := n) (j := 0); rw [h] at this; simpa using this.symm
  refine ⟨h1, ?_, ?_, (List.getElem?_eq_some_iff.mp h1).1⟩
  · rw [List.take_add_one, h1]; rfl
  · rw [← List.drop_drop, h]; rfl

theorem drop_nil {ts : List Ty} {n : Nat} (h : ts.drop n = []) (hn : n ≤ ts.length) :
    ts.length = n := by
  have := List.length_drop (l := ts) (i := n); rw [h] at this; simp at this; omega

/-! ## The environment of a call -/

theorem bindLoop_cells : ∀ (l : List (Param × Value)) (n : Nat) (env : Env) (cs : List Nat),
    (bindLoop l n env cs).2 = cs ++ List.range' n l.length
  | [], _, _, _ => by simp [bindLoop]
  | (q, _) :: l, n, env, cs => by
    simp only [bindLoop, bindLoop_cells l (n + 1), List.length_cons, List.range'_succ,
      List.append_assoc, List.singleton_append]

theorem cellsOf_bindLoop : ∀ (l : List (Param × Value)) (n : Nat) (env : Env) (cs : List Nat),
    cellsOf (bindLoop l n env cs).1 = (List.range' n l.length).reverse ++ cellsOf env
  | [], _, _, _ => by simp [bindLoop]
  | (q, _) :: l, n, env, cs => by
    simp only [bindLoop, cellsOf_bindLoop l (n + 1), cellsOf, List.length_cons, List.range'_succ,
      List.reverse_cons, List.append_assoc, List.singleton_append]

theorem real_bindLoop {σ : Store} :
    ∀ (l : List (Param × Value)) (n : Nat) (env : Env) (cs : List Nat) (Γ : Ctx),
      (∀ (j : Nat) (q : Param) (v : Value), l[j]? = some (q, v) →
        σ.cells[n + j]? = some ⟨q.name, some v, true⟩ ∧ VTy p σ v q.ty) →
      Real p C σ Γ env →
      Real p C σ ((l.map fun (q, _) => (q.name, Entry.loc q.ty true)).reverse ++ Γ)
        (bindLoop l n env cs).1
  | [], _, _, _, _, _, h => by simpa [bindLoop] using h
  | (q, v) :: l, n, env, cs, Γ, hl, h => by
    have h0 := hl 0 q v rfl
    have := real_bindLoop l (n + 1) ((q.name, .cell n) :: env) (cs ++ [n])
      ((q.name, .loc q.ty true) :: Γ)
      (fun j q' v' hj => by
        have := hl (j + 1) q' v' (by simpa using hj)
        rw [show n + 1 + j = n + (j + 1) by omega]; exact this)
      ⟨rfl, ⟨_, h0.1, rfl, fun _ => rfl, fun v' hv' => by cases hv'; exact vtyC_of_vty h0.2,
        fun _ _ _ => rfl⟩, h⟩
    simpa [bindLoop, List.reverse_cons, List.append_assoc] using this

theorem capEnv_foldl : ∀ (l : List (CapParam × Nat)) (acc : Env),
    l.foldl (fun e (q, c) => (q.name, Bind.cap c) :: e) acc =
      (l.map fun (q, c) => (q.name, Bind.cap c)).reverse ++ acc
  | [], _ => rfl
  | (q, c) :: l, acc => by
    simp only [List.foldl, capEnv_foldl l, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]

theorem cellsOf_caps : ∀ (l : List (CapParam × Nat)),
    cellsOf (l.map fun (q, c) => (q.name, Bind.cap c)).reverse = []
  | [] => rfl
  | (q, c) :: l => by
    have := cellsOf_caps l
    simp only [List.map_cons, List.reverse_cons]
    generalize (l.map fun (q, c) => (q.name, Bind.cap c)).reverse = r at this
    induction r with
    | nil => rfl
    | cons b r ih =>
      obtain ⟨y, b⟩ := b
      cases b <;> simp_all [cellsOf]

theorem envCaps_append : ∀ (a b : Env), envCaps (a ++ b) = envCaps a ++ envCaps b
  | [], _ => rfl
  | (_, .cap i) :: a, b => by simp [envCaps, envCaps_append a b]
  | (_, .cell _) :: a, b | (_, .selfObj _) :: a, b | (_, .selfInst _) :: a, b => by
    simp [envCaps, envCaps_append a b]

theorem envCaps_bindLoop : ∀ (l : List (Param × Value)) (n : Nat) (env : Env) (cs : List Nat),
    envCaps (bindLoop l n env cs).1 = envCaps env
  | [], _, _, _ => rfl
  | (q, _) :: l, n, env, cs => by simp [bindLoop, envCaps_bindLoop l (n + 1), envCaps]

theorem mem_envCaps_caps {x : Nat} : ∀ (l : List (CapParam × Nat)),
    x ∈ envCaps (l.map fun (q, c) => (q.name, Bind.cap c)).reverse → ∃ q, (q, x) ∈ l
  | [], h => by simp [envCaps] at h
  | (q, c) :: l, h => by
    simp only [List.map_cons, List.reverse_cons, envCaps_append, List.mem_append, envCaps,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | rfl
    · obtain ⟨q', h⟩ := mem_envCaps_caps l h; exact ⟨q', by simp [h]⟩
    · exact ⟨q, by simp⟩

/-- A capability serves every bound its signature satisfies (R-Bound). -/
theorem serves_sat {σ : Store} {s b : Sig} {i : Nat} (h : Serves p C σ s i) (hs : s.sat b = true) :
    Serves p C σ b i := by
  simp only [Sig.sat, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hs
  obtain ⟨heff, hk⟩ := hs
  have hop : ∀ op kb, b.kinds.lookup op = some kb →
      ∃ ks, s.kinds.lookup op = some ks ∧ kindLe kb ks = true := fun op kb hl => by
    have := hk _ (lookup_mem hl)
    simp only at this
    cases hs' : s.kinds.lookup op with
    | none => simp [hs'] at this
    | some ks => exact ⟨ks, rfl, by simpa [hs'] using this⟩
  cases h with
  | root hi hkind he hk0 hle hret =>
    exact .root hi hkind (heff.symm.trans he) hk0 (fun op kb hl => by
      obtain ⟨ks, h1, h2⟩ := hop op kb hl
      exact kindLe_trans h2 (hle op ks h1)) hret
  | user hi hkind hfind hce hceh hcl hcaps he hcls hg hfc hm hl =>
    exact .user hi hkind hfind hce hceh hcl hcaps (heff.symm.trans he) (fun op kb hl => by
      obtain ⟨ks, h1, h2⟩ := hop op kb hl
      obtain ⟨cl, h3, h4⟩ := hcls op ks h1
      exact ⟨cl, h3, kindLe_trans h2 h4⟩) hg hfc hm hl

theorem real_caps {σ : Store} : ∀ (caps : List CapParam) (sigs : List Sig) (ids : List Nat),
    caps.length = sigs.length → caps.length = ids.length →
    (∀ (j : Nat) (sg : Sig) (i : Nat), sigs[j]? = some sg → ids[j]? = some i → Serves p C σ sg i) →
    Real p C σ ((caps.zip sigs).map fun (c, sg) => (c.name, Entry.cap sg))
      ((caps.zip ids).map fun (q, c) => (q.name, Bind.cap c))
  | [], _, _, _, _, _ => by simp [Real]
  | cp :: caps, sg :: sigs, i :: ids, hl1, hl2, h =>
    ⟨rfl, h 0 sg i rfl rfl, real_caps caps sigs ids (by simpa using hl1) (by simpa using hl2)
      fun j sg' i' h1 h2 => h (j + 1) sg' i' (by simpa using h1) (by simpa using h2)⟩
  | _ :: _, [], _, hl, _, _ | _ :: _, _ :: _, [], _, hl, _ => by simp at hl

theorem real_reverse {σ : Store} : ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env → Real p C σ Γ.reverse env.reverse
  | [], [], _ => trivial
  | (x, e) :: Γ, (y, b) :: env, ⟨h1, h2, h3⟩ => by
    simp only [List.reverse_cons]
    exact real_append (real_reverse h3) ⟨h1, h2, trivial⟩
  | [], _ :: _, h | _ :: _, [], h => absurd h id

theorem cellObjs_newCells : ∀ (ps : List Param) (vs : List Value), ps.length = vs.length →
    cellObjs (newCells (ps.zip vs)) = vs.flatMap valObjs
  | [], [], _ => rfl
  | q :: ps, v :: vs, h => by
    simp only [List.zip_cons_cons, newCells, List.map_cons, cellObjs_cons, List.flatMap_cons]
    rw [← cellObjs_newCells ps vs (by simpa using h)]
    rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-! ## Aborts that can happen -/

theorem kindAb_of_le {a b : Kind} (h : kindLe a b = true) (hb : kindAb b = true) :
    kindAb a = true := by
  cases a <;> cases b <;> revert h hb <;> decide

/-- An op an instance runs at an aborting kind is at an aborting kind in every signature it
serves (R-Conform: a stricter kind never aborts where the declared one does not). -/
theorem kindAb_of_serves {σ : Store} {s : Sig} {i : Nat} {op : String} {k : Kind}
    (hs : Serves p C σ s i) (hk : s.kinds.lookup op = some k) (ha : AbAt σ i op) :
    kindAb k = true := by
  obtain ⟨inst, hi, ha⟩ := ha
  cases hs with
  | root h1 h2 _ h4 h5 _ =>
    rw [hi] at h1; cases h1
    rcases ha with ⟨e, he, hr⟩ | ⟨h, ids, cl, he, -⟩
    · rw [h2] at he; cases he
      simp only [rootKind, hr, Option.some.injEq] at h4; subst h4
      exact kindAb_of_le (h5 op k hk) rfl
    · rw [h2] at he; cases he
  | user h1 h2 _ _ _ _ _ _ h9 _ _ _ =>
    rw [hi] at h1; cases h1
    rcases ha with ⟨e, he, -⟩ | ⟨h, ids, cl, he, hcl, hab⟩
    · rw [h2] at he; cases he
    · rw [h2] at he; cases he
      obtain ⟨cl', hcl', hle⟩ := h9 op k hk
      rw [hcl] at hcl'; cases hcl'
      exact kindAb_of_le hle hab

/-- An abort a callee's bound allows and the supplied capability can do is one the caller's
signature for it allows (R-Bound, R-Call). -/
theorem canAb_sat {σ : Store} {s b : Sig} {O : List String} {i : Nat} (hc : CanAb σ b O i)
    (hsat : s.sat b = true) (hs : Serves p C σ s i) : CanAb σ s O i := by
  obtain ⟨op, kb, h1, -, h3, h4⟩ := hc
  simp only [Sig.sat, Bool.and_eq_true, List.all_eq_true] at hsat
  have := hsat.2 _ (lookup_mem h1)
  simp only at this
  cases hs' : s.kinds.lookup op with
  | none => simp [hs'] at this
  | some ks => exact ⟨op, ks, hs', kindAb_of_serves hs hs' h3, h3, h4⟩

/-! ## The capability a name means, in a context and in an environment -/

theorem find_lookup_zip : ∀ (cr : List CapParam) (sr : List Sig) (ir : List Nat) {n : String}
    {s : Sig} {c : Nat}, sr.length = cr.length → ir.length = cr.length →
    Ctx.find ((cr.zip sr).map fun (q, s) => (q.name, Entry.cap s)) n = some (.cap s) →
    lookup ((cr.zip ir).map fun (q, c) => (q.name, Bind.cap c)) n = some (.cap c) →
    ∃ (j : Nat) (q : CapParam), cr[j]? = some q ∧ q.name = n ∧ sr[j]? = some s ∧ ir[j]? = some c
  | [], _, _, _, _, _, _, _, hf, _ => by simp [Ctx.find] at hf
  | q :: cr, s0 :: sr, i0 :: ir, n, s, c, h1, h2, hf, hl => by
    simp only [List.zip_cons_cons, List.map_cons, Ctx.find] at hf
    by_cases hq : q.name = n
    · simp only [hq, beq_self_eq_true, ite_true, Option.some.injEq, Entry.cap.injEq] at hf
      simp only [lookup, List.zip_cons_cons, List.map_cons, List.find?_cons, hq, beq_self_eq_true,
        Option.map_some, Option.some.injEq, Bind.cap.injEq] at hl
      exact ⟨0, q, rfl, hq, by simp [hf], by simp [hl]⟩
    · have hq' : (q.name == n) = false := by simpa using hq
      simp only [hq', Bool.false_eq_true, ite_false] at hf
      have hl' : lookup ((cr.zip ir).map fun (q, c) => (q.name, Bind.cap c)) n = some (.cap c) := by
        simpa [lookup, List.find?_cons, hq] using hl
      obtain ⟨j, q', h3, h4, h5, h6⟩ :=
        find_lookup_zip cr sr ir (by simpa using h1) (by simpa using h2) hf hl'
      exact ⟨j + 1, q', by simpa using h3, h4, by simpa using h5, by simpa using h6⟩
  | _ :: _, [], _, _, _, _, h1, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, _, _, h2, _, _ => by simp at h2

/-- A capability name means, in a parameter list's context and in the environment binding it, the
signature and the instance at the same index (the last parameter of that name). -/
theorem capsCtx_find_lookup {cps : List CapParam} {sigs : List Sig} {ids : List Nat}
    (h1 : sigs.length = cps.length) (h2 : ids.length = cps.length) {n : String} {s : Sig}
    {c : Nat} (hf : Ctx.find (capsCtx cps sigs) n = some (.cap s))
    (hl : lookup ((cps.zip ids).foldl (fun e (q, c) => (q.name, Bind.cap c) :: e) []) n =
      some (.cap c)) :
    ∃ (j : Nat) (q : CapParam), cps[j]? = some q ∧ q.name = n ∧ sigs[j]? = some s ∧
      ids[j]? = some c := by
  rw [capEnv_foldl, List.append_nil, ← List.map_reverse, List.zip_eq_zipWith,
    List.reverse_zipWith (by omega), ← List.zip_eq_zipWith] at hl
  unfold capsCtx at hf
  rw [List.zip_eq_zipWith, List.reverse_zipWith (by omega), ← List.zip_eq_zipWith] at hf
  obtain ⟨j, q, h3, h4, h5, h6⟩ := find_lookup_zip _ _ _ (by simp [h1]) (by simp [h2]) hf hl
  have hj : j < cps.length := by
    have := (List.getElem?_eq_some_iff.mp h3).1; simpa using this
  refine ⟨cps.length - 1 - j, q, ?_, h4, ?_, ?_⟩
  · rw [List.getElem?_reverse' (i := j) (j := cps.length - 1 - j) (by omega)] at h3; exact h3
  · rw [List.getElem?_reverse' (i := j) (j := cps.length - 1 - j) (by omega)] at h5; exact h5
  · rw [List.getElem?_reverse' (i := j) (j := cps.length - 1 - j) (by omega)] at h6; exact h6

/-- `Ctx.find` past a prefix of locals and `self`. -/
theorem find_append_cap {P Q : Ctx} {n : String} {s : Sig}
    (hP : ∀ x ∈ P, x.2 = .other ∨ ∃ t o, x.2 = .loc t o)
    (h : Ctx.find (P ++ Q) n = some (.cap s)) : Ctx.find Q n = some (.cap s) := by
  induction P with
  | nil => simpa using h
  | cons x P ih =>
    obtain ⟨y, e⟩ := x
    simp only [List.cons_append, Ctx.find] at h
    split at h
    · cases h
      rcases hP _ (List.mem_cons_self ..) with h' | ⟨t, o, h'⟩ <;> cases h'
    · exact ih (fun x hx => hP x (List.mem_cons_of_mem _ hx)) h

end KW.Soundness
