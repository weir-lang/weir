/-
Weir's write `x = v` to a local (S1a; `Check.chkKind`'s `.assign … (.var x)` arm, after the
value): what the run does on the states the refinement relates. `writeEndsLoans` renews the loans
in force (S1b: `&x` takes one), pushing their dead generations and renaming them in the origins
(`RenewSt`); `retireVariants` renames the written local's variant node to its `replaced` node (S2,
also `RenewSt`). Then the state the write leaves (`asgGen`: a moved non-copy local first gets a
fresh generation; `asgW`: it owns the value and holds its origins), what both keep (`Ctl`, `WInv`,
`Keep`, `FrLive`), and `Corr` across the write (`corr_asg`: the written local owned, every other
bound local's φ origins kept, check₂'s entry an owned local or a borrow taking the value's origins,
`setOs`).
-/
module

public import KW.Refine.SimConsume
public import KW.Refine.SimSeqComp

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding Local LKind Flow CTy)

/-! ## Flow lemmas -/

@[simp] theorem Flow.get_renameOrigin (id g j : Nat) (f : Flow) :
    (Check.renameOrigin id g f).get j = f.get j := rfl
@[simp] theorem Flow.owned_renameOrigin (id g : Nat) (f : Flow) :
    (Check.renameOrigin id g f).owned = f.owned := rfl
@[simp] theorem Flow.dead_renameOrigin (id g : Nat) (f : Flow) :
    (Check.renameOrigin id g f).dead = f.dead := rfl

/-- Renaming a node keeps every other origin. -/
theorem Flow.orig_renameOrigin_mem {id g j y : Nat} {f : Flow} (h : y ∈ f.orig j) (hy : y ≠ id) :
    y ∈ (Check.renameOrigin id g f).orig j := by
  unfold Check.renameOrigin Flow.orig at *
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map] at *
  cases hj : f.origins[j]? with
  | none => simp [hj] at h
  | some os =>
    simp only [hj, Option.getD_some, Option.map_some] at h ⊢
    split
    · simp [Check.uniq, List.mem_eraseDups]; exact Or.inl ⟨h, hy⟩
    · exact h

@[simp] theorem Flow.get_recordStores (f : Flow) (h : Nat) (os : List Nat) (l : Nat) (r : Bool)
    (j : Nat) : (f.recordStores h os l r).get j = f.get j := rfl
@[simp] theorem Flow.orig_recordStores (f : Flow) (h : Nat) (os : List Nat) (l : Nat) (r : Bool)
    (j : Nat) : (f.recordStores h os l r).orig j = f.orig j := rfl
@[simp] theorem Flow.dead_recordStores (f : Flow) (h : Nat) (os : List Nat) (l : Nat) (r : Bool) :
    (f.recordStores h os l r).dead = f.dead := rfl

/-! ## `hold` and `release` -/

/-- The state after `hold` of a non-plain operand. -/
def call_holdSt (s : St) (t : CTy) (os : List Nat) (line : Nat) : St :=
  { s with
    ctx := { s.ctx with
      locals := s.ctx.locals.push ⟨"pending", .pending, t, s.ctx.level, line⟩,
      pending := s.ctx.locals.size :: s.ctx.pending },
    flow := (s.flow.set s.ctx.locals.size true).setOrig s.ctx.locals.size os }

theorem call_run_hold (t : CTy) (os : List Nat) (line : Nat) (s : St) :
    (Check.hold t os line).run s = ((), if t.plain then s else call_holdSt s t os line) := by
  cases h : t.plain
  · simp [Check.hold, h, Check.newLocal, Check.getCtx, Check.modifyCtx, Check.modifyFlow, call_holdSt]
    rfl
  · simp [Check.hold, h]
    rfl

/-- `release`'s loop: each operand's pending local is unowned and holds nothing more. -/
def call_unown (xs : List Nat) (f : Flow) : Flow :=
  xs.foldl (fun f id => (f.set id false).setOrig id []) f

theorem call_run_unown : ∀ (xs : List Nat) (s : St),
    (forIn xs PUnit.unit fun id (_ : PUnit) => do
      Check.setOwned id false
      Check.modifyFlow (·.setOrig id [])
      pure (ForInStep.yield PUnit.unit) : Check.M PUnit).run s =
      (PUnit.unit, { s with flow := call_unown xs s.flow })
  | [], s => rfl
  | x :: xs, s => by
    rw [List.forIn_cons]
    have := call_run_unown xs { s with flow := (s.flow.set x false).setOrig x [] }
    simp only [StateT.run] at this ⊢
    simp only [bind, StateT.bind, Check.setOwned, Check.modifyFlow, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure] at this ⊢
    simpa [call_unown] using this

theorem call_run_release (mark : Nat) (s : St) :
    (Check.release mark).run s = ((), { s with
      flow := call_unown (s.ctx.pending.take (s.ctx.pending.length - mark)) s.flow,
      ctx := { s.ctx with pending := s.ctx.pending.drop (s.ctx.pending.length - mark) } }) := by
  have := call_run_unown (s.ctx.pending.take (s.ctx.pending.length - mark)) s
  simp only [StateT.run] at this ⊢
  simp only [Check.release, Check.getCtx, Check.modifyCtx, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet] at this ⊢
  rw [this]

theorem call_unown_get : ∀ (xs : List Nat) (f : Flow) (j : Nat),
    (call_unown xs f).get j = if j ∈ xs then false else f.get j
  | [], f, j => by simp [call_unown]
  | x :: xs, f, j => by
    simp only [call_unown, List.foldl_cons] at *
    rw [show List.foldl (fun f id => (f.set id false).setOrig id []) ((f.set x false).setOrig x []) xs =
      call_unown xs ((f.set x false).setOrig x []) from rfl, call_unown_get xs, Flow.get_setOrig,
      Flow.get_set]
    by_cases h1 : j ∈ xs <;> by_cases h2 : j = x <;> simp [h1, h2]

theorem call_unown_dead : ∀ (xs : List Nat) (f : Flow), (call_unown xs f).dead = f.dead
  | [], _f => rfl
  | x :: xs, f => call_unown_dead xs ((f.set x false).setOrig x [])

/-- The operands `release` takes hold nothing more; every other local keeps its origins. -/
theorem call_unown_orig : ∀ (xs : List Nat) (f : Flow) (j : Nat),
    (call_unown xs f).orig j = if j ∈ xs then [] else f.orig j
  | [], _, _ => by simp [call_unown]
  | x :: xs, f, j => by
    rw [show call_unown (x :: xs) f = call_unown xs ((f.set x false).setOrig x []) from rfl,
      call_unown_orig xs, Flow.orig_setOrig, Flow.orig_set]
    by_cases h1 : j ∈ xs <;> by_cases h2 : j = x <;> simp [h1, h2]

/-- A local `release` does not take keeps its origins. -/
theorem call_unown_orig_of {xs : List Nat} {j : Nat} (h : j ∉ xs) (f : Flow) :
    (call_unown xs f).orig j = f.orig j := by
  rw [call_unown_orig, ite_eq_right_iff.mpr fun h' => absurd h' h]

theorem call_unown_size {n : Nat} : ∀ (xs : List Nat) (f : Flow), (∀ id ∈ xs, id < n) →
    f.owned.size ≤ n → (call_unown xs f).owned.size ≤ n
  | [], f, _, h => h
  | x :: xs, f, hx, h => call_unown_size xs ((f.set x false).setOrig x [])
      (fun id hi => hx id (by simp [hi])) (setAt_size_le _ _ _ _ _ h (hx x (by simp)))

/-! ## The write -/

/-- Weir's `.assign l (.var x) rhs` after its value `i` (`Check.chkKind`'s `.assign` arm, and its
`return`), program `p`: the write ends loans with the value held (`storeEndsLoans`, decision
10791), which is stored with the origins it is left holding. -/
def asgTail (p : Program) (l : Nat) (x : String) (rhs : Expr) (i : Check.Info) :
    Check.M Check.Info := do
  let os ← Check.storeEndsLoans (.var x) i l
  let i := { i with origins := os }
  match ← Check.lookupLocal x with
  | none => Check.err "W-Name" l
  | some id =>
    let loc ← Check.local_ id
    Check.expectTy loc.ty i.ty rhs.line
    let own ← Check.owned id
    if own && Check.mustDestroy p loc.ty then Check.err "W-ExplicitDrop" l
    Check.asgRelease p own loc.ty (.var x) (some id) l
    if !own && loc.kind == .var && !Check.isCopy p loc.ty then
      let g ← Check.newLocal ⟨loc.name, .generation, .unit, loc.level, loc.decl⟩ false []
      Check.modifyFlow (Check.renameOrigin id g)
    if Check.holdsVariant p loc.ty then Check.retireVariants [id]
    Check.setOwned id true
    Check.modifyFlow fun f =>
      ((f.recordStores id i.origins l true).setOrig id i.origins).setOwner id i.owner
  return { ty := .unit, eff := i.eff }

/-- `chkKind`'s write to a local: the value, then `asgTail`. -/
theorem chkKind_assign_var (n l : Nat) (x : String) (rhs : Expr) :
    Check.chkKind (n + 1) (.assign l (.var x) rhs) =
      (Check.prog >>= fun p => Check.withLater [x] (Check.chkExpr n rhs) >>= asgTail p l x rhs) := by
  simp only [Check.chkKind, Check.placeHasGen, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]
  rfl

theorem fr_asgTail (p : Program) (l : Nat) (x : String) (rhs : Expr) (i : Check.Info) :
    Fr (asgTail p l x rhs i) := by
  unfold asgTail; fr_tac
fr_register fr_asgTail

/-- Weir's step before the write `x = v` to local `id`: a moved non-copy local first gets a fresh
generation (what borrowed the old value holds it). -/
def asgGen (p : Program) (s : St) (id : Nat) : St :=
  let loc := s.ctx.locals.getD id default
  if !s.flow.get id && loc.kind == .var && !Check.isCopy p loc.ty then
    { s with ctx := { s.ctx with
               locals := s.ctx.locals.push ⟨loc.name, .generation, .unit, loc.level, loc.decl⟩ },
             flow := Check.renameOrigin id s.ctx.locals.size
               ((s.flow.set s.ctx.locals.size false).setOrig s.ctx.locals.size []) }
  else s

/-- The write `x = v` to local `id` after the value `i`: it owns the value and holds its origins. -/
def asgW (s : St) (id l : Nat) (i : Check.Info) : St :=
  let f1 := ((s.flow.set id true).recordStores id i.origins l true).setOrig id i.origins
  { s with flow := f1.setOwner id i.owner }

theorem asg_qs_newLocal {s : St} {l : Local} {own : Bool} {os : List Nat}
    {P : Nat → St → Prop} (h : P s.ctx.locals.size ({ s with ctx := { s.ctx with locals := s.ctx.locals.push l }, flow := (s.flow.set s.ctx.locals.size own).setOrig s.ctx.locals.size os } : St)) :
    QS (Check.newLocal l own os) s P := fun _ => h

theorem asg_lookup_mem {t v : Nat} : ∀ {l : List (Nat × Nat)}, l.lookup t = some v → (t, v) ∈ l
  | [], h => by simp at h
  | (a, b) :: l, h => by
    unfold List.lookup at h
    split at h
    · rename_i hta; cases h; simp at hta; subst hta; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (asg_lookup_mem h)

/-! ## Loans a write renews (S1b) -/

/-- What `writeEndsLoans (.var x)` leaves (S1b: `&x` always takes a loan, so loans are in force):
each held loan it ends is renamed in every origin list to its dead generation, a fresh local
(`renewLoan`), and the line of that end recorded (`loanEnds`, decision 7207); and what a write's
`retireVariants` leaves (S2): each variant node of a target is renamed to its `replaced` node, a
fresh local recorded in `replaced`. Only the locals, the loan generations and ends, the replaced
nodes and the flow change. -/
structure RenewSt (s s' : St) : Prop where
  st : ∃ L G E R f, s' = { s with ctx := { s.ctx with locals := L, loanGens := G, loanEnds := E, replaced := R }, flow := f }
  ext : LocExt s s'
  gens : ∃ new, s'.ctx.loanGens = s.ctx.loanGens ++ new ∧ ∀ q ∈ new, s.ctx.locals.size ≤ q.2 ∧
    q.2 < s'.ctx.locals.size ∧ (s'.ctx.locals.getD q.2 default).kind = .generation
  own : ∀ j < s.ctx.locals.size, s'.flow.get j = s.flow.get j
  orig : ∀ j y, j < s.ctx.locals.size → y < s.ctx.locals.size → y ∈ s.flow.orig j →
    (s.ctx.locals.getD y default).kind ≠ .loan ∧ (s.ctx.locals.getD y default).kind ≠ .variant →
    y ∈ s'.flow.orig j
  dead : s'.flow.dead = s.flow.dead
  sz : s.flow.owned.size ≤ s.ctx.locals.size → s'.flow.owned.size ≤ s'.ctx.locals.size
  /-- Every local the renewal makes is unowned (`WInv0.genU`, decision 6813). -/
  fresh : ∀ j, s.ctx.locals.size ≤ j → j < s'.ctx.locals.size → s'.flow.get j = false

theorem RenewSt.refl (s : St) : RenewSt s s :=
  ⟨⟨_, _, _, _, _, rfl⟩, LocExt.refl s, ⟨[], by simp, by simp⟩, fun _ _ => rfl, fun _ _ _ _ h _ => h, rfl,
    id, fun _ h1 h2 => absurd h2 (by omega)⟩

theorem RenewSt.trans {a b c : St} (h1 : RenewSt a b) (h2 : RenewSt b c) : RenewSt a c := by
  obtain ⟨L1, G1, E1, R1, f1, e1⟩ := h1.st
  obtain ⟨L2, G2, E2, R2, f2, e2⟩ := h2.st
  obtain ⟨n1, g1, k1⟩ := h1.gens
  obtain ⟨n2, g2, k2⟩ := h2.gens
  have hs := h1.ext.size
  refine ⟨⟨L2, G2, E2, R2, f2, by rw [e2, e1]⟩, h1.ext.trans h2.ext, ⟨n1 ++ n2, by rw [g2, g1, List.append_assoc],
    fun q hq => ?_⟩, fun j hj => (h2.own j (Nat.lt_of_lt_of_le hj hs)).trans (h1.own j hj),
    fun j y hj hy ho hk => h2.orig j y (Nat.lt_of_lt_of_le hj hs) (Nat.lt_of_lt_of_le hy hs)
      (h1.orig j y hj hy ho hk) (by rw [h1.ext.getD hy]; exact hk),
    h2.dead.trans h1.dead, fun h => h2.sz (h1.sz h), fun j hj hj' => ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨k1a, k1b, k1c⟩ := k1 q hq
      exact ⟨k1a, Nat.lt_of_lt_of_le k1b h2.ext.size, by rw [h2.ext.getD k1b]; exact k1c⟩
    · obtain ⟨k2a, k2b, k2c⟩ := k2 q hq
      exact ⟨Nat.le_trans hs k2a, k2b, k2c⟩
  · by_cases hb : j < b.ctx.locals.size
    · rw [h2.own j hb]; exact h1.fresh j hj hb
    · exact h2.fresh j (by omega) hj'

/-- Renaming a loan or variant node `l` keeps every other origin. -/
theorem RenewSt.rename {s s1 : St} {l g : Nat} (h : RenewSt s s1)
    (hl : (s.ctx.locals.getD l default).kind = .loan ∨ (s.ctx.locals.getD l default).kind = .variant) :
    RenewSt s { s1 with flow := Check.renameOrigin l g s1.flow } := by
  obtain ⟨L, G, E, R, f, e⟩ := h.st
  refine ⟨⟨L, G, E, R, Check.renameOrigin l g s1.flow, by rw [e]⟩, ⟨h.ext.1, h.ext.2⟩, h.gens, fun j hj => h.own j hj,
    fun j y hj hy ho hk => Flow.orig_renameOrigin_mem (h.orig j y hj hy ho hk) ?_, h.dead, h.sz,
    fun j a b => h.fresh j a b⟩
  rintro rfl; rcases hl with hl | hl
  · exact hk.1 hl
  · exact hk.2 hl

/-- Recording an end of loan `l` at `line` (`loanEnds`, decision 7207) changes nothing a renewal
reads. -/
theorem RenewSt.endAt {s s1 : St} (h : RenewSt s s1) (l line : Nat) :
    RenewSt s { s1 with ctx := { s1.ctx with loanEnds := (l, line) :: s1.ctx.loanEnds } } := by
  obtain ⟨L, G, E, R, f, e⟩ := h.st
  exact ⟨⟨L, G, (l, line) :: s1.ctx.loanEnds, R, f, by rw [e]⟩, ⟨h.ext.1, h.ext.2⟩, h.gens, h.own,
    h.orig, h.dead, h.sz, h.fresh⟩

/-- `renewLoan`'s fresh generation `lc` for loan `l`, before the renaming. -/
def renewGen (s1 : St) (l : Nat) (lc : Local) : St :=
  { s1 with
    ctx := { s1.ctx with locals := s1.ctx.locals.push lc, loanGens := s1.ctx.loanGens ++ [(l, s1.ctx.locals.size)] }
    flow := (s1.flow.set s1.ctx.locals.size false).setOrig s1.ctx.locals.size [] }

/-- A fresh generation for loan `l`, a `.generation` local. -/
theorem RenewSt.push {s s1 : St} {l : Nat} {lc : Local} (h : RenewSt s s1)
    (hk : lc.kind = .generation) : RenewSt s (renewGen s1 l lc) := by
  obtain ⟨L, G, E, R, f, e⟩ := h.st
  obtain ⟨n, hn, hk'⟩ := h.gens
  have hx : LocExt s1 (renewGen s1 l lc) := LocExt.push rfl
  have hs := h.ext.size
  refine ⟨⟨s1.ctx.locals.push lc, s1.ctx.loanGens ++ [(l, s1.ctx.locals.size)], s1.ctx.loanEnds,
      s1.ctx.replaced, _, by
      unfold renewGen; rw [e]⟩,
    h.ext.trans (LocExt.push rfl), ⟨n ++ [(l, s1.ctx.locals.size)], by
      show s1.ctx.loanGens ++ _ = _; rw [hn, List.append_assoc], fun q hq => ?_⟩,
    fun j hj => ?_, fun j y hj hy ho hk => ?_, h.dead, fun hz => ?_, fun j hj hj' => ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨ka, kb, kc⟩ := hk' q hq
      exact ⟨ka, Nat.lt_of_lt_of_le kb hx.size, by rw [hx.getD kb]; exact kc⟩
    · simp at hq; subst hq
      refine ⟨hs, by simp [renewGen], ?_⟩
      simp [renewGen, hk]
  · show ((s1.flow.set s1.ctx.locals.size false).setOrig s1.ctx.locals.size []).get j = _
    rw [Flow.get_setOrig, Flow.get_set, ite_eq_right (by omega)]; exact h.own j hj
  · show y ∈ ((s1.flow.set s1.ctx.locals.size false).setOrig s1.ctx.locals.size []).orig j
    rw [Flow.orig_setOrig, ite_eq_right (by omega), Flow.orig_set]; exact h.orig j y hj hy ho hk
  · show (Check.setAt s1.flow.owned s1.ctx.locals.size false false).size ≤ (s1.ctx.locals.push lc).size
    rw [Array.size_push]
    exact setAt_size_le _ _ _ _ _ (Nat.le_succ_of_le (h.sz hz)) (Nat.lt_succ_self _)
  · show ((s1.flow.set s1.ctx.locals.size false).setOrig s1.ctx.locals.size []).get j = false
    rw [Flow.get_setOrig, Flow.get_set]
    by_cases e : j = s1.ctx.locals.size
    · rw [ite_eq_left e]
    · rw [ite_eq_right e]
      have : j < s1.ctx.locals.size + 1 := by simpa [renewGen] using hj'
      exact h.fresh j hj (by omega)

theorem qs_renewLoan {s s1 : St} {l n : Nat} (h : RenewSt s s1)
    (hl : (s.ctx.locals.getD l default).kind = .loan) :
    QS (Check.renewLoan l n) s1 fun _ s2 => RenewSt s s2 := by
  unfold Check.renewLoan
  qs_bindc; apply qs_getCtx; intro _ _
  split
  · qs_bindc; apply qs_pure; intro _ _
    qs_bindc; apply qs_modifyCtx; intro _ _
    apply qs_modifyFlow
    exact (h.endAt l n).rename (.inl hl)
  · qs_bindc; apply qs_local; intro _ _
    qs_bindc; apply asg_qs_newLocal; intro _ _
    qs_bindc; apply qs_modifyCtx; intro _ _
    qs_bindc; apply qs_pure; intro _ _
    qs_bindc; apply qs_modifyCtx; intro _ _
    apply qs_modifyFlow
    exact ((h.push (lc := ⟨(s1.ctx.locals.getD l default).name, .generation, .unit, (s1.ctx.locals.getD l default).level, (s1.ctx.locals.getD l default).decl⟩) rfl).endAt l n).rename
      (g := s1.ctx.locals.size) (.inl hl)

theorem qs_forIn_renew {γ : Type} {xs : List γ} {f : γ → PUnit → Check.M (ForInStep PUnit)}
    (R : St → Prop) (hfr : ∀ a b, Fr (f a b))
    (hf : ∀ a ∈ xs, ∀ s1, R s1 → QS (f a ⟨⟩) s1 fun _ s2 => R s2) :
    ∀ s, R s → QS (forIn xs ⟨⟩ f) s fun _ s' => R s' := by
  induction xs with
  | nil => intro s hs; exact qs_pure hs
  | cons a xs ih =>
    intro s hs
    rw [List.forIn_cons]
    refine qs_bind' (hfr a ⟨⟩) (fun r => ?_) (qs_mono (hf a List.mem_cons_self s hs)
      fun r s1 h1 _ _ => ?_)
    · cases r with
      | done => exact fr_pure _
      | yield => exact fr_forIn hfr
    · cases r with
      | done => exact qs_pure h1
      | yield b => cases b; exact ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)) s1 h1

theorem qs_writeEndsLoans_renew {q : Place} {n : Nat} {s : St}
    (hk : ∀ q ∈ s.ctx.loans, (s.ctx.locals.getD q.1 default).kind = .loan) :
    QS (Check.writeEndsLoans q n) s fun _ s' => RenewSt s s' := by
  unfold Check.writeEndsLoans
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_getFlow; intro _ _
  split
  · unfold Check.endLoans
    qs_bindc; apply qs_getCtx; intro _ _
    qs_bindc; apply qs_getFlow; intro _ _
    refine qs_bind' (by fr_tac) (fun _ => fr_pure _) (qs_mono (qs_forIn_renew (RenewSt s)
      (fun _ _ => by fr_tac) ?_ s (RenewSt.refl s)) fun _ s2 h2 _ _ => qs_pure h2)
    rintro ⟨l, loan⟩ hmem s1 h1
    dsimp only
    split
    · exact qs_pure h1
    · qs_bindc; apply qs_getFlow; intro _ _
      split
      · exact qs_pure h1
      · exact qs_bind' (fr_renewLoan l _) (fun _ => fr_pure _)
          (qs_mono (qs_renewLoan h1 (hk _ hmem)) fun _ s2 h2 _ _ => qs_pure h2)
  · exact qs_pure (RenewSt.refl s)

/-- `endLoans` renews loans only (`qs_writeEndsLoans_renew`'s loop). -/
theorem qs_endLoans_renew {lp : Check.LoanPlace} {keep : List Nat} {n : Nat} {s : St}
    (hk : ∀ q ∈ s.ctx.loans, (s.ctx.locals.getD q.1 default).kind = .loan) :
    QS (Check.endLoans lp keep n) s fun _ s' => RenewSt s s' := by
  unfold Check.endLoans
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_getFlow; intro _ _
  refine qs_bind' (by fr_tac) (fun _ => fr_pure _) (qs_mono (qs_forIn_renew (RenewSt s)
    (fun _ _ => by fr_tac) ?_ s (RenewSt.refl s)) fun _ s2 h2 _ _ => qs_pure h2)
  rintro ⟨l, loan⟩ hmem s1 h1
  dsimp only
  split
  · exact qs_pure h1
  · qs_bindc; apply qs_getFlow; intro _ _
    split
    · exact qs_pure h1
    · exact qs_bind' (fr_renewLoan l _) (fun _ => fr_pure _)
        (qs_mono (qs_renewLoan h1 (hk _ hmem)) fun _ s2 h2 _ _ => qs_pure h2)

/-! ## The write with its value held (decision 10791) -/

/-- Of the origins `os` a stored value held, what `os'` keeps: every node a renewal keeps
(`RenewSt.orig`), so all but loan and variant nodes. -/
def OsKeep (s : St) (os os' : List Nat) : Prop :=
  ∀ y ∈ os, y < s.ctx.locals.size → (s.ctx.locals.getD y default).kind ≠ .loan ∧
    (s.ctx.locals.getD y default).kind ≠ .variant → y ∈ os'

theorem qs_hold_st {t : CTy} {os : List Nat} {line : Nat} {s : St} (ht : t.plain = false) :
    QS (Check.hold t os line) s fun _ s' => s' = call_holdSt s t os line := by
  intro _
  rw [call_run_hold]
  simp [ht]

theorem qs_release_st {mark : Nat} {s : St} :
    QS (Check.release mark) s fun _ s' => s' = { s with
      flow := call_unown (s.ctx.pending.take (s.ctx.pending.length - mark)) s.flow,
      ctx := { s.ctx with pending := s.ctx.pending.drop (s.ctx.pending.length - mark) } } := by
  intro _
  rw [call_run_release]

/-- The state `release` leaves of a renewal `s1` of `call_holdSt s …`: its pending local taken. -/
def unholdSt (s s1 : St) : St :=
  { s1 with
    flow := call_unown (List.cons s.ctx.locals.size List.nil) s1.flow,
    ctx := { s1.ctx with pending := s.ctx.pending } }

/-- A renewal of the state `hold` left, its pending local released, renews the state before. -/
theorem RenewSt.unhold {s s1 : St} {t : CTy} {os : List Nat} {n : Nat}
    (hr : RenewSt (call_holdSt s t os n) s1) : RenewSt s (unholdSt s s1) := by
  have hP : ∀ j, j < s.ctx.locals.size → j ≠ s.ctx.locals.size := fun j h e => by omega
  have hhs : (call_holdSt s t os n).ctx.locals.size = s.ctx.locals.size + 1 := by
    simp [call_holdSt]
  have hx : LocExt s (call_holdSt s t os n) := LocExt.push rfl
  have hgetH : ∀ j, j ≠ s.ctx.locals.size → (call_holdSt s t os n).flow.get j = s.flow.get j :=
    fun j hj => by
      show ((s.flow.set s.ctx.locals.size true).setOrig s.ctx.locals.size os).get j = _
      rw [Flow.get_setOrig, Flow.get_set, ite_eq_right hj]
  have horigH : ∀ j, j ≠ s.ctx.locals.size → (call_holdSt s t os n).flow.orig j = s.flow.orig j :=
    fun j hj => by
      show ((s.flow.set s.ctx.locals.size true).setOrig s.ctx.locals.size os).orig j = _
      rw [Flow.orig_setOrig, ite_eq_right hj, Flow.orig_set]
  have hnot : ∀ j, j ≠ s.ctx.locals.size → j ∉ List.cons s.ctx.locals.size List.nil :=
    fun j hj h => by
    simp at h; exact hj h
  refine ⟨?_, ?_, ?_, fun j hj => ?_, fun j y hj hy hm hk => ?_, ?_, fun _ => ?_, fun j hj hj' => ?_⟩
  · obtain ⟨L, G, E, R, f, rfl⟩ := hr.st
    exact ⟨L, G, E, R, _, rfl⟩
  · have h := hx.trans hr.ext
    exact ⟨h.size, h.same⟩
  · obtain ⟨new, hG, hnew⟩ := hr.gens
    refine ⟨new, hG, fun q hq => ?_⟩
    obtain ⟨a, b, c⟩ := hnew q hq
    exact ⟨by rw [hhs] at a; omega, b, c⟩
  · show (call_unown (List.cons s.ctx.locals.size List.nil) s1.flow).get j = _
    rw [call_unown_get, ite_eq_right (hnot j (hP j hj)), hr.own j (by rw [hhs]; omega),
      hgetH j (hP j hj)]
  · show y ∈ (call_unown (List.cons s.ctx.locals.size List.nil) s1.flow).orig j
    rw [call_unown_orig_of (hnot j (hP j hj))]
    exact hr.orig j y (by rw [hhs]; omega) (by rw [hhs]; omega)
      (by rw [horigH j (hP j hj)]; exact hm) (by rw [hx.getD hy]; exact hk)
  · show (call_unown (List.cons s.ctx.locals.size List.nil) s1.flow).dead = s.flow.dead
    exact (call_unown_dead _ _).trans hr.dead
  · show (call_unown (List.cons s.ctx.locals.size List.nil) s1.flow).owned.size ≤
      s1.ctx.locals.size
    refine call_unown_size _ _ (fun id hi => ?_) (hr.sz ?_)
    · simp at hi; have := hr.ext.size; rw [hhs] at this; omega
    · show (Check.setAt s.flow.owned s.ctx.locals.size true false).size ≤
        (s.ctx.locals.push _).size
      rw [Array.size_push]
      exact setAt_size_le _ _ _ _ _ (Nat.le_succ_of_le ‹_›) (Nat.lt_succ_self _)
  · show (call_unown (List.cons s.ctx.locals.size List.nil) s1.flow).get j = false
    rw [call_unown_get]
    split
    · rfl
    · rename_i hn
      have hjn : j ≠ s.ctx.locals.size := fun e => hn (by simp [e])
      exact hr.fresh j (by rw [hhs]; omega) hj'

/-- The write `storeEndsLoans` makes, with the stored value `i` held across it, renews the state
and leaves the value holding every origin a renewal keeps. -/
theorem qs_storeEndsLoans_renew {q : Place} {i : Check.Info} {n : Nat} {s : St}
    (hk : ∀ q ∈ s.ctx.loans, (s.ctx.locals.getD q.1 default).kind = .loan) :
    QS (Check.storeEndsLoans q i n) s fun os s' => RenewSt s s' ∧ OsKeep s i.origins os := by
  unfold Check.storeEndsLoans
  split
  · exact qs_bind' (fr_writeEndsLoans _ _) (fun _ => fr_pure _)
      (qs_mono (qs_writeEndsLoans_renew hk) fun _ s1 hr _ _ =>
        qs_pure ⟨hr, fun y hy _ _ => hy⟩)
  rename_i hpl
  have ht : i.ty.plain = false := by simpa using hpl
  qs_bindc; apply qs_getCtx; intro _ _
  dsimp only
  refine qs_bind' (fr_hold _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_hold_st ht) fun _ sh hsh _ _ => ?_)
  subst hsh
  refine qs_bind' (fr_writeEndsLoans _ _) (fun _ => by fr_tac)
    (qs_mono (qs_writeEndsLoans_renew (loanK_ext hk (LocExt.push rfl) rfl)) fun _ s1 hr _ _ => ?_)
  have hp1 : s1.ctx.pending = s.ctx.locals.size :: s.ctx.pending := by
    obtain ⟨L, G, E, R, f, rfl⟩ := hr.st
    rfl
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_getFlow; intro _ _
  refine qs_bind' (fr_release _) (fun _ => fr_pure _)
    (qs_mono qs_release_st fun _ s2 hs2 _ _ => qs_pure ⟨?_, ?_⟩)
  · subst hs2
    rw [hp1]
    simp only [List.length_cons, Nat.add_sub_cancel_left, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero]
    exact RenewSt.unhold hr
  · rw [hp1]
    intro y hy hlt hkd
    exact hr.orig _ y (by simp only [call_holdSt, Array.size_push]; omega)
      (by simp only [call_holdSt, Array.size_push]; omega)
      (by
        show y ∈ ((s.flow.set s.ctx.locals.size true).setOrig s.ctx.locals.size i.origins).orig
          s.ctx.locals.size
        rw [Flow.orig_setOrig, ite_eq_left rfl]; exact hy)
      (by rw [(LocExt.push rfl : LocExt s (call_holdSt s i.ty i.origins n)).getD hlt]; exact hkd)

/-- `replacedNode`'s fresh `replaced` node `lc` for variant node `v`. -/
def repGen (s1 : St) (v : Nat) (lc : Local) : St :=
  { s1 with
    ctx := { s1.ctx with locals := s1.ctx.locals.push lc, replaced := s1.ctx.replaced ++ [(v, s1.ctx.locals.size)] }
    flow := (s1.flow.set s1.ctx.locals.size false).setOrig s1.ctx.locals.size [] }

/-- A fresh `replaced` node. -/
theorem RenewSt.pushRep {s s1 : St} {v : Nat} {lc : Local} (h : RenewSt s s1) :
    RenewSt s (repGen s1 v lc) := by
  obtain ⟨L, G, E, R, f, e⟩ := h.st
  have hs := h.ext.size
  have hx : LocExt s1 (repGen s1 v lc) := LocExt.push rfl
  obtain ⟨n, hn, hk'⟩ := h.gens
  refine ⟨⟨s1.ctx.locals.push lc, s1.ctx.loanGens, s1.ctx.loanEnds, s1.ctx.replaced ++ [(v, s1.ctx.locals.size)], _, by
      unfold repGen; rw [e]⟩,
    h.ext.trans (LocExt.push rfl), ⟨n, hn, fun q hq => ?_⟩, fun j hj => ?_, fun j y hj hy ho hk => ?_,
    h.dead, fun hz => ?_, fun j hj hj' => ?_⟩
  · obtain ⟨ka, kb, kc⟩ := hk' q hq
    exact ⟨ka, Nat.lt_of_lt_of_le kb hx.size, by rw [hx.getD kb]; exact kc⟩
  · show ((s1.flow.set s1.ctx.locals.size false).setOrig s1.ctx.locals.size []).get j = _
    rw [Flow.get_setOrig, Flow.get_set, ite_eq_right (by omega)]; exact h.own j hj
  · show y ∈ ((s1.flow.set s1.ctx.locals.size false).setOrig s1.ctx.locals.size []).orig j
    rw [Flow.orig_setOrig, ite_eq_right (by omega), Flow.orig_set]; exact h.orig j y hj hy ho hk
  · show (Check.setAt s1.flow.owned s1.ctx.locals.size false false).size ≤ (s1.ctx.locals.push lc).size
    rw [Array.size_push]
    exact setAt_size_le _ _ _ _ _ (Nat.le_succ_of_le (h.sz hz)) (Nat.lt_succ_self _)
  · show ((s1.flow.set s1.ctx.locals.size false).setOrig s1.ctx.locals.size []).get j = false
    rw [Flow.get_setOrig, Flow.get_set]
    by_cases e : j = s1.ctx.locals.size
    · rw [ite_eq_left e]
    · rw [ite_eq_right e]
      have : j < s1.ctx.locals.size + 1 := by simpa [repGen] using hj'
      exact h.fresh j hj (by omega)

theorem qs_replacedNode {s s1 : St} {v : Nat} (h : RenewSt s s1) :
    QS (Check.replacedNode v) s1 fun _ s2 => RenewSt s s2 := by
  unfold Check.replacedNode
  qs_bindc; apply qs_getCtx; intro _ _
  split
  · exact qs_pure h
  · qs_bindc; apply qs_local; intro _ _
    qs_bindc; apply asg_qs_newLocal; intro _ _
    qs_bindc; apply qs_modifyCtx; intro _ _
    exact qs_pure h.pushRep

/-- A write's `retireVariants` with no footprint in force (`MutFree`): each target's variant node,
a variant-kind local (`WInv0.varK`), is renamed to its `replaced` node (S2). -/
theorem qs_retireVariants_renew {ts : List Nat} {s : St} (hf : s.ctx.foots = [])
    (hv : ∀ q ∈ s.ctx.variants, (s.ctx.locals.getD q.2 default).kind = .variant ∧
      q.2 < s.ctx.locals.size) :
    QS (Check.retireVariants ts) s fun _ s' => RenewSt s s' := by
  unfold Check.retireVariants Check.noteShapeWrite
  qs_bindc
  qs_bindc; apply qs_getCtx; intro _ _
  simp only [hf, List.isEmpty_nil, ite_true]
  apply qs_pure; intro _ _
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_forIn_renew (RenewSt s)
    (fun _ _ => by fr_tac) ?_ s (RenewSt.refl s)) fun _ s2 h2 _ _ => qs_pure h2)
  intro t _ s1 h1
  have hvar : s1.ctx.variants = s.ctx.variants := by obtain ⟨L, G, E, R, f, e⟩ := h1.st; rw [e]
  qs_bindc; apply qs_getCtx; intro _ _
  split
  · rename_i v hl
    rw [hvar] at hl
    have hk := (hv _ (asg_lookup_mem hl)).1
    qs_bindc
    refine qs_mono (qs_replacedNode h1) fun g s2 h2 _ _ => ?_
    qs_bindc; apply qs_modifyFlow; intro _ _
    exact qs_pure (h2.rename (.inr hk))
  · exact qs_pure h1

theorem RenewSt.ctx_eq {s s' : St} (h : RenewSt s s') :
    s'.ctx = { s.ctx with
      locals := s'.ctx.locals, loanGens := s'.ctx.loanGens, loanEnds := s'.ctx.loanEnds,
      replaced := s'.ctx.replaced } := by
  obtain ⟨L, G, E, R, f, e⟩ := h.st; subst e; rfl

theorem RenewSt.aborted {s s' : St} (h : RenewSt s s') : s'.aborted = s.aborted := by
  obtain ⟨L, G, E, R, f, e⟩ := h.st; subst e; rfl

theorem RenewSt.keeps {s s' : St} (h : RenewSt s s') : Keeps s s' := by
  obtain ⟨L, G, E, R, f, e⟩ := h.st; subst e; exact keeps_triv rfl rfl rfl rfl rfl rfl rfl

theorem RenewSt.binds {s s' : St} (h : RenewSt s s') : binds s'.ctx = binds s.ctx := by
  obtain ⟨L, G, E, R, f, e⟩ := h.st; subst e; rfl

/-- `FrameNode` across new loan generations, all past the frame node and `.generation` locals. -/
theorem FrameNode.gens {c c' : Check.Ctx} {f : Nat} (h : FrameNode c f)
    (hsz : c.locals.size ≤ c'.locals.size)
    (hL : ∀ n < c.locals.size, c'.locals.getD n default = c.locals.getD n default)
    (hs : c'.selfDeps = c.selfDeps) (hi : c'.instStates = c.instStates)
    (hg : ∃ new, c'.loanGens = c.loanGens ++ new ∧ ∀ q ∈ new, c.locals.size ≤ q.2 ∧
      q.2 < c'.locals.size ∧ (c'.locals.getD q.2 default).kind = .generation)
    (hw : ∀ t ∈ c'.withs, t ∈ c.withs ∨ Check.OUTER ≤ t) (hss : c'.selfState = c.selfState)
    (han : c'.answer = c.answer := by first | rfl | assumption) :
    FrameNode c' f := by
  obtain ⟨new, hn, hq⟩ := hg
  obtain ⟨h1, h2, h3, h4, h5, h6, hf, hsd, hst, hin, hgk, han'⟩ := h
  refine ⟨by rw [hL f hf]; exact h1, by rw [hL f hf]; exact h2, hs ▸ h3, hi ▸ h4, ?_,
    fun t ht => ?_, Nat.lt_of_lt_of_le hf hsz,
    fun d hd => hsd d (by rw [← hs]; exact hd), fun d hd => hst d (by rw [← hss]; exact hd),
    fun i hi' => hin i (by rw [← hi]; exact hi'), fun q hq' => ?_,
    fun d hd => han' d (by rw [← han]; exact hd)⟩
  · unfold Check.Ctx.endedLoan at h5 ⊢
    rw [hn, List.find?_append]
    rw [Option.map_eq_none_iff] at h5
    rw [h5, Option.none_or, Option.map_eq_none_iff, List.find?_eq_none]
    intro q hq' e
    have := (hq q hq').1
    simp only [beq_iff_eq] at e
    omega
  · rcases hw t ht with ht | ht
    · exact h6 t ht
    · exact ht
  · rw [hn] at hq'
    rcases List.mem_append.mp hq' with hq' | hq'
    · obtain ⟨hq1, hq2⟩ := hgk q hq'
      exact ⟨Nat.lt_of_lt_of_le hq1 hsz, by rw [hL _ hq1]; exact hq2⟩
    · exact (hq q hq').2

/-- The frame invariant across a step that only grows the locals, the loan generations (all
fresh), the loan ends and the replaced nodes and changes the flow, keeping the existing locals'
ownership. -/
theorem WInv.grow {p : Program} {s s' : St} (hw : WInv p s)
    (hc : s'.ctx = { s.ctx with
      locals := s'.ctx.locals, loanGens := s'.ctx.loanGens, loanEnds := s'.ctx.loanEnds,
      replaced := s'.ctx.replaced })
    (hL : LocExt s s') (hg : ∃ new, s'.ctx.loanGens = s.ctx.loanGens ++ new ∧
      ∀ q ∈ new, s.ctx.locals.size ≤ q.2 ∧ q.2 < s'.ctx.locals.size ∧
        (s'.ctx.locals.getD q.2 default).kind = .generation)
    (hk : Keeps s s') (ha : s'.aborted = s.aborted)
    (hget : ∀ j < s.ctx.locals.size, s'.flow.get j = s.flow.get j)
    (hsz : s'.flow.owned.size ≤ s'.ctx.locals.size)
    (hfresh : ∀ j, s.ctx.locals.size ≤ j → j < s'.ctx.locals.size → s'.flow.get j = false) :
    WInv p s' := by
  refine ⟨⟨by rw [hk.prog]; exact hw.prog, by rw [hk.mute]; exact hw.mute,
    by rw [ha, hc]; exact hw.abKeys, by rw [hc]; exact hw.withsLt, ?_, ?_,
    by rw [hc]; exact hw.pendFresh, ?_, ?_, ?_, hsz, ?_, ?_,
    by rw [hc]; exact hw.guardLe, ?_, by rw [hc]; exact hw.outer,
    CapsLe.of_ctx (by rw [hc]) (by rw [hc]) hw.capsLe, ?_, fun ws h x id hm => by
      rw [hc] at h
      obtain ⟨h1, h2, h3, h4⟩ := hw.selfIds ws h x id hm
      refine ⟨Nat.lt_of_lt_of_le h1 hL.size, ?_⟩
      rw [hc]; exact ⟨h2, h3, h4⟩, by rw [hc]; exact hw.ownW,
    MutFree.of_ctx hw.mutFree (by rw [hc]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩),
    by rw [hc]; exact hw.kb, loanK_ext hw.loanK hL (by rw [hc]), varK_ext hw.varK hL (by rw [hc]),
    ?_⟩,
    hw.stack.lex (by rw [hc]) (by rw [hc]) (by rw [hc]) (by rw [hc]) (by rw [hc]; exact Int.le_refl _)
      hL (by rw [hc]) (by rw [hc])⟩
  · intro j hj
    rw [hc] at hj
    rw [hL.lvl (hw.pendSz j hj), hc]; exact hw.pendLe j hj
  · intro j hj
    rw [hc] at hj
    exact Nat.lt_of_lt_of_le (hw.pendSz j hj) hL.size
  · rintro j hj ⟨g, hg', hm⟩
    rw [hc] at hj hg'
    exact hw.pendNG j hj ⟨g, hg', hm⟩
  · intro u F hF j hj hl
    rw [ha] at hF; rw [hc] at hj
    rw [hL.lvl (hw.pendSz j hj)] at hl
    rw [hget j (hw.pendSz j hj)]; exact hw.abPend u F hF j hj hl
  · intro g hg' j hj
    rw [hc] at hg'
    exact Nat.lt_of_lt_of_le (hw.guardIds g hg' j hj) hL.size
  · intro j hj
    rw [hc] at hj
    exact Nat.lt_of_lt_of_le (hw.bindSz j hj) hL.size
  · intro j hj
    rw [hc] at hj
    rw [hL.lvl (hw.bindSz j hj), hc]; exact hw.bindLe j hj
  · intro u F hF
    rw [ha] at hF
    exact Nat.le_trans (hw.abSz u F hF) hL.size
  · intro f hf
    rw [hc] at hf
    obtain ⟨h1, h2, h3, h4⟩ := hw.frame f hf
    refine ⟨Nat.lt_of_lt_of_le h1 hL.size, by rw [hc]; exact h2, by rw [hc]; exact h3,
      FrameNode.gens h4 hL.size (fun _ hn => hL.getD hn) (by rw [hc]) (by rw [hc]) hg
        (fun t ht => .inl (by rw [hc] at ht; exact ht)) (by rw [hc]) (by rw [hc])⟩
  · intro j hj hk
    have hb : locIds (binds s'.ctx) = locIds (binds s.ctx) := by rw [hc]; rfl
    rw [hb]
    by_cases hlt : j < s.ctx.locals.size
    · rw [hL.getD hlt] at hk
      obtain ⟨k1, k2, k3⟩ := hw.genU j hlt hk
      exact ⟨k1, by rw [hget j hlt]; exact k2, fun u F hF => k3 u F (by rw [ha] at hF; exact hF)⟩
    · have hle := Nat.le_of_not_lt hlt
      exact ⟨fun hm => by have := hw.bindSz j hm; omega, hfresh j hle hj,
        fun u F hF => by
          have h := Nat.le_trans (hw.abSz u F (by rw [ha] at hF; exact hF)) hle
          simp [Flow.get, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]⟩

theorem RenewSt.winv {p : Program} {s s' : St} (hw : WInv p s) (h : RenewSt s s') : WInv p s' :=
  hw.grow h.ctx_eq h.ext h.gens h.keeps h.aborted h.own (h.sz hw.flowSz) h.fresh

/-- The frame node is no loan or variant node: a renewal keeps it in every existing local's
origins. -/
theorem RenewSt.frOrig {p : Program} {s s' : St} (hw : WInv p s) (h : RenewSt s s') {fr j : Nat}
    (hf : s.ctx.frame = some fr) (hj : j < s.ctx.locals.size) (ho : fr ∈ s.flow.orig j) :
    fr ∈ s'.flow.orig j := by
  obtain ⟨h1, -, -, h4⟩ := hw.frame fr hf
  exact h.orig j fr hj h1 ho (by rw [h4.1]; exact ⟨nofun, nofun⟩)

theorem RenewSt.ctl {p : Program} {s s' : St} (hw : WInv p s) (h : RenewSt s s') : Ctl p s s' := by
  have hc := h.ctx_eq
  exact ⟨h.keeps, by rw [hc], by rw [hc], by rw [hc], by rw [hc], by rw [hc], by rw [hc], h.ext,
    fun j hj => h.own j (hw.pendSz j hj), AbExt.of_eq h.aborted, by rw [hc], by rw [hc],
    fun fr j hf hj _ ho => OrigOn.of_eq (h.frOrig hw hf hj ho) h.aborted, by rw [hc]; exact ⟨rfl, rfl, rfl, rfl⟩⟩

theorem RenewSt.keep {p : Program} {N : List String} {s s' : St} (hw : WInv p s) (h : RenewSt s s') :
    Keep N s s' := by
  refine ⟨fun j hj _ ho => by rw [h.own j (hw.bindSz j hj)]; exact ho, fun u F hF hn => ?_,
    fun u F F' hF hF' _ _ _ _ _ _ hFj => ?_⟩
  · rw [h.aborted, hn] at hF; cases hF
  · rw [h.aborted, hF] at hF'; cases hF'; exact hFj

theorem RenewSt.frLive {p : Program} {s s' : St} (hw : WInv p s) (h : RenewSt s s') :
    FrLive s → FrLive s' :=
  FrLive.of_eq (by rw [h.ctx_eq]) (fun fr hf => h.own fr (hw.frame fr hf).1) h.aborted


/-- What `qs_expectTy` leaves of a quiet type check. -/
def ExpectOK (want got : CTy) : Prop :=
  got = .never ∨ got = .fresh ∨ want.hasErr = true ∨ got.hasErr = true ∨ want.same got = true

/-- Weir's write after its value: quiet only where `x` names a local `id` the value's type agrees
with, not an owned one that must be destroyed (W-ExplicitDrop); it leaves `()` and `asgW` of a
renewal `s2` (`retireVariants`, S2) of `asgGen`, the value stored with the origins `os` the write
left it holding (`storeEndsLoans`, decision 10791). -/
theorem qs_assignTail {p : Program} {s : St} {l : Nat} {x : String} {rhs : Expr} {i : Check.Info}
    {P : Check.Info → St → Prop} (hw : WInv p s)
    (h : ∀ s1, RenewSt s s1 → ∀ os, OsKeep s i.origins os →
      ∀ id, ((binds s1.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) →
      ExpectOK (s1.ctx.locals.getD id default).ty i.ty →
      ¬ (s1.flow.get id = true ∧ Check.mustDestroy p (s1.ctx.locals.getD id default).ty = true) →
      ∀ s2, RenewSt (asgGen p s1 id) s2 →
        P { ty := .unit, eff := i.eff } (asgW s2 id l { i with origins := os })) :
    QS (asgTail p l x rhs i) s P := by
  unfold asgTail
  simp only [Check.asgRelease_free hw.mutFree.prog, pure_bind]
  refine qs_bind' (fr_storeEndsLoans _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_storeEndsLoans_renew hw.loanK) fun os s1 ⟨hr, hos⟩ hm1 _ => ?_)
  have hw1 := hr.winv hw
  have hm := hw1.mute
  have h := h s1 hr os hos
  clear hm1
  qs_bindc
  refine cons_qs_lookupLocal (fun id hb => ?_) (fun _ => ?_)
  · intro _ _
    dsimp only
    qs_bindc; apply qs_local; intro _ _
    refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
      (qs_mono (qs_expectTy hm) fun _ s2 ⟨hs2, hc⟩ _ _ => ?_)
    subst s2
    qs_bindc; apply qs_owned; intro _ _
    split
    · qs_bindc; exact qs_err hm
    rename_i hnd
    have key := h id hb hc (by simpa using hnd)
    split
    · rename_i hg
      simp only [asgGen, hg, ite_true] at key
      qs_bindc; apply asg_qs_newLocal; intro _ _
      qs_bindc; apply qs_modifyFlow; intro _ _
      split
      · qs_bindc
        refine qs_mono (qs_retireVariants_renew hw1.mutFree.foots
          (varK_ext hw1.varK (LocExt.push rfl) rfl)) fun _ s2 h2 _ _ => ?_
        qs_bindc; apply qs_setOwned; intro _ _
        qs_bindc; apply qs_modifyFlow; intro _ _
        exact qs_pure (key s2 h2)
      · qs_bindc; apply qs_setOwned; intro _ _
        qs_bindc; apply qs_modifyFlow; intro _ _
        exact qs_pure (key _ (RenewSt.refl _))
    · rename_i hg
      simp only [asgGen, hg] at key
      split
      · qs_bindc
        refine qs_mono (qs_retireVariants_renew hw1.mutFree.foots hw1.varK) fun _ s2 h2 _ _ => ?_
        qs_bindc; apply qs_setOwned; intro _ _
        qs_bindc; apply qs_modifyFlow; intro _ _
        exact qs_pure (key s2 h2)
      · qs_bindc; apply qs_setOwned; intro _ _
        qs_bindc; apply qs_modifyFlow; intro _ _
        exact qs_pure (key _ (RenewSt.refl _))
  · intro _ _
    dsimp only
    qs_bindc; exact qs_err hm

section
variable {p : Program} {s s2 : St} {id l : Nat} {i : Check.Info}

/-- The write changes only the locals (a generation pushed) and the flow. -/
theorem asgGen_ctx : (asgGen p s id).ctx = { s.ctx with locals := (asgGen p s id).ctx.locals } := by
  unfold asgGen; dsimp only; split <;> rfl

theorem asgGen_aborted : (asgGen p s id).aborted = s.aborted := by
  unfold asgGen; dsimp only; split <;> rfl

theorem asgGen_locExt : LocExt s (asgGen p s id) := by
  unfold asgGen; dsimp only; split
  · exact LocExt.push rfl
  · exact LocExt.refl s

theorem asgGen_get {j : Nat} (hl : j < s.ctx.locals.size) :
    (asgGen p s id).flow.get j = s.flow.get j := by
  unfold asgGen; dsimp only; split
  · show ((s.flow.set s.ctx.locals.size false).setOrig s.ctx.locals.size []).get j = _
    rw [Flow.get_setOrig, Flow.get_set, ite_eq_right (by omega)]
  · rfl

/-- The generation `asgGen` makes is unowned (`WInv0.genU`). -/
theorem asgGen_fresh {j : Nat} (hj : s.ctx.locals.size ≤ j)
    (hj' : j < (asgGen p s id).ctx.locals.size) : (asgGen p s id).flow.get j = false := by
  unfold asgGen at hj' ⊢; dsimp only at hj' ⊢
  by_cases hc : (!s.flow.get id && (s.ctx.locals.getD id default).kind == .var &&
      !Check.isCopy p (s.ctx.locals.getD id default).ty) = true
  · rw [ite_eq_left hc] at hj' ⊢
    show ((s.flow.set s.ctx.locals.size false).setOrig s.ctx.locals.size []).get j = _
    simp only [Array.size_push] at hj'
    rw [Flow.get_setOrig, Flow.get_set, ite_eq_left (by omega)]
  · rw [ite_eq_right hc] at hj'; omega

theorem asgGen_orig {fr j : Nat} (hfr : fr ≠ id) (hl : j < s.ctx.locals.size)
    (h : fr ∈ s.flow.orig j) : fr ∈ (asgGen p s id).flow.orig j := by
  unfold asgGen; dsimp only; split
  · refine Flow.orig_renameOrigin_mem ?_ hfr
    rw [Flow.orig_setOrig, ite_eq_right (by omega), Flow.orig_set]; exact h
  · exact h

theorem asgGen_size_le : (asgGen p s id).ctx.locals.size ≤ s.ctx.locals.size + 1 := by
  unfold asgGen; dsimp only; split
  · simp
  · omega

theorem asgGen_dead : (asgGen p s id).flow.dead = s.flow.dead := by
  unfold asgGen; dsimp only; split <;> rfl

theorem asgGen_binds : binds (asgGen p s id).ctx = binds s.ctx := by
  unfold asgGen; dsimp only; split <;> rfl

theorem asgW_get_id : (asgW s id l i).flow.get id = true := by
  show (s.flow.set id true).get id = true
  rw [Flow.get_set, ite_eq_left rfl]

theorem asgW_get_other {j : Nat} (hj : j ≠ id) : (asgW s id l i).flow.get j = s.flow.get j := by
  show (s.flow.set id true).get j = _
  rw [Flow.get_set, ite_eq_right hj]

theorem asgW_orig_id : (asgW s id l i).flow.orig id = i.origins := by
  show (((s.flow.set id true).recordStores id i.origins l true).setOrig id i.origins).orig id = _
  rw [Flow.orig_setOrig, ite_eq_left rfl]

theorem asgW_orig_other {fr j : Nat} (hj : j ≠ id) (h : fr ∈ s.flow.orig j) :
    fr ∈ (asgW s id l i).flow.orig j := by
  show fr ∈ (((s.flow.set id true).recordStores id i.origins l true).setOrig id i.origins).orig j
  rw [Flow.orig_setOrig, ite_eq_right hj, Flow.orig_recordStores, Flow.orig_set]
  exact h

theorem asgGen_keeps : Keeps s (asgGen p s id) := by
  unfold asgGen; dsimp only; split <;> exact keeps_triv rfl rfl rfl rfl rfl rfl rfl

theorem asgGen_flowSz (hw : WInv p s) :
    (asgGen p s id).flow.owned.size ≤ (asgGen p s id).ctx.locals.size := by
  unfold asgGen; dsimp only; split
  · show (Check.setAt s.flow.owned s.ctx.locals.size false false).size ≤ (s.ctx.locals.push _).size
    rw [Array.size_push]
    exact setAt_size_le _ _ _ _ _ (Nat.le_succ_of_le hw.flowSz) (Nat.lt_succ_self _)
  · exact hw.flowSz

theorem asgGen_winv (hw : WInv p s) : WInv p (asgGen p s id) :=
  hw.grow (by rw [asgGen_ctx]) asgGen_locExt
    ⟨[], by rw [List.append_nil, asgGen_ctx], fun _ h => nomatch h⟩ asgGen_keeps asgGen_aborted
    (fun _ hj => asgGen_get hj) (asgGen_flowSz hw) (fun _ hj hj' => asgGen_fresh hj hj')

/-- A flow change keeping the ownership keeps the frame invariant. -/
theorem WInv.of_owned {f : Flow} (h : WInv p s) (ho : f.owned = s.flow.owned) :
    WInv p { s with flow := f } :=
  ⟨⟨h.prog, h.mute, h.abKeys, h.withsLt, h.pendLe, h.pendSz, h.pendFresh, h.pendNG,
    fun u F hF j hj hl => by
      show _ = f.owned.getD j false
      rw [ho]; exact h.abPend u F hF j hj hl,
    h.guardIds, by show f.owned.size ≤ _; rw [ho]; exact h.flowSz, h.bindSz, h.bindLe, h.guardLe,
    h.abSz, h.outer, h.capsLe, h.frame, h.selfIds, h.ownW, h.mutFree, h.kb, h.loanK, h.varK,
    fun j hj hk => let ⟨k1, k2, k3⟩ := h.genU j hj hk
      ⟨k1, by show f.owned.getD j false = false; rw [ho]; exact k2, k3⟩⟩,
    h.stack.of_ctx rfl⟩

theorem asgGen_ctl (hw : WInv p s) (hid : id ∈ locIds (binds s.ctx)) : Ctl p s (asgGen p s id) := by
  have hc := asgGen_ctx (p := p) (s := s) (id := id)
  exact ⟨asgGen_keeps, by rw [hc], by rw [hc], by rw [hc], by rw [hc], by rw [hc], by rw [hc],
    asgGen_locExt, fun j hj => asgGen_get (hw.pendSz j hj), AbExt.of_eq asgGen_aborted,
    by rw [hc], by rw [hc],
    fun fr j hf hj _ ho => OrigOn.of_eq (asgGen_orig (fun e => (hw.frame fr hf).2.1 (e ▸ hid)) hj ho)
      asgGen_aborted, by rw [hc]; exact ⟨rfl, rfl, rfl, rfl⟩⟩

theorem asgW_ctl (hw : WInv p s) (hid : id ∈ locIds (binds s.ctx)) : Ctl p s (asgW s id l i) :=
  ⟨keeps_triv rfl rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨Nat.le_refl _, fun _ _ h => h⟩,
    fun j hj => asgW_get_other (fun e => hw.pendFresh j hj (e ▸ hid)), AbExt.of_eq rfl, rfl, rfl,
    fun _ _ _ _ hu ho => OrigOn.of_eq (asgW_orig_other (fun e => hu (e ▸ hid)) ho) rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem asgW_winv (hw : WInv p s) (hid : id ∈ locIds (binds s.ctx)) : WInv p (asgW s id l i) :=
  WInv.of_owned (s := { s with flow := s.flow.set id true }) (hw.setLoc hid) rfl

/-! The state weir's `x = v` leaves: `asgW` of a renewal `s2` (`retireVariants`) of `asgGen`. -/

theorem asgSt_bind (h2 : RenewSt (asgGen p s id) s2) (hid : id ∈ locIds (binds s.ctx)) :
    id ∈ locIds (binds s2.ctx) := by
  rw [h2.binds, asgGen_binds]; exact hid

theorem asgSt_ctl (hw : WInv p s) (hid : id ∈ locIds (binds s.ctx))
    (h2 : RenewSt (asgGen p s id) s2) : Ctl p s (asgW s2 id l i) :=
  (asgGen_ctl hw hid).trans ((h2.ctl (asgGen_winv hw)).trans
    (asgW_ctl (h2.winv (asgGen_winv hw)) (asgSt_bind h2 hid)))

theorem asgSt_winv (hw : WInv p s) (hid : id ∈ locIds (binds s.ctx))
    (h2 : RenewSt (asgGen p s id) s2) : WInv p (asgW s2 id l i) :=
  asgW_winv (h2.winv (asgGen_winv hw)) (asgSt_bind h2 hid)

theorem asgSt_aborted (h2 : RenewSt (asgGen p s id) s2) : (asgW s2 id l i).aborted = s.aborted :=
  h2.aborted.trans asgGen_aborted

theorem asgSt_dead (h2 : RenewSt (asgGen p s id) s2) : (asgW s2 id l i).flow.dead = s.flow.dead :=
  h2.dead.trans asgGen_dead

theorem asgSt_get_other {j : Nat} (h2 : RenewSt (asgGen p s id) s2) (hj : j ≠ id)
    (hl : j < s.ctx.locals.size) : (asgW s2 id l i).flow.get j = s.flow.get j := by
  rw [asgW_get_other hj, h2.own j (Nat.lt_of_lt_of_le hl asgGen_locExt.size), asgGen_get hl]

theorem asgSt_orig_other {fr j : Nat} (h2 : RenewSt (asgGen p s id) s2) (hj : j ≠ id)
    (hfr : fr ≠ id) (hl : j < s.ctx.locals.size) (hfl : fr < s.ctx.locals.size)
    (hk : (s.ctx.locals.getD fr default).kind ≠ .loan ∧ (s.ctx.locals.getD fr default).kind ≠ .variant)
    (h : fr ∈ s.flow.orig j) : fr ∈ (asgW s2 id l i).flow.orig j :=
  asgW_orig_other hj (h2.orig j fr (Nat.lt_of_lt_of_le hl asgGen_locExt.size)
    (Nat.lt_of_lt_of_le hfl asgGen_locExt.size) (asgGen_orig hfr hl h)
    (by rw [asgGen_locExt.getD hfl]; exact hk))

theorem asgSt_keep {x : String} {N : List String} (hw : WInv p s)
    (hb : ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id)) (hx : x ∈ N)
    (h2 : RenewSt (asgGen p s id) s2) : Keep N s (asgW s2 id l i) := by
  refine ⟨fun j hj hu ho => ?_, fun u F hF hn => ?_,
    fun u F F' hF hF' _ _ _ _ _ _ hFj => ?_⟩
  · have hne : j ≠ id := fun e => hu x hx (e ▸ hb)
    rw [asgSt_get_other h2 hne (hw.bindSz j hj)]; exact ho
  · rw [asgSt_aborted h2, hn] at hF; cases hF
  · rw [asgSt_aborted h2, hF] at hF'; cases hF'; exact hFj

theorem asgSt_frLive (hw : WInv p s) (hid : id ∈ locIds (binds s.ctx))
    (h2 : RenewSt (asgGen p s id) s2) : FrLive s → FrLive (asgW s2 id l i) :=
  FrLive.of (asgSt_ctl hw hid h2).frame
    (fun fr hf h => by
      rw [asgSt_get_other h2 (fun e => (hw.frame fr hf).2.1 (by rw [e]; exact hid)) (hw.frame fr hf).1]
      exact h)
    (fun _ _ h u F hF => h u F (by rw [asgSt_aborted h2] at hF; exact hF))

end

/-! ## The relation across the write -/

/-- `f'` keeps what φ reads of local `j`'s origins on `f`: the frame node and the locals the level
map `ν` names, but the written local `w` (S1b: no borrow holds a level of `w`'s name, so its fresh
generation, `asgGen`, renames no origin φ reads). -/
def PhiKeep (s : St) (ν : Nat → Option Nat) (f f' : Flow) (w j : Nat) : Prop :=
  ∀ y, y ∈ f.orig j → y ≠ w → (s.ctx.frame = some y ∨ ∃ n, ν n = some y) → y ∈ f'.orig j

/-- φ of a borrow local moves to a flow keeping what it reads of that local's origins, where
neither the frame nor a level its check₂ origins name is the written local `w`. -/
theorem PhiRef.keepAt {s : St} {f f' : Flow} {X : Nat → Prop} {ν : Nat → Option Nat} {w j : Nat}
    {b : Bool} {os : List W2.Node} (h : PhiRef s f X ν j b os) (hk : PhiKeep s ν f f' w j)
    (hfr : s.ctx.frame ≠ some w) (hν : ∀ n, LvIn n os → ν n ≠ some w) :
    PhiRef s f' X ν j b os :=
  ⟨fun hm => let ⟨fr, hf, ho⟩ := h.1 hm; ⟨fr, hf, hk fr ho (fun e => hfr (e ▸ hf)) (.inl hf)⟩,
    h.2.1, fun n hn => let ⟨y, hy, ho⟩ := h.2.2.1 n hn
      ⟨y, hy, hk y ho (fun e => hν n hn (e ▸ hy)) (.inr ⟨n, hy⟩)⟩, h.2.2.2⟩

/-- The level map names only bound locals. -/
theorem nuOf_mem : ∀ {bs : List (String × Binding)} {Γ : W2.Ctx} {n j : Nat},
    nuOf bs Γ n = some j → j ∈ locIds bs
  | _, [], _, _, h => by simp [nuOf] at h
  | bs, (y, _) :: Γ, n, j, h => by
    by_cases hy : y = "self"
    · simp only [nuOf, hy, ite_true] at h
      split at h
      · cases h
      · exact nuOf_mem h
    · cases bs with
      | nil => simp [nuOf, hy] at h
      | cons b bs =>
        rcases b with ⟨_, i | _⟩
        · simp only [nuOf, hy, ite_false] at h
          split at h
          · cases h; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (nuOf_mem h)
        · simp only [nuOf, hy, ite_false] at h
          split at h
          · cases h
          · exact nuOf_mem (bs := bs) h

/-- `Corr`'s bound locals are variables. -/
theorem CorrN.kindVar {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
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

/-- `corr_flow_other` reading the origins only of the bound locals (S1b: φ's `.frame` and `.loc`
clauses read nothing else), but the written local `w`, which neither the frame nor any level a
borrow holds names. -/
theorem corr_flow_on {p : Program} {s : St} {f f' : Flow} {G X : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    {w : Nat} (h : CorrN p s f G X ν cm bs Γ mk) (hfr : s.ctx.frame ≠ some w)
    (hf : ∀ id ∈ locIds bs, f'.get id = f.get id)
    (hk : ∀ id ∈ locIds bs, PhiKeep s ν f f' w id)
    (hν : ∀ y r, (y, W2.Entry.ref r) ∈ Γ → ∀ n, LvIn n r.os → ν n ≠ some w)
    (hfo : FieldOwnKeep s f f') :
    CorrN p s f' G X ν cm bs Γ mk := by
  induction h with
  | nil => exact .nil _
  | loc hl hlv ho hg hc _ ih =>
    simp only [locIds, List.mem_cons, forall_eq_or_imp] at hf
    exact .loc hl hlv (by rw [hf.1]; exact ho) hg hc
      (ih hf.2 (fun j hj => hk j (List.mem_cons_of_mem _ hj))
        fun y r hm => hν y r (List.mem_cons_of_mem _ hm))
  | masked hl hlv _ ih =>
    simp only [locIds, List.mem_cons, forall_eq_or_imp] at hf
    exact .masked hl hlv (ih hf.2 (fun j hj => hk j (List.mem_cons_of_mem _ hj))
      fun y r hm => hν y r (List.mem_cons_of_mem _ hm))
  | held hl hlv hfo _ ih =>
    simp only [locIds, List.mem_cons, forall_eq_or_imp] at hf
    exact .held hl hlv (by rw [hf.1]; exact hfo)
      (ih hf.2 (fun j hj => hk j (List.mem_cons_of_mem _ hj))
        fun y r hm => hν y r (List.mem_cons_of_mem _ hm))
  | cap h1 h2 h3 _ ih =>
    exact .cap h1 h2 h3 (ih (by simpa [locIds] using hf) (by simpa [locIds] using hk)
      fun y r hm => hν y r (List.mem_cons_of_mem _ hm))
  | inst h1 h2 h3 h4 h5 h6 _ ih =>
    exact .inst h1 h2 h3 h4 h5 h6 (ih (by simpa [locIds] using hf) (by simpa [locIds] using hk)
      fun y r hm => hν y r (List.mem_cons_of_mem _ hm))
  | self h1 h2 _ ih => exact .self h1 h2 (ih hf hk fun y r hm => hν y r (List.mem_cons_of_mem _ hm))
  | selfS h1 h2 h3 _ ih =>
    exact .selfS h1 h2 (h3.flow hfo) (ih hf hk fun y r hm => hν y r (List.mem_cons_of_mem _ hm))
  | ref hl hlv hr hφ _ ih =>
    simp only [locIds, List.mem_cons, forall_eq_or_imp] at hf
    exact .ref hl hlv hr (hφ.keepAt (hk _ List.mem_cons_self) hfr (hν _ _ List.mem_cons_self))
      (ih hf.2 (fun j hj => hk j (List.mem_cons_of_mem _ hj))
        fun y r hm => hν y r (List.mem_cons_of_mem _ hm))

theorem ctx_setOs_length : ∀ (Γ : W2.Ctx) (x : String) (os : List W2.Node),
    (W2.Ctx.setOs Γ x os).length = Γ.length
  | [], _, _ => rfl
  | (y, e) :: Γ, x, os => by
    simp only [W2.Ctx.setOs]
    split
    · rfl
    · simp [ctx_setOs_length Γ x os]

theorem ctx_setOs_names : ∀ (Γ : W2.Ctx) (x : String) (os : List W2.Node),
    (W2.Ctx.setOs Γ x os).map (·.1) = Γ.map (·.1)
  | [], _, _ => rfl
  | (y, e) :: Γ, x, os => by
    simp only [W2.Ctx.setOs]
    split
    · rfl
    · simp [ctx_setOs_names Γ x os]

/-- A wider exemption on the bound locals (every borrow local is one). -/
theorem CorrN.X_mono_ids {p : Program} {s : St} {f : Flow} {G X X' : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) (hX : ∀ i ∈ locIds bs, X i → X' i) :
    CorrN p s f G X' ν cm bs Γ mk := by
  induction h with
  | nil => exact .nil _
  | loc h1 h2 h3 h4 h5 _ ih =>
    exact .loc h1 h2 h3 h4 h5 (ih fun i hi => hX i (List.mem_cons_of_mem _ hi))
  | masked h1 h2 _ ih => exact .masked h1 h2 (ih fun i hi => hX i (List.mem_cons_of_mem _ hi))
  | held h1 h2 h3 _ ih => exact .held h1 h2 h3 (ih fun i hi => hX i (List.mem_cons_of_mem _ hi))
  | cap h1 h2 h3 _ ih => exact .cap h1 h2 h3 (ih (by simpa [locIds] using hX))
  | inst h1 h2 h3 h4 h5 h6 _ ih => exact .inst h1 h2 h3 h4 h5 h6 (ih (by simpa [locIds] using hX))
  | self h1 h2 _ ih => exact .self h1 h2 (ih hX)
  | selfS h1 h2 h3 _ ih => exact .selfS h1 h2 h3 (ih hX)
  | ref h1 h2 h3 h4 _ ih =>
    exact .ref h1 h2 h3 ⟨h4.1, h4.2.1, h4.2.2.1, fun hb hm => hX _ List.mem_cons_self (h4.2.2.2.1 hb hm), h4.2.2.2.2⟩
      (ih fun i hi => hX i (List.mem_cons_of_mem _ hi))

/-- `corr_asg` at any level map and exemption: no borrow's check₂ origins name a level `ν` maps to
the written local (S1b, `NoBr`), so its fresh generation renames no origin φ reads. The exemption
of every other bound local moves from `X` to `X'` (G2 (c): its dead holders stay dead). -/
theorem corrN_asg {p : Program} {s : St} {f f' : Flow} {G X X' : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {x : String} {id : Nat}
    (h : CorrN p s f G X ν cm bs Γ mk) (hnd : (locIds bs).Nodup) (hx : x ≠ "self")
    (hb : (bs.find? (·.1 == x)).map (·.2) = some (.loc id)) (hm : maskOf Γ mk x = false)
    (hown : f'.get id = true) (hg : ¬ G id) (hfr : s.ctx.frame ≠ some id)
    (hf : ∀ j ∈ locIds bs, j ≠ id → f'.get j = f.get j)
    (hk : ∀ j ∈ locIds bs, j ≠ id → PhiKeep s ν f f' id j)
    (hX : ∀ j ∈ locIds bs, j ≠ id → X j → X' j)
    (hν : ∀ y r, (y, W2.Entry.ref r) ∈ Γ → ∀ n, LvIn n r.os → ν n ≠ some id)
    (hfo : FieldOwnKeep s f f') :
    (∀ t, W2.Ctx.find Γ x = some (.loc t true) → CorrN p s f' G X' ν cm bs Γ mk) ∧
    (∀ r os, W2.Ctx.find Γ x = some (.ref r) → (∀ n ∈ os, ValNode n) →
      PhiRef s f' X' ν id false os → CorrN p s f' G X' ν cm bs (Γ.setOs x os) mk) := by
  induction h with
  | nil => simp at hb
  | @loc _ y id' t o bs' Γ' mk' hl hlv ho hg' hcp hrest ih =>
    simp only [locIds, List.nodup_cons, List.mem_cons] at hnd hf hk hX
    by_cases hy : y = x
    · subst hy
      simp at hb; subst hb
      have hr := corr_flow_on (f' := f') hrest hfr
        (fun j hj => hf j (.inr hj) (fun e => hnd.1 (e ▸ hj)))
        (fun j hj => hk j (.inr hj) (fun e => hnd.1 (e ▸ hj)))
        (fun y r hm => hν y r (List.mem_cons_of_mem _ hm)) hfo
      have hr := hr.X_mono_ids fun j hj => hX j (.inr hj) (fun e => hnd.1 (e ▸ hj))
      refine ⟨fun t' hf0 => ?_, fun r os hf0 => ?_⟩
      · simp [W2.Ctx.find] at hf0
        obtain ⟨rfl, rfl⟩ := hf0
        exact .loc hl hlv ⟨fun _ => rfl, fun _ _ => hown⟩ hg (fun _ => rfl) hr
      · simp [W2.Ctx.find] at hf0
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      have hm' : maskOf Γ' mk' x = false := by simpa [maskOf, hyx] using hm
      have hid : id' ≠ id := by
        intro e; subst e; exact hnd.1 (find_loc_mem hb)
      have ih' := ih hnd.2 hb hm' (fun j hj => hf j (.inr hj)) (fun j hj => hk j (.inr hj))
        (fun j hj => hX j (.inr hj))
        fun y r hm => hν y r (List.mem_cons_of_mem _ hm)
      have ho' : OwnRel p t o (f'.get id') := by rw [hf id' (.inl rfl) hid]; exact ho
      refine ⟨fun t' hf0 => ?_, fun r os hf0 hlv' hφ => ?_⟩
      · exact .loc hl hlv ho' hg' hcp (ih'.1 t' (by simpa [W2.Ctx.find, hyx] using hf0))
      · simp only [W2.Ctx.setOs, hyx, Bool.false_eq_true, ite_false]
        exact .loc hl hlv ho' hg' hcp (ih'.2 r os (by simpa [W2.Ctx.find, hyx] using hf0) hlv' hφ)
  | @masked _ y id' t bs' Γ' mk' hl hlv hrest ih =>
    simp only [locIds, List.nodup_cons, List.mem_cons] at hnd hf hk hX
    by_cases hy : y = x
    · subst hy; simp [maskOf] at hm
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      have hm' : maskOf Γ' mk' x = false := by simpa [maskOf, hyx] using hm
      have ih' := ih hnd.2 hb hm' (fun j hj => hf j (.inr hj)) (fun j hj => hk j (.inr hj))
        (fun j hj => hX j (.inr hj))
        fun y r hm => hν y r (List.mem_cons_of_mem _ hm)
      refine ⟨fun t' hf0 => ?_, fun r os hf0 hlv' hφ => ?_⟩
      · exact .masked hl hlv (ih'.1 t' (by simpa [W2.Ctx.find, hyx] using hf0))
      · simp only [W2.Ctx.setOs, hyx, Bool.false_eq_true, ite_false]
        exact .masked hl hlv (ih'.2 r os (by simpa [W2.Ctx.find, hyx] using hf0) hlv' hφ)
  | @held _ y id' t bs' Γ' mk' hl hlv hfo hrest ih =>
    simp only [locIds, List.nodup_cons, List.mem_cons] at hnd hf hk hX
    by_cases hy : y = x
    · subst hy
      refine ⟨fun t' hf0 => ?_, fun r os hf0 => ?_⟩ <;> simp [W2.Ctx.find] at hf0
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      have hm' : maskOf Γ' mk' x = false := by simpa [maskOf, hyx] using hm
      have hid : id' ≠ id := by
        intro e; subst e; exact hnd.1 (find_loc_mem hb)
      have ih' := ih hnd.2 hb hm' (fun j hj => hf j (.inr hj)) (fun j hj => hk j (.inr hj))
        (fun j hj => hX j (.inr hj))
        fun y r hm => hν y r (List.mem_cons_of_mem _ hm)
      have hfo' : W2.md p t = true → f'.get id' = true := by
        rw [hf id' (.inl rfl) hid]; exact hfo
      refine ⟨fun t' hf0 => ?_, fun r os hf0 hlv' hφ => ?_⟩
      · exact .held hl hlv hfo' (ih'.1 t' (by simpa [W2.Ctx.find, hyx] using hf0))
      · simp only [W2.Ctx.setOs, hyx, Bool.false_eq_true, ite_false]
        exact .held hl hlv hfo' (ih'.2 r os (by simpa [W2.Ctx.find, hyx] using hf0) hlv' hφ)
  | @cap _ _ y ci _ bs' Γ' mk' h1 h2 h3 hrest ih =>
    by_cases hy : y = x
    · subst hy; simp at hb
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      have hm' : maskOf Γ' mk' x = false := by simpa [maskOf, hyx] using hm
      have ih' := ih (by simpa [locIds] using hnd) hb hm' (by simpa [locIds] using hf)
        (by simpa [locIds] using hk) (by simpa [locIds] using hX)
        fun y r hm => hν y r (List.mem_cons_of_mem _ hm)
      refine ⟨fun t' hf0 => ?_, fun r os hf0 hlv' hφ => ?_⟩
      · exact .cap h1 h2 h3 (ih'.1 t' (by simpa [W2.Ctx.find, hyx] using hf0))
      · simp only [W2.Ctx.setOs, hyx, Bool.false_eq_true, ite_false]
        exact .cap h1 h2 h3 (ih'.2 r os (by simpa [W2.Ctx.find, hyx] using hf0) hlv' hφ)
  | @inst _ _ y ci _ bs' Γ' mk' h1 h2 h3 h4 h5 h6 hrest ih =>
    by_cases hy : y = x
    · subst hy; simp at hb
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      have hm' : maskOf Γ' mk' x = false := by simpa [maskOf, hyx] using hm
      have ih' := ih (by simpa [locIds] using hnd) hb hm' (by simpa [locIds] using hf)
        (by simpa [locIds] using hk) (by simpa [locIds] using hX)
        fun y r hm => hν y r (List.mem_cons_of_mem _ hm)
      refine ⟨fun t' hf0 => ?_, fun r os hf0 hlv' hφ => ?_⟩
      · exact .inst h1 h2 h3 h4 h5 h6 (ih'.1 t' (by simpa [W2.Ctx.find, hyx] using hf0))
      · simp only [W2.Ctx.setOs, hyx, Bool.false_eq_true, ite_false]
        exact .inst h1 h2 h3 h4 (instReach_names (ctx_setOs_names Γ' x os) h5)
          (h6.names (ctx_setOs_names Γ' x os)) (ih'.2 r os (by simpa [W2.Ctx.find, hyx] using hf0) hlv' hφ)
  | @self _ _ bs' Γ' mk' h1 h2 hrest ih =>
    have hsx : ("self" == x) = false := by simp; exact fun h => hx h.symm
    have hm' : maskOf Γ' mk' x = false := by simpa [maskOf, hsx] using hm
    have ih' := ih hnd hb hm' hf hk hX fun y r hm => hν y r (List.mem_cons_of_mem _ hm)
    refine ⟨fun t' hf0 => ?_, fun r os hf0 hlv' hφ => ?_⟩
    · exact .self h1 h2 (ih'.1 t' (by simpa [W2.Ctx.find, hsx] using hf0))
    · simp only [W2.Ctx.setOs, hsx, Bool.false_eq_true, ite_false]
      exact .self h1 h2 (ih'.2 r os (by simpa [W2.Ctx.find, hsx] using hf0) hlv' hφ)
  | @selfS _ _ _ _ bs' Γ' mk' h1 h2 h3 hrest ih =>
    have hsx : ("self" == x) = false := by simp; exact fun h => hx h.symm
    have hm' : maskOf Γ' mk' x = false := by simpa [maskOf, hsx] using hm
    have ih' := ih hnd hb hm' hf hk hX fun y r hm => hν y r (List.mem_cons_of_mem _ hm)
    refine ⟨fun t' hf0 => ?_, fun r os hf0 hlv' hφ => ?_⟩
    · exact .selfS h1 h2 (h3.flow hfo) (ih'.1 t' (by simpa [W2.Ctx.find, hsx] using hf0))
    · simp only [W2.Ctx.setOs, hsx, Bool.false_eq_true, ite_false]
      exact .selfS h1 h2 (h3.flow hfo) (ih'.2 r os (by simpa [W2.Ctx.find, hsx] using hf0) hlv' hφ)
  | @ref _ y id' r0 b bs' Γ' mk' hl hlv hr hφ0 hrest ih =>
    simp only [locIds, List.nodup_cons, List.mem_cons] at hnd hf hk hX
    by_cases hy : y = x
    · subst hy
      simp at hb; subst hb
      have hb0 : b = false := by simpa [maskOf] using hm
      subst hb0
      have hr' := corr_flow_on (f' := f') hrest hfr
        (fun j hj => hf j (.inr hj) (fun e => hnd.1 (e ▸ hj)))
        (fun j hj => hk j (.inr hj) (fun e => hnd.1 (e ▸ hj)))
        (fun y r hm => hν y r (List.mem_cons_of_mem _ hm)) hfo
      have hr' := hr'.X_mono_ids fun j hj => hX j (.inr hj) (fun e => hnd.1 (e ▸ hj))
      refine ⟨fun t' hf0 => ?_, fun r os hf0 hlv' hφ => ?_⟩
      · simp [W2.Ctx.find] at hf0
      · simp [W2.Ctx.find] at hf0; subst hf0
        simp only [W2.Ctx.setOs, beq_self_eq_true, ite_true]
        exact .ref hl hlv ⟨fun n hn => by
          have := hlv' n hn
          cases n with
          | variant _ o => cases o <;> simp_all [ValNode, LocNode]
          | _ => simp_all [ValNode, LocNode], hr.2⟩ hφ hr'
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      have hm' : maskOf Γ' mk' x = false := by simpa [maskOf, hyx] using hm
      have hid : id' ≠ id := by
        intro e; subst e; exact hnd.1 (find_loc_mem hb)
      have ih' := ih hnd.2 hb hm' (fun j hj => hf j (.inr hj)) (fun j hj => hk j (.inr hj))
        (fun j hj => hX j (.inr hj))
        fun y r hm => hν y r (List.mem_cons_of_mem _ hm)
      have hφ' := hφ0.keepAt (hk id' (.inl rfl) hid) hfr (hν _ _ List.mem_cons_self)
      have hφ' : PhiRef s f' X' ν id' b r0.os :=
        ⟨hφ'.1, hφ'.2.1, hφ'.2.2.1, fun hb' hm => hX id' (.inl rfl) hid (hφ'.2.2.2.1 hb' hm), hφ'.2.2.2.2⟩
      refine ⟨fun t' hf0 => ?_, fun r os hf0 hlv' hφ => ?_⟩
      · exact .ref hl hlv hr hφ' (ih'.1 t' (by simpa [W2.Ctx.find, hyx] using hf0))
      · simp only [W2.Ctx.setOs, hyx, Bool.false_eq_true, ite_false]
        exact .ref hl hlv hr hφ' (ih'.2 r os (by simpa [W2.Ctx.find, hyx] using hf0) hlv' hφ)

/-- `Corr` across a write to `x` (local `id`), from state `s` to the post-write state `s'` (locals
extended, clause and frame kept): weir now owns `id`; every other bound local keeps its ownership,
its origins and its dead holders (`hd`, G2 (c)); check₂'s entry stays an owned local, or a borrow
takes the value's origins (`setOs`, which keeps the names and so the level map). -/
theorem corr_asg {p : Program} {s s' : St} {f f' : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {x : String} {id : Nat}
    (h : Corr p s f G cm bs Γ mk) (he : LocExt s s') (hcl : s'.ctx.clause = s.ctx.clause)
    (hfr' : s'.ctx.frame = s.ctx.frame) (hnd : (locIds bs).Nodup) (hx : x ≠ "self")
    (hb : (bs.find? (·.1 == x)).map (·.2) = some (.loc id)) (hm : maskOf Γ mk x = false)
    (hown : f'.get id = true) (hg : ¬ G id) (hfr : s.ctx.frame ≠ some id)
    (hf : ∀ j ∈ locIds bs, j ≠ id → f'.get j = f.get j)
    (hk : ∀ j ∈ locIds bs, j ≠ id → PhiKeep s (nuOf bs Γ) f f' id j)
    (hd : ∀ j ∈ locIds bs, j ≠ id → DeadH p s f j → DeadH p s' f' j)
    (hν : ∀ y r, (y, W2.Entry.ref r) ∈ Γ → ∀ n, LvIn n r.os → nuOf bs Γ n ≠ some id)
    (hfo : FieldOwnKeep s f f')
    (hh : HdrEq s.ctx s'.ctx := by first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact HdrEq.refl _) :
    (∀ t, W2.Ctx.find Γ x = some (.loc t true) → Corr p s' f' G cm bs Γ mk) ∧
    (∀ r os, W2.Ctx.find Γ x = some (.ref r) → (∀ n ∈ os, ValNode n) →
      PhiRef s f' (fun _ => False) (nuOf bs Γ) id false os →
      Corr p s' f' G cm bs (Γ.setOs x os) mk) := by
  have hc := corrN_asg (X' := DeadH p s' f') h hnd hx hb hm hown hg hfr hf hk hd hν hfo
  refine ⟨fun t hf0 => CorrN.ext he hcl hfr' (hc.1 t hf0) hh, fun r os hf0 hv hφ => ?_⟩
  show CorrN _ _ _ _ _ (nuOf bs (Γ.setOs x os)) _ _ _ _
  rw [nuOf_names bs (ctx_setOs_names Γ x os)]
  exact CorrN.ext he hcl hfr' (hc.2 r os hf0 hv (hφ.mono fun _ e => e.elim)) hh

/-- φ of a borrow value is φ of the local holding it (inverse of `PhiVal.of_phiRef`). -/
theorem PhiRef.of_phiVal {s : St} {f : Flow} {X : Nat → Prop} {ν : Nat → Option Nat} {id : Nat}
    {b : Bool} {os : List Nat} {t : Ty}
    {os₂ : List W2.Node} (h : PhiVal s ν os t os₂) (ht : W2.isRefTy t = true) (ho : f.orig id = os)
    (hs : W2.Node.stale ∉ os₂) : PhiRef s f X ν id b os₂ := by
  have e : W2.tyOs t os₂ = os₂ := by simp [W2.tyOs, ht]
  unfold PhiVal at h
  rw [e] at h
  exact ⟨fun hm => let ⟨fr, h1, h2⟩ := h.1 hm; ⟨fr, h1, ho ▸ h2⟩, h.2.1,
    fun n hn => let ⟨j, h1, h2⟩ := h.2.2.1 n hn; ⟨j, h1, ho ▸ h2⟩, fun _ hm => absurd hm hs, h.2.2.2⟩

/-- `Post` across a further weir step that keeps the abort records, the clause and the frame,
and extends the locals, the outcome's abort points unchanged (generalises `Post.post`). -/
theorem Post.asg {p : Program} {C : W2.Cert} {s s2 s' : St} {Γ : W2.Ctx} {cm : Int}
    {mk : List Bool} {o o' : W2.Out} {i i' : Check.Info} (hp : Post p C s Γ cm mk o i s2)
    (hc : Ctl p s2 s') (hw : WInv p s') (ha : s'.aborted = s2.aborted) (hl : LocExt s2 s')
    (hcl : s'.ctx.clause = s2.ctx.clause) (hfr : s'.ctx.frame = s2.ctx.frame)
    (harr : o'.arr = o.arr) (he : EffLe i.eff i'.eff)
    (hok : o'.ty ≠ .never → Corr p s' s'.flow (Guarded s') cm (binds s.ctx) o'.ctx mk ∧
      s'.flow.dead = false ∧ i'.ty = CTy.of o'.ty ∧
      (W4.tyW4 o'.ty = true ∧ ∀ n ∈ o'.os, ValNode n) ∧
      PhiVal s' (nuOf (binds s.ctx) o'.ctx) i'.origins o'.ty o'.os) :
    Post p C s Γ cm mk o' i' s' := by
  refine { ctl := hp.ctl.trans hc, winv := hw,
           ok := fun hn => ⟨(hok hn).1.X_mono fun _ d => .inr d, (hok hn).2⟩, eff := fun r hr => ?_,
           ab := fun r hr => ?_, pend := fun r hr => ?_, crossOk := fun r hr => ?_,
           selfOk := fun r hr => ?_, cause := fun r hr => ?_, escEff := fun r hr => ?_,
           afT := fun r hr => ?_, abX := fun r hr => ?_ }
  all_goals rw [harr] at hr
  · obtain ⟨t, h1, h2⟩ := hp.eff r hr; exact ⟨t, h1, he.level h2⟩
  · intro t ht hw' hgl
    obtain ⟨F, h1, hd, h2⟩ := hp.ab r hr t ht hw' hgl
    exact ⟨F, by rw [ha]; exact h1, hd,
      h2.ext hl hcl hfr (by unfold binds; rw [hc.scopes]; exact fun _ _ h => h) hc.hdr⟩
  · exact hp.pend r hr
  · exact hp.crossOk r hr
  · exact hp.selfOk r hr
  · intro ci hci sg hsg
    exact (hp.cause r hr ci hci sg hsg).mono (he _)
  · intro t fs ht
    obtain ⟨h3, h4⟩ := hp.escEff r hr t fs ht
    exact ⟨he.level h3, fun c hc => he t c (h4 c hc)⟩
  · exact hp.afT r hr
  · intro t ht hw'
    exact (hp.abX r hr t ht hw').ctl hc

/-- `Corr` across a renewal (`endLoans`' `RenewSt`): φ reads, of a bound local's origins, only the
frame node and bound locals, neither a loan nor a variant node, which a renewal keeps. -/
theorem renew_corr {p : Program} {s s' : St} {G : Nat → Prop} {cm : Int} {bs : List (String × Binding)}
    {Γ : W2.Ctx} {mk : List Bool} (hw : WInv p s) (h : RenewSt s s')
    (hbs : ∀ j ∈ locIds bs, j < s.ctx.locals.size) (hc : Corr p s s.flow G cm bs Γ mk) :
    Corr p s' s'.flow G cm bs Γ mk := by
  have hce := h.ctx_eq
  have hsz := h.ext.size
  -- a dead holder stays dead: a renewal keeps a variable's origins and every existing ownership
  have hc' : CorrN p s s.flow G (DeadH p s s'.flow) (nuOf bs Γ) cm bs Γ mk :=
    hc.X_mono_on fun i hi hd => by
      obtain ⟨j, hj, hne, hlt, hub, hv, hdf⟩ := hd
      exact ⟨j, h.orig i j (hbs i hi) hlt hj (by rw [hv]; exact ⟨nofun, nofun⟩), hne, hlt, hub, hv,
        by unfold DeadF at hdf ⊢; rw [h.own j hlt]; exact hdf⟩
  -- the flow first, at `s` (whose locals the field locals are), then the state
  have h0 : CorrN p s s'.flow G (DeadH p s s'.flow) (nuOf bs Γ) cm bs Γ mk := by
    refine corr_flow_on (w := s'.ctx.locals.size) hc' (fun e => ?_) (fun j hj => h.own j (hbs j hj))
      (fun j hj y hy _ hK => ?_) (fun y r _ n _ hν => ?_) (FieldOwnKeep.of_lt h.own)
    · have := (hw.frame _ e).1
      omega
    · have hy3 : y < s.ctx.locals.size ∧ (s.ctx.locals.getD y default).kind ≠ .loan ∧
          (s.ctx.locals.getD y default).kind ≠ .variant := by
        rcases hK with hK | ⟨k, hk⟩
        · obtain ⟨h1, -, -, h4⟩ := hw.frame y hK
          exact ⟨h1, by rw [h4.1]; exact ⟨nofun, nofun⟩⟩
        · have hy' := nuOf_mem hk
          exact ⟨hbs y hy', by rw [CorrN.kindVar hc y hy']; exact ⟨nofun, nofun⟩⟩
      exact h.orig j y (hbs j hj) hy3.1 hy hy3.2
    · have := hbs _ (nuOf_mem hν)
      omega
  exact (CorrN.ext h.ext (by rw [hce]) (by rw [hce]) h0 (by rw [hce]; exact ⟨rfl, rfl, rfl, rfl⟩)).X_mono
    fun _ hd => hd.of_get h.ext.same fun _ _ hj => by rw [h.binds]; exact hj

end KW.Refine
