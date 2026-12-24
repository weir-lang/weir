/-
Weir's write `*b = v` through a local (S2b, decision 3522; `Check.chkKind`'s `.assign … (.deref r)`
arm at `r = .var b`, after the value): `writeEndsLoans` renews the loans in force (`RenewSt`, as
for `x = v`), `noteWrite` does nothing with no footprint in force (`MutFree`), the type checks
change nothing quietly, `storePlace` only adds origins (`storeGain`), `retireVariantsBy` renames
variant nodes but in the writer's origins and those of holders that cannot borrow into the written
type (`renameOriginBut`, `RenewSt`), and `ownsCont`'s `setOwner` only changes owners: the whole
write is a renewal of the state after the value
(`qs_asgDTail`), which keeps what the frame statements ask (`Ctl`, `WInv`, `Keep`, `StaleK`,
`FrLive`). A use of `b` for a local of a dead frame node reports (`qs_asgDTail_dead`).
-/
module

public import KW.Refine.NStCases

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding Local LKind Flow CTy)

/-! ## The write -/

/-- Weir's `.assign l (.deref (.var b)) rhs` after its value `i` (`Check.chkKind`'s `.assign` arm
at a `.deref` place, and its `return`), program `p`. -/
def asgDTail (p : Program) (l : Nat) (b : String) (rhs : Expr) (i : Check.Info) :
    Check.M Check.Info := do
  let os ← Check.storeEndsLoans (.deref (.var b)) i l
  let i := { i with origins := os }
  Check.noteWrite (.deref (.var b)) .all
  let (pt, _) ← Check.placeTy (.deref (.var b)) l
  Check.expectTy pt i.ty rhs.line
  if Check.mustDestroy p pt then Check.err "W-ExplicitDrop" l
  Check.asgRelease p true pt (.deref (.var b)) none l
  if !i.origins.isEmpty then Check.storePlace (.deref (.var b)) (.var b) pt i.origins l
  if Check.holdsVariant p pt then
    Check.retireVariantsBy (← Check.placeStorage (.deref (.var b)))
      (← Check.placeWriter (.var b)) pt (.deref (.var b))
  let (bt, _) ← Check.placeTy (.var b) l
  match bt with
  | .err => pure ()
  | .refMut _ => if ← Check.derefFrozen (.var b) then Check.err "W-Type" l
  | .gen .. => pure ()
  | _ => Check.err "W-Type" l
  if Check.ownsCont p i.ty then
    if Check.placeSelfRooted (.var b) && (← Check.getCtx).clause.isSome then
      Check.ownCheck i.owner rhs.line
    else if let some x := Check.placeRoot (.var b) then
      if let some id ← Check.lookupLocal x then
        Check.modifyFlow fun f => f.setOwner id ((f.owner id).join i.owner)
  return { ty := .unit, eff := i.eff }

/-- `chkKind`'s write through a local: the value, then `asgDTail`. -/
theorem chkKind_assign_deref (n l : Nat) (b : String) (rhs : Expr) :
    Check.chkKind (n + 1) (.assign l (.deref (.var b)) rhs) =
      (Check.prog >>= fun p =>
        Check.withLater [b] (Check.chkExpr n rhs) >>= asgDTail p l b rhs) := by
  simp only [Check.chkKind, Check.placeHasGen, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]
  rfl

theorem fr_asgDTail (p : Program) (l : Nat) (b : String) (rhs : Expr) (i : Check.Info) :
    Fr (asgDTail p l b rhs i) := by
  unfold asgDTail; fr_tac
fr_register fr_asgDTail

/-! ## Steps that change nothing quietly -/

theorem noop_movedUse (x t l) : NoOp (Check.movedUse x t l) := by
  unfold Check.movedUse; no_tac
no_register noop_movedUse

theorem noop_selfFieldsHere (l : Nat) : ∀ fs, NoOp (Check.selfFieldsHere l fs)
  | [] => by rw [Check.selfFieldsHere]; no_tac
  | (_, _) :: rest => by
    have ih := noop_selfFieldsHere l rest
    rw [Check.selfFieldsHere]; no_tac
no_register noop_selfFieldsHere

set_option maxHeartbeats 2000000 in
theorem noop_placeTy (q : Place) (l : Nat) : NoOp (Check.placeTy q l) := by
  induction q with
  | deref r ih => rw [Check.placeTy]; no_tac
  | field r f ih => rw [Check.placeTy]; no_tac
  | _ => rw [Check.placeTy]; no_tac <;> simp_all

theorem noop_placeStorage (q : Place) : NoOp (Check.placeStorage q) := by
  unfold Check.placeStorage; no_tac

theorem noop_placeWriter (r : Place) : NoOp (Check.placeWriter r) := by
  unfold Check.placeWriter; no_tac

theorem noop_inHandleTarget (q : Place) : NoOp (Check.inHandleTarget q) := by
  induction q with
  | deref r ih => rw [Check.inHandleTarget]; no_tac
  | field r f ih => rw [Check.inHandleTarget]; no_tac
  | _ => rw [Check.inHandleTarget] <;> first | (intros; simp_all; done) | no_tac

theorem asgD_noop_ownCheck (o : Check.Owner) (l : Nat) : NoOp (Check.ownCheck o l) := by
  unfold Check.ownCheck; no_tac

/-- `qs_noop` for any value. -/
theorem qs_noopA {α} {m : Check.M α} {s : St} {P : α → St → Prop} (hm : NoOp m)
    (h : ∀ a, P a s) : QS m s P :=
  qs_noop hm (h _)

/-- `noteWrite` with no footprint in force (`MutFree`) does nothing. -/
theorem qs_noteWrite_nil {q : Place} {ft : Check.Footprint} {s : St} {P : Unit → St → Prop}
    (hf : s.ctx.foots = []) (h : P () s) : QS (Check.noteWrite q ft) s P := by
  unfold Check.noteWrite
  qs_bindc; apply qs_getCtx; intro _ _
  simp only [hf, List.isEmpty_nil, ite_true]
  exact qs_pure h

/-! ## Flow changes a renewal allows -/

/-- A flow change keeping the ownership and the dead mark and only growing origins keeps a
renewal. -/
theorem RenewSt.flow {s s1 : St} (h : RenewSt s s1) {f : Flow} (ho : f.owned = s1.flow.owned)
    (hd : f.dead = s1.flow.dead) (hg : ∀ j y, y ∈ s1.flow.orig j → y ∈ f.orig j) :
    RenewSt s { s1 with flow := f } := by
  obtain ⟨L, G, E, R, f0, e⟩ := h.st
  refine ⟨⟨L, G, E, R, f, by rw [e]⟩, ⟨h.ext.1, h.ext.2⟩, h.gens, fun j hj => ?_,
    fun j y hj hy hm hk => hg j y (h.orig j y hj hy hm hk), hd.trans h.dead, fun hz => ?_,
    fun j hj hj' => ?_⟩
  · show f.owned.getD j false = _
    rw [ho]; exact h.own j hj
  · show f.owned.size ≤ s1.ctx.locals.size
    rw [ho]; exact h.sz hz
  · show f.owned.getD j false = _
    rw [ho]; exact h.fresh j hj hj'

/-- An invariant of each step of a left fold holds of the fold. -/
theorem asgD_foldl_inv {α β : Type} (P : α → Prop) (g : α → β → α)
    (hg : ∀ a b, P a → P (g a b)) : ∀ (L : List β) (a : α), P a → P (L.foldl g a)
  | [], _, h => h
  | b :: L, a, h => asgD_foldl_inv P g hg L (g a b) (hg a b h)

/-- `storeGain` keeps the ownership and the dead mark, and only grows origins. -/
theorem storeGain_grows (p : Program) (c : Check.Ctx) (f : Flow) (hs : Check.Landed)
    (os : List Nat) (line : Nat) (again : List Nat × List Nat) (selves : List Nat) :
    (Check.storeGain p c f hs os line again selves).1.owned = f.owned ∧
    (Check.storeGain p c f hs os line again selves).1.dead = f.dead ∧
    ∀ j y, y ∈ f.orig j → y ∈ (Check.storeGain p c f hs os line again selves).1.orig j := by
  unfold Check.storeGain
  refine asgD_foldl_inv (fun (fb : Flow × Bool) => fb.1.owned = f.owned ∧ fb.1.dead = f.dead ∧
    ∀ j y, y ∈ f.orig j → y ∈ fb.1.orig j) _ ?_ _ _ ⟨rfl, rfl, fun _ _ h => h⟩
  rintro ⟨f1, bad⟩ ⟨h, ty⟩ ⟨h1, h2, h3⟩
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨h1, h2, h3⟩
    | refine ⟨h1, h2, fun j y hy => ?_⟩
      show y ∈ (Flow.setOrig _ _ _).orig j
      rw [Flow.orig_setOrig]
      split
      · rename_i hj; subst hj
        simp only [Check.uniq, List.mem_eraseDups, List.mem_append]
        exact Or.inl (h3 _ y hy)
      · exact h3 j y hy

theorem RenewSt.storeGain {s s1 : St} (h : RenewSt s s1) (p : Program) (c : Check.Ctx)
    (hs : Check.Landed) (os : List Nat) (line : Nat) (again : List Nat × List Nat)
    (selves : List Nat) :
    RenewSt s { s1 with flow := (Check.storeGain p c s1.flow hs os line again selves).1 } :=
  let g := storeGain_grows p c s1.flow hs os line again selves
  h.flow g.1 g.2.1 g.2.2

theorem RenewSt.setOwner {s s1 : St} (h : RenewSt s s1) (id : Nat) (o : Check.Owner) :
    RenewSt s { s1 with flow := s1.flow.setOwner id o } :=
  h.flow rfl rfl fun _ _ hy => hy

/-- `renameOriginBut` keeps every other origin. -/
theorem Flow.orig_renameOriginBut_mem {id g j y : Nat} {keep : List Nat} {f : Flow}
    (h : y ∈ f.orig j) (hy : y ≠ id) : y ∈ (Check.renameOriginBut id g keep f).orig j := by
  unfold Check.renameOriginBut Flow.orig at *
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx] at *
  cases hj : f.origins[j]? with
  | none => simp [hj] at h
  | some os =>
    simp only [hj, Option.getD_some, Option.map_some] at h ⊢
    split
    · simp [Check.uniq, List.mem_eraseDups]; exact Or.inl ⟨h, hy⟩
    · exact h

/-- Renaming a loan or variant node `l` but in some holders keeps every other origin. -/
theorem RenewSt.renameBut {s s1 : St} {l g : Nat} {keep : List Nat} (h : RenewSt s s1)
    (hl : (s.ctx.locals.getD l default).kind = .loan ∨ (s.ctx.locals.getD l default).kind = .variant) :
    RenewSt s { s1 with flow := Check.renameOriginBut l g keep s1.flow } := by
  obtain ⟨L, G, E, R, f, e⟩ := h.st
  refine ⟨⟨L, G, E, R, Check.renameOriginBut l g keep s1.flow, by rw [e]⟩, ⟨h.ext.1, h.ext.2⟩, h.gens,
    fun j hj => h.own j hj,
    fun j y hj hy ho hk => Flow.orig_renameOriginBut_mem (h.orig j y hj hy ho hk) ?_, h.dead, h.sz,
    fun j a b => h.fresh j a b⟩
  rintro rfl; rcases hl with hl | hl
  · exact hk.1 hl
  · exact hk.2 hl

/-- A write's `retireVariantsBut` with no footprint in force (`MutFree`): each target's variant
node, a variant-kind local (`WInv0.varK`), is renamed to its `replaced` node in every holder but
the writer (S2b). -/
theorem qs_retireVariantsBut_renew {ts keep : List Nat} {at_ : List (List Nat × List String)}
    {s s1 : St} (h1 : RenewSt s s1)
    (hf : s.ctx.foots = [])
    (hv : ∀ q ∈ s.ctx.variants, (s.ctx.locals.getD q.2 default).kind = .variant ∧
      q.2 < s.ctx.locals.size) :
    QS (Check.retireVariantsBut ts keep at_) s1 fun _ s' => RenewSt s s' := by
  have hf1 : s1.ctx.foots = [] := by rw [h1.ctx_eq]; exact hf
  unfold Check.retireVariantsBut Check.noteShapeWrite
  qs_bindc
  qs_bindc; apply qs_getCtx; intro _ _
  simp only [hf1, List.isEmpty_nil, ite_true]
  apply qs_pure; intro _ _
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_forIn_renew (RenewSt s)
    (fun _ _ => by fr_tac) ?_ s1 h1) fun _ s2 h2 _ _ => qs_pure h2)
  intro t _ s2 h2
  have hvar : s2.ctx.variants = s.ctx.variants := by obtain ⟨L, G, E, R, f, e⟩ := h2.st; rw [e]
  qs_bindc; apply qs_getCtx; intro _ _
  split
  · rename_i v hl
    rw [hvar] at hl
    have hk := (hv _ (asg_lookup_mem hl)).1
    qs_bindc; apply qs_getFlow; intro _ _
    qs_bindc
    refine qs_mono (qs_replacedNode h2) fun g s3 h3 _ _ => ?_
    qs_bindc; apply qs_modifyFlow; intro _ _
    exact qs_pure (h3.renameBut (.inr hk))
  · exact qs_pure h2

/-- `retireVariantsBy` is `retireVariantsBut` keeping, past the writer, the holders that cannot
borrow into the written type: a renewal as well. -/
theorem qs_retireVariantsBy_renew {ts keep : List Nat} {w : CTy} {q : Place} {s s1 : St}
    (h1 : RenewSt s s1)
    (hf : s.ctx.foots = [])
    (hv : ∀ q ∈ s.ctx.variants, (s.ctx.locals.getD q.2 default).kind = .variant ∧
      q.2 < s.ctx.locals.size) :
    QS (Check.retireVariantsBy ts keep w q) s1 fun _ s' => RenewSt s s' := by
  unfold Check.retireVariantsBy
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_getFlow; intro _ _
  exact qs_retireVariantsBut_renew h1 hf hv

/-- `regionStore` only adds origins to the region's binder: a renewal stays one. -/
theorem qs_regionStore_renew {r : String} {t : CTy} {os : List Nat} {fresh : Bool} {l : Nat}
    {s s1 : St} (h1 : RenewSt s s1) :
    QS (Check.regionStore r t os fresh l) s1 fun _ s' => RenewSt s s' := by
  unfold Check.regionStore
  repeat' (first | qs_bindc | qs_noopc | with_reducible (first | atom qs) |
    (with_reducible apply qs_pure) | (with_reducible intro _) | split | (dsimp only))
  all_goals first
    | exact h1
    | refine h1.flow rfl rfl fun j y hy => ?_
      show y ∈ (Flow.setOrig _ _ _).orig j
      rw [Flow.orig_setOrig]
      split
      · rename_i hj; subst hj
        simp only [Check.uniq, List.mem_eraseDups, List.mem_append]
        exact Or.inl hy
      · simpa only [Flow.orig_recordStores] using hy

/-- `storePlace` only adds origins (`storeGain`, `regionStore`): a renewal stays one. -/
theorem qs_storePlace_renew {q r : Place} {t : CTy} {os : List Nat} {l : Nat} {s s1 : St}
    (h1 : RenewSt s s1) : QS (Check.storePlace q r t os l) s1 fun _ s' => RenewSt s s' := by
  have := noop_storageCells q
  unfold Check.storePlace Check.storeOrigins
  repeat' (first | qs_bindc | qs_noopc | (exact qs_regionStore_renew h1) |
    with_reducible (first | atom qs) |
    (with_reducible apply qs_pure) | (with_reducible intro _) | split | (dsimp only))
  all_goals first | exact h1 | exact h1.storeGain _ _ _ _ _ _ _

/-- A renewal keeps the dead frame node dead and in what older locals' origins hold of it: the
frame node is no loan or variant node. -/
theorem RenewSt.staleK {p : Program} {s s' : St} (hw : WInv p s) (h : RenewSt s s') :
    StaleK s s' := fun f id hf hid hs => by
  obtain ⟨h1, -, -, h4⟩ := hw.frame f hf
  have hk : (s.ctx.locals.getD f default).kind ≠ .loan ∧
      (s.ctx.locals.getD f default).kind ≠ .variant := by
    rw [h4.1]; exact ⟨nofun, nofun⟩
  refine ⟨⟨?_, h.orig id f hid h1 hs.1.2 hk⟩, fun u F hF => hs.2 u F (by rw [← h.aborted]; exact hF)⟩
  rw [h.own f h1]; exact hs.1.1

/-! ## The whole write -/

/-- What a quiet write through `b` (from `s`, value `i`) tells of `b`: it is bound to a local
`id`, of type `&mut u` (or the error type, or a `Gen` handle, whose write is R-GenCheck's), `u` the
type `expectTy` compared the value's with, and no dead node is among what its origins reach at a
renewal of `s` (`placeTy`'s `checkDeps`). -/
def AsgDFacts (s : St) (b : String) (i : Check.Info) : Prop :=
  b ≠ "self" → (∃ id, ((binds s.ctx).find? (·.1 == b)).map (·.2) = some (.loc id)) ∧
    ∀ id, ((binds s.ctx).find? (·.1 == b)).map (·.2) = some (.loc id) →
    (∀ u, (s.ctx.locals.getD id default).ty = .refMut u →
      i.ty = .never ∨ i.ty = .fresh ∨ u.hasErr = true ∨ i.ty.hasErr = true ∨ u.same i.ty = true) ∧
    ((∃ u, (s.ctx.locals.getD id default).ty = .refMut u) ∨
      (s.ctx.locals.getD id default).ty = .err ∨
      ∃ r u, (s.ctx.locals.getD id default).ty = .gen r u) ∧
    ∃ s4, RenewSt s s4 ∧
      ∀ o ∈ s4.flow.reach (s4.flow.orig id), o ≠ id → DeadF s4.prog s4 s4.flow o = false

/-- The binding of a name is unique. -/
theorem asgD_lookup_eq {bs : List (String × Binding)} {b : String} {id id' : Nat}
    (h : (bs.find? (·.1 == b)).map (·.2) = some (.loc id))
    (h' : (bs.find? (·.1 == b)).map (·.2) = some (.loc id')) : id' = id := by
  rw [h] at h'; simp only [Option.some.injEq, Binding.loc.injEq] at h'; exact h'.symm

/-- `placeTy` of `*b` after a renewal: the pointee type of `b`'s `&mut` local. -/
theorem qs_asgD_pt {p : Program} {s s1 : St} {b : String} {l : Nat} (hw : WInv p s)
    (hr : RenewSt s s1) (hm : s1.mute = 0) :
    QS (Check.placeTy (.deref (.var b)) l) s1 fun r _ => b ≠ "self" → ∀ id,
      ((binds s.ctx).find? (·.1 == b)).map (·.2) = some (.loc id) →
      ∀ u, (s.ctx.locals.getD id default).ty = .refMut u → r.1 = u := by
  by_cases hx : b = "self"
  · exact fun _ hx' => absurd hx hx'
  refine qs_placeTy_deref hm (qs_mono (qs_placeTy_var hm hx
    (P := fun r s' => s' = s1 ∧ ∀ id, ((binds s.ctx).find? (·.1 == b)).map (·.2) = some (.loc id) →
      r.1 = (s.ctx.locals.getD id default).ty)
    fun id' hb' _ _ => ⟨rfl, fun id hb => ?_⟩) fun r s2 ⟨_, hr'⟩ _ => ?_)
  · rw [hr.binds] at hb'
    rw [asgD_lookup_eq hb hb']
    exact congrArg (·.ty) (hr.ext.getD (hw.bindSz id (find_loc_mem hb)))
  · refine ⟨fun u hu _ id hb u' hu' => ?_, fun hn _ id hb u' hu' => ?_,
      fun he _ id hb u' hu' => ?_⟩
    · have e := hr' id hb; rw [hu'] at e
      rcases hu with h | h | h | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [e] at h <;> cases h <;> rfl
    · have e := hr' id hb; rw [hu', hn] at e; cases e
    · have e := hr' id hb; rw [hu', he] at e; cases e

/-- `placeTy` of `b` after a renewal: `b`'s local's type, none of what its origins reach dead. -/
theorem qs_asgD_bt {p : Program} {s s4 : St} {b : String} {l : Nat} (hw : WInv p s)
    (hr4 : RenewSt s s4) :
    QS (Check.placeTy (.var b) l) s4 fun r s' => s' = s4 ∧ (b ≠ "self" →
      (∃ id, ((binds s.ctx).find? (·.1 == b)).map (·.2) = some (.loc id)) ∧ ∀ id,
      ((binds s.ctx).find? (·.1 == b)).map (·.2) = some (.loc id) →
      r.1 = (s.ctx.locals.getD id default).ty ∧
      ∀ o ∈ s4.flow.reach (s4.flow.orig id), o ≠ id → DeadF s4.prog s4 s4.flow o = false) := by
  by_cases hx : b = "self"
  · exact qs_mono (qs_noopA (P := fun _ s' => s' = s4) (noop_placeTy _ _) fun _ => rfl)
      fun _ _ h => ⟨h, fun hx' => absurd hx hx'⟩
  refine qs_placeTy_var (hr4.winv hw).mute hx fun id' hb' _ hd =>
    ⟨rfl, fun _ => ⟨⟨id', by rw [← hr4.binds]; exact hb'⟩, fun id hb => ?_⟩⟩
  rw [hr4.binds] at hb'
  rw [asgD_lookup_eq hb hb'] at hd ⊢
  exact ⟨congrArg (·.ty) (hr4.ext.getD (hw.bindSz id (find_loc_mem hb))), hd⟩

set_option maxHeartbeats 2000000 in
/-- Weir's write through a local after its value is a renewal of the state it starts in, gives
`()` with the value's effect, and tells `AsgDFacts` of `b`. -/
theorem qs_asgDTail_facts {p : Program} {s : St} {l : Nat} {b : String} {rhs : Expr}
    {i : Check.Info} (hw : WInv p s) :
    QS (asgDTail p l b rhs i) s fun r s' => r = { ty := .unit, eff := i.eff } ∧ RenewSt s s' ∧
      AsgDFacts s b i := by
  unfold asgDTail
  simp only [Check.asgRelease_free hw.mutFree.prog, pure_bind]
  refine qs_bind' (fr_storeEndsLoans _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_storeEndsLoans_renew hw.loanK) fun _ s1 ⟨hr, _⟩ _ _ => ?_)
  have hw1 := hr.winv hw
  have hm := hw1.mute
  refine qs_bind' (fr_noteWrite _ _) (fun _ => by fr_tac)
    (qs_noteWrite_nil hw1.mutFree.foots fun _ _ => ?_)
  refine qs_bind' (fr_placeTy _ _) (fun _ => by fr_tac)
    (qs_mono (qs_and (qs_noopA (P := fun _ s' => s' = s1) (noop_placeTy _ _) fun _ => rfl)
      (qs_asgD_pt (l := l) hw hr hm)) fun ⟨pt, _⟩ s1' ⟨hs1', hpt⟩ _ _ => ?_)
  subst s1'
  dsimp only at hpt ⊢
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_expectTy hm) fun _ s2 ⟨hs2, hex⟩ _ _ => ?_)
  subst s2
  refine qs_ite (fun _ => qs_err_bind hm fun _ => by fr_tac) (fun _ => ?_)
  refine qs_ite (fun _ => ?_) (fun _ => ?_)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_storePlace_renew hr) fun _ s3 hr3 _ _ => ?_)
  rotate_left
  have hr3 := hr
  all_goals
    refine qs_ite (fun _ => ?_) (fun _ => ?_)
    refine qs_bind' (fr_placeStorage _) (fun _ => by fr_tac)
      (qs_noopA (noop_placeStorage _) fun _ _ _ => ?_)
    refine qs_bind' (fr_placeWriter _) (fun _ => by fr_tac)
      (qs_noopA (noop_placeWriter _) fun _ _ _ => ?_)
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
      (qs_mono (qs_retireVariantsBy_renew hr3 hw.mutFree.foots hw.varK) fun _ s4 hr4 _ _ => ?_)
    rotate_left
    have hr4 := hr3
  all_goals
    refine qs_bind' (fr_placeTy _ _) (fun _ => by fr_tac)
      (qs_mono (qs_asgD_bt (l := l) hw hr4) fun ⟨bt, _⟩ s5 ⟨hs5, hbt⟩ _ _ => ?_)
    subst hs5
    have hm4 := (hr4.winv hw).mute
    have ho4 := asgD_noop_ownCheck i.owner rhs.line
    dsimp only at hbt
    have hfacts : (b ≠ "self" → ∀ id, ((binds s.ctx).find? (·.1 == b)).map (·.2) = some (.loc id) →
        (∃ u, (s.ctx.locals.getD id default).ty = .refMut u) ∨
          (s.ctx.locals.getD id default).ty = .err ∨
          ∃ r u, (s.ctx.locals.getD id default).ty = .gen r u) → AsgDFacts s b i :=
      fun h2 hx => ⟨(hbt hx).1, fun id hb => ⟨fun u hu => by rw [← hpt hx id hb u hu]; exact hex,
        h2 hx id hb, _, hr4, ((hbt hx).2 id hb).2⟩⟩
    have hcase : bt = .err ∨ (∃ t, bt = .refMut t) ∨ (∃ r t, bt = .gen r t) → b ≠ "self" → ∀ id,
        ((binds s.ctx).find? (·.1 == b)).map (·.2) = some (.loc id) →
        (∃ u, (s.ctx.locals.getD id default).ty = .refMut u) ∨
          (s.ctx.locals.getD id default).ty = .err ∨
          ∃ r u, (s.ctx.locals.getD id default).ty = .gen r u := fun h hx id hb => by
      rw [← ((hbt hx).2 id hb).1]
      rcases h with h | ⟨t, h⟩ | ⟨r, t, h⟩
      · exact .inr (.inl h)
      · exact .inl ⟨t, h⟩
      · exact .inr (.inr ⟨r, t, h⟩)
    cases bt
    case err =>
      have hF := hfacts (hcase (.inl rfl))
      refine qs_ite (fun _ => ?_) (fun _ => qs_pure ⟨rfl, hr4, hF⟩)
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_noopA noop_getCtx fun _ _ _ => ?_)
      refine qs_ite (fun _ => qs_bind' (by fr_tac) (fun _ => by fr_tac)
        (qs_noopA ho4 fun _ _ _ => qs_pure ⟨rfl, hr4, hF⟩)) (fun _ => ?_)
      split
      · refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
          (qs_noopA (noop_lookupLocal _) fun r _ _ => ?_)
        cases r
        · exact qs_pure ⟨rfl, hr4, hF⟩
        · exact qs_bind' (by fr_tac) (fun _ => by fr_tac)
            (qs_modifyFlow fun _ _ => qs_pure ⟨rfl, hr4.setOwner _ _, hF⟩)
      · exact qs_pure ⟨rfl, hr4, hF⟩
    case refMut =>
      have hF := hfacts (hcase (.inr (.inl ⟨_, rfl⟩)))
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
        (qs_noopA (noop_derefFrozen _) fun _ _ _ => ?_)
      refine qs_ite (fun _ => qs_err_bind hm4 fun _ => by fr_tac) (fun _ => ?_)
      refine qs_ite (fun _ => ?_) (fun _ => qs_pure ⟨rfl, hr4, hF⟩)
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_noopA noop_getCtx fun _ _ _ => ?_)
      refine qs_ite (fun _ => qs_bind' (by fr_tac) (fun _ => by fr_tac)
        (qs_noopA ho4 fun _ _ _ => qs_pure ⟨rfl, hr4, hF⟩)) (fun _ => ?_)
      split
      · refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
          (qs_noopA (noop_lookupLocal _) fun r _ _ => ?_)
        cases r
        · exact qs_pure ⟨rfl, hr4, hF⟩
        · exact qs_bind' (by fr_tac) (fun _ => by fr_tac)
            (qs_modifyFlow fun _ _ => qs_pure ⟨rfl, hr4.setOwner _ _, hF⟩)
      · exact qs_pure ⟨rfl, hr4, hF⟩
    case gen =>
      have hF := hfacts (hcase (.inr (.inr ⟨_, _, rfl⟩)))
      refine qs_ite (fun _ => ?_) (fun _ => qs_pure ⟨rfl, hr4, hF⟩)
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_noopA noop_getCtx fun _ _ _ => ?_)
      refine qs_ite (fun _ => qs_bind' (by fr_tac) (fun _ => by fr_tac)
        (qs_noopA ho4 fun _ _ _ => qs_pure ⟨rfl, hr4, hF⟩)) (fun _ => ?_)
      split
      · refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
          (qs_noopA (noop_lookupLocal _) fun r _ _ => ?_)
        cases r
        · exact qs_pure ⟨rfl, hr4, hF⟩
        · exact qs_bind' (by fr_tac) (fun _ => by fr_tac)
            (qs_modifyFlow fun _ _ => qs_pure ⟨rfl, hr4.setOwner _ _, hF⟩)
      · exact qs_pure ⟨rfl, hr4, hF⟩
    all_goals exact qs_err_bind hm4 fun _ => by fr_tac

/-- Weir's write through a local after its value is a renewal of the state it starts in, and
gives `()` with the value's effect. -/
theorem qs_asgDTail {p : Program} {s : St} {l : Nat} {b : String} {rhs : Expr} {i : Check.Info}
    (hw : WInv p s) :
    QS (asgDTail p l b rhs i) s fun r s' => r = { ty := .unit, eff := i.eff } ∧ RenewSt s s' :=
  qs_mono (qs_asgDTail_facts hw) fun _ _ h => ⟨h.1, h.2.1⟩

/-- A use of `b` for a local of a dead frame node reports: the write ends loans (`RenewSt`, which
keeps the local dead) and `placeTy` of `*b` runs `checkDeps` (`nst_placeTy`). -/
theorem qs_asgDTail_dead {p : Program} {s : St} {l : Nat} {b : String} {rhs : Expr}
    {i : Check.Info} {id f : Nat} (hw : WInv p s) (hd : DeadSt s b id f) :
    QS (asgDTail p l b rhs i) s fun _ _ => False := by
  unfold asgDTail
  simp only [Check.asgRelease_free hw.mutFree.prog, pure_bind]
  refine qs_bind' (fr_storeEndsLoans _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_storeEndsLoans_renew hw.loanK) fun _ s1 ⟨hr, _⟩ _ _ => ?_)
  have hw1 := hr.winv hw
  have hd1 := hd.stk (hr.ctl hw) (hr.staleK hw)
  refine qs_bind' (fr_noteWrite _ _) (fun _ => by fr_tac)
    (qs_noteWrite_nil hw1.mutFree.foots fun _ _ => ?_)
  exact qs_bind (fr_placeTy _ _) (fun _ => by fr_tac)
    (qs_mono (nst_placeTy hw1.mute hd1 (.deref (.var b)) (by simpa [derefVar] using hd.1) rfl)
      fun _ _ h => h.elim)

end KW.Refine
