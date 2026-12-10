/-
The entry join (`keepEntered`, decision 344): an entry adds to each entered instance's node what
its origins reach. It is no identity even on W₂: entering `c` of
`with a = A { with b = B[a] { with c = C[b] { … } } }` adds `a`'s node to `c`'s origins, which
named only `b`'s. It only grows origin lists (`JoinF`), and the refinement reads origins by
membership alone, so it follows weir's run, join and all (decision 2490).
-/
module

public import KW.Refine.Rel
public import KW.Refine.Inert

@[expose] public section

namespace KW.Refine
open KW.Check

/-- `F` is flow `f` with each node's origins grown by a suffix: ownership, stores, deadness and
owners as they were. -/
structure JoinF (f F : Flow) : Prop where
  owned : F.owned = f.owned
  stores : F.stores = f.stores
  dead : F.dead = f.dead
  owners : F.owners = f.owners
  orig : ∀ i, f.orig i <+: F.orig i

theorem JoinF.refl (f : Flow) : JoinF f f := ⟨rfl, rfl, rfl, rfl, fun _ => List.prefix_refl _⟩

theorem JoinF.trans {a b c : Flow} (h1 : JoinF a b) (h2 : JoinF b c) : JoinF a c :=
  ⟨h2.owned.trans h1.owned, h2.stores.trans h1.stores, h2.dead.trans h1.dead,
    h2.owners.trans h1.owners, fun i => (h1.orig i).trans (h2.orig i)⟩

theorem JoinF.mem {f F : Flow} (h : JoinF f F) {i x : Nat} (hx : x ∈ f.orig i) : x ∈ F.orig i :=
  (h.orig i).subset hx

theorem JoinF.get {f F : Flow} (h : JoinF f F) (i : Nat) : F.get i = f.get i := by
  simp only [Flow.get, h.owned]

theorem JoinF.owner {f F : Flow} (h : JoinF f F) (i : Nat) : F.owner i = f.owner i := by
  simp only [Flow.owner, h.owners]

theorem joinF_setOrig {f : Flow} {i : Nat} {os : List Nat} (h : f.orig i <+: os) :
    JoinF f (f.setOrig i os) := by
  refine ⟨rfl, rfl, rfl, rfl, fun j => ?_⟩
  show f.origins.getD j [] <+: (setAt f.origins i os []).getD j []
  rw [getD_setAt]
  by_cases hj : j = i
  · subst hj; rw [ite_eq_left rfl]; exact h
  · rw [ite_eq_right hj]; exact List.prefix_refl _

/-- `s'` is `s` but for a flow whose origins grew (`JoinF`). -/
structure Joined (s s' : St) : Prop where
  eq : s' = { s with flow := s'.flow }
  flow : JoinF s.flow s'.flow

theorem Joined.refl (s : St) : Joined s s := ⟨rfl, JoinF.refl _⟩

theorem Joined.trans {a b c : St} (h1 : Joined a b) (h2 : Joined b c) : Joined a c := by
  refine ⟨?_, h1.flow.trans h2.flow⟩
  rw [h2.eq, h1.eq]

theorem Joined.same {s s' : St} (h : Joined s s') :
    s'.ctx = s.ctx ∧ s'.aborted = s.aborted ∧ s'.diags = s.diags ∧ Keeps s s' := by
  rw [h.eq]
  exact ⟨rfl, rfl, rfl, keeps_triv rfl rfl rfl rfl rfl rfl rfl⟩

theorem Joined.ctx {s s' : St} (h : Joined s s') : s'.ctx = s.ctx := h.same.1
theorem Joined.aborted {s s' : St} (h : Joined s s') : s'.aborted = s.aborted := h.same.2.1
theorem Joined.keeps {s s' : St} (h : Joined s s') : Keeps s s' := h.same.2.2.2
theorem Joined.quiet {s s' : St} (h : Joined s s') : Quiet s s' := h.same.2.2.1

/-- `Same` but for a flow whose origins grew: what an entry leaves (`entryCheck`). -/
structure SameJ (s s' : St) : Prop where
  keeps : Keeps s s'
  ctx : s'.ctx = s.ctx
  flow : JoinF s.flow s'.flow
  aborted : s'.aborted = s.aborted

theorem Same.sameJ {s s' : St} (h : Same s s') : SameJ s s' :=
  ⟨h.keeps, h.ctx, h.flow ▸ JoinF.refl _, h.aborted⟩

theorem Joined.sameJ {s s' : St} (h : Joined s s') : SameJ s s' :=
  ⟨h.keeps, h.ctx, h.flow, h.aborted⟩

theorem SameJ.refl (s : St) : SameJ s s := (Same.refl s).sameJ

theorem SameJ.trans {a b c : St} (h1 : SameJ a b) (h2 : SameJ b c) : SameJ a c :=
  ⟨h1.keeps.trans h2.keeps, h2.ctx.trans h1.ctx, h1.flow.trans h2.flow, h2.aborted.trans h1.aborted⟩

theorem SameJ.same_right {a b c : St} (h1 : SameJ a b) (h2 : Same b c) : SameJ a c :=
  h1.trans h2.sameJ

theorem SameJ.joined_right {a b c : St} (h1 : SameJ a b) (h2 : Joined b c) : SameJ a c :=
  h1.trans h2.sameJ

/-- `SameJ a b` from a chain of `Same`, `Joined` and `SameJ` hypotheses ending at `b`, walked
back from `b`. -/
syntax "samej_tac" : tactic
macro_rules
  | `(tactic| samej_tac) => `(tactic| first
      | exact SameJ.refl _
      | assumption
      | exact Same.sameJ (by assumption)
      | exact Joined.sameJ (by assumption)
      | (refine SameJ.same_right ?_ (by assumption); samej_tac)
      | (refine SameJ.joined_right ?_ (by assumption); samej_tac)
      | (refine SameJ.trans ?_ (by assumption); samej_tac))

/-! ## Actions that only grow origins -/

/-- An action that only grows origins, from every state. -/
def Grows {α} (m : Check.M α) : Prop := ∀ s, Joined s (m.run s).2

section
variable {α β : Type}

theorem grows_pure (a : α) : Grows (pure a : Check.M α) := fun s => Joined.refl s
theorem grows_bind {x : Check.M α} {f : α → Check.M β} (hx : Grows x) (hf : ∀ a, Grows (f a)) :
    Grows (x >>= f) := fun s => (hx s).trans (hf (x.run s).1 (x.run s).2)
theorem grows_forIn {γ : Type} {xs : List γ} {init : β} {f : γ → β → Check.M (ForInStep β)}
    (h : ∀ a b, Grows (f a b)) : Grows (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact grows_pure _
  | cons a xs ih =>
    simp only [List.forIn_cons]
    refine grows_bind (h a init) fun r => ?_
    cases r with
    | done b => exact grows_pure _
    | yield b => exact ih
end

/-- The entry join grows origins: each entered node's by what its origins reach. -/
theorem grows_keepEntered (h : Eff) : Grows (keepEntered h) := by
  unfold keepEntered
  refine grows_bind (fun s => Joined.refl s) fun cs => grows_forIn fun x _ => ?_
  intro s
  obtain ⟨_, ci⟩ := x
  dsimp only
  split
  · split
    · exact Joined.refl _
    · simp only [origins, reach, getFlow, bind, StateT.bind, pure, StateT.pure, get, getThe,
        MonadStateOf.get, StateT.get, StateT.run, modifyFlow, modify, modifyGet,
        MonadStateOf.modifyGet]
      split
      · exact ⟨rfl, joinF_setOrig (List.prefix_append _ _)⟩
      · exact Joined.refl _
  · exact Joined.refl _

/-! ## Actions that change nothing unless they report, but for the join -/

/-- A quiet run of `m` leaves the state as it was but for grown origins. -/
def NoOpJ {α} (m : Check.M α) : Prop := ∀ s, Fr m ∧ (Quiet s (m.run s).2 → Joined s (m.run s).2)

section
variable {α β : Type}

theorem NoOp.noopJ {m : Check.M α} (h : NoOp m) : NoOpJ m := fun s =>
  ⟨(h s).1, fun hq => by rw [(h s).2 hq]; exact Joined.refl s⟩

theorem noopJ_bind {x : Check.M α} {f : α → Check.M β} (hx : NoOpJ x) (hf : ∀ a, NoOpJ (f a)) :
    NoOpJ (x >>= f) := by
  intro s
  have frx : Fr x := (hx s).1
  have frf : ∀ a, Fr (f a) := fun a => (hf a s).1
  refine ⟨fr_bind frx frf, fun hq => ?_⟩
  have k1 := frx s
  have k2 := frf (x.run s).1 (x.run s).2
  have e1 : (x.run s).2.diags = s.diags := prefix_eq_of k1.diags k2.diags hq
  have hs : Joined s (x.run s).2 := (hx s).2 e1
  change Joined s ((f (x.run s).1).run (x.run s).2).2
  have hq' : Quiet (x.run s).2 ((f (x.run s).1).run (x.run s).2).2 := by
    show _ = _
    rw [e1]; exact hq
  exact hs.trans ((hf (x.run s).1 (x.run s).2).2 hq')
end

theorem noopJ_entryCheck (h a l) : NoOpJ (entryCheck h a l) := by
  unfold entryCheck
  refine noopJ_bind (fun s => ⟨fr_keepEntered h, fun _ => grows_keepEntered h s⟩) fun _ => ?_
  exact NoOp.noopJ (noop_entryLoans h a l)

theorem noopJ_lendCheck (w l) : NoOpJ (lendCheck w l) := by
  unfold lendCheck
  refine noopJ_bind (NoOp.noopJ noop_getCtx) fun c => ?_
  have tail : NoOpJ (do
      let cs ← scopeCaps
      entryCheck { enters := cs.filterMap fun (_, ci) =>
        if ci.state.any c.instStates.contains then some ci.uid else none } [] l) :=
    noopJ_bind (NoOp.noopJ noop_scopeCaps) fun _ => noopJ_entryCheck _ _ _
  dsimp only
  split
  · exact noopJ_bind (NoOp.noopJ (by no_tac)) fun _ => tail
  · exact tail

/-- An entry leaves what `Same` keeps but for grown origins. -/
theorem sameJ_entryCheck (h a l) (s : St) : SameJ s ((entryCheck h a l).run s).2 := by
  change SameJ s ((entryLoans h a l).run ((keepEntered h).run s).2).2
  exact (grows_keepEntered h s).sameJ.trans (inert_entryLoans h a l _).sameJ

end KW.Refine
