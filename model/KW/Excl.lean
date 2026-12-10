/-
R-Loan's exclusivity kernel on the machine (docs/research/excl-kernel.md, round r8100).

The note states R-Loan as a loan typing `ExclOK` (twelve clauses, E1–E12) and the machine
invariant it guarantees, `ExclInv`, aliasing xor mutation in two halves:
- the shared half, `FrozenOK` on every live shared borrow (decision 6510), with handler state's
  half played by the receiver-loan check (an instance's clause-entry count stands for a tag);
- the exclusive half, every other live borrow of storage overlapping an `&mut`'s taken through
  its loan, over per-borrow tags (`Access.via`, a fresh child at each borrow and each copy of an
  `&mut`, and the tag tree `State.parent`; docs/research/per-borrow-tags.md, round r8400 spike):
  `ExclInvExcl`, stated over the borrows a liveness predicate names (the configuration typing's,
  once it carries the tags).

This file states the half the machine already carries, observably (`ExclInvShared`), and the
soundness statement over a judgement (`ExclSoundFor`). `ExclSound` is that statement for
`KW.check`; once `ExclOK` is a Lean judgement the target is `ExclSoundFor ExclOK` together with
`check p = [] → ExclOK p`. Two consequences are proved: the shared half holds on every program
`check₂` accepts in W₄ (`exclSound_w4`, from `w4_sound`), the base case the `&mut` widening
extends, and `KernelSound` gives `ExclSound`.
-/
module

public import KW.Soundness.Step

@[expose] public section

namespace KW.Excl

open KW.Soundness W2

/-- The shared and state halves of `ExclInv` on a state, as the machine observes them: no
frozen-referent hit is noted (`FrozenOK` on every live shared borrow keeps every walk calm,
decision 6510), and no step from the state is stuck on receiver-loan (no borrow of an exclusive
instance's state is used across an entry of the instance, `EpochOK`). -/
def ExclInvShared (s : State) : Prop :=
  s.frozen = none ∧ ∀ d l, step s ≠ .stuck .receiverLoan d l

/-- The writes logged after write stamp `ep`, newest first, each with the tag it went through
(`stampWrite`: `writes` and `writeVia` are aligned). -/
def writesViaAfter (s : State) (ep : Nat) : List (Loc × Nat) :=
  (s.writes.zip s.writeVia).take (s.writes.length - ep)

/-- Tags `t` and `u` are related in the tag tree: one descends from the other (ExclKernel's
"taken through", either way: a reborrow's source stays live, unusable until the reborrow ends). -/
def Related (par : List Nat) (t u : Nat) : Prop :=
  descends par t u u = true ∨ descends par u t t = true

/-- Storage `ExclInv` exempts (E2): handler state, whose exclusive half receiver-loan plays, and a
region cell or pool node, past a handle every copy of which may write. -/
def HandleStorage (s : State) (l : Loc) : Prop :=
  (∃ i f, l.root = .field i f) ∨ ∃ o ob, l.root = .box o ∧ s.objs[o]? = some ob ∧ ob.ty = cellTy

/-- The exclusive half of `ExclInv` over the borrows `live` names (`live l a w`: a live
`Value.ref l a w`; the configuration typing's, `OsLive`, once `Store` carries `parent` and
`writeVia`): an `&mut` made in no handle's storage, outside it, (1) is related in the tag tree to
every other live borrow meeting its place, and (2) every write since its epoch meeting its place
went through a descendant of its tag. -/
def ExclInvExcl (live : Loc → Access → Bool → Prop) (s : State) : Prop :=
  ∀ l₁ a₁, live l₁ a₁ true → a₁.past = .no → ¬ HandleStorage s l₁ →
    (∀ l₂ a₂ w₂, live l₂ a₂ w₂ → a₂.past = .no → ¬ HandleStorage s l₂ → l₁.meets l₂ = true →
      Related s.parent a₁.via a₂.via) ∧
    ∀ w t, (w, t) ∈ writesViaAfter s a₁.epoch → w.meets l₁ = true →
      descends s.parent a₁.via t t = true

/-- `ExclInv`: both halves, the exclusive one over the borrows `live` names. -/
def ExclInv (live : Loc → Access → Bool → Prop) (s : State) : Prop :=
  ExclInvShared s ∧ ExclInvExcl live s

/-- The exclusivity soundness statement over a judgement `J` (`ExclOK` once it is one): every
state a program `J` admits reaches keeps `ExclInvShared`. -/
def ExclSoundFor (J : Program → Prop) : Prop :=
  ∀ p, J p → ∀ s, Reach p s → ExclInvShared s

/-- The statement for `KW.check`, the transcription of `weir check`: stated, not proved, as
`KernelSound` is, of which it is a consequence (`exclSound_of_kernelSound`). -/
def ExclSound : Prop := ExclSoundFor fun p => KW.check p = []

/-- A program that never gets stuck keeps the observable halves on every reachable state. -/
theorem exclInvShared_of_neverStuck {p : Program} (h : NeverStuck p) {s : State}
    (hr : Reach p s) : ExclInvShared s := by
  obtain ⟨hs, hf, -⟩ := h s hr
  refine ⟨hf, fun d l he => hs ?_⟩
  rw [he]
  trivial

/-- The shared and state halves hold on every program `check₂` accepts in W₄ (`w4_sound`). -/
theorem exclSound_w4 : ExclSoundFor fun p => ∃ C, check₂ p C = true ∧ W4.inW4 p = true := by
  rintro p ⟨C, hc, hw⟩ s hr
  exact exclInvShared_of_neverStuck (w4_sound hc hw) hr

/-- `KernelSound` gives `ExclSound`. -/
theorem exclSound_of_kernelSound (h : KernelSound) : ExclSound :=
  fun p hp _ hr => exclInvShared_of_neverStuck (h p hp) hr

/-! ## The wiring (H2: `Store` carries `acts`, `parent`, `writeVia`; docs/research/store-wiring.md)

With the tag part in the store the configuration typing reads, both halves the wiring is for are
statements about a `Store`, so they can sit where the typing already asks per-borrow facts
(`RealW`, `ExtR`, `EpochOK`). Stated here beside `Config` (`ConfigX`), not yet inside it: the
next round moves them in. `ConfigX`'s preservation (`step_configX`, and `reach_configX`,
`reach_exclInvExcl` from it) is parked on `r8400-store-wiring` (docs/research/store-wiring.md
"Stated, parked"). -/

/-- `HandleStorage` over a store. -/
def HandleStorageσ (σ : Store) (l : Loc) : Prop :=
  (∃ i f, l.root = .field i f) ∨ ∃ o ob, l.root = .box o ∧ σ.objs[o]? = some ob ∧ ob.ty = cellTy

/-- `writesViaAfter` over a store. -/
def writesViaAfterσ (σ : Store) (ep : Nat) : List (Loc × Nat) :=
  (σ.writes.zip σ.writeVia).take (σ.writes.length - ep)

/-- `ExclInvExcl` over a store: what H2 makes a statement of the configuration typing. -/
def ExclInvExclσ (live : Loc → Access → Bool → Prop) (σ : Store) : Prop :=
  ∀ l₁ a₁, live l₁ a₁ true → a₁.past = .no → ¬ HandleStorageσ σ l₁ →
    (∀ l₂ a₂ w₂, live l₂ a₂ w₂ → a₂.past = .no → ¬ HandleStorageσ σ l₂ → l₁.meets l₂ = true →
      Related σ.parent a₁.via a₂.via) ∧
    ∀ w t, (w, t) ∈ writesViaAfterσ σ a₁.epoch → w.meets l₁ = true →
      descends σ.parent a₁.via t t = true

/-- The state's `ExclInvExcl` is its store's: the store carries every field it reads. -/
theorem exclInvExcl_store {live : Loc → Access → Bool → Prop} {s : State} {g : Ghost} :
    ExclInvExcl live s ↔ ExclInvExclσ live (s.store g) :=
  Iff.rfl

/-- X2 on one value (beside `FrozenOK` in `EpochOK`, and in `MutW` for a value in flight): an
`&mut` made in no handle's storage, outside it, was written since its epoch only through a
descendant of its tag. Read by no theorem yet: the interface the wiring round proves against. -/
def ExclW (σ : Store) (v : Value) : Prop :=
  ∀ l a, v = .ref l a true → a.past = .no → ¬ HandleStorageσ σ l →
    ∀ w t, (w, t) ∈ writesViaAfterσ σ a.epoch → w.meets l = true →
      descends σ.parent a.via t t = true

/-- The borrows a context names live (`live` of `ExclInvExcl`): a borrow local whose origins are
live (`OsLive`, the checker's kills and prunes: E3–E5 end a loan by making its origins stale),
its cell holding the borrow. -/
def LiveIn (σ : Store) (Γ : Ctx) (env : Env) (l : Loc) (a : Access) (wr : Bool) : Prop :=
  ∃ n r c cell, Γ.ent n = some (.ref r) ∧ OsLive Γ.length r.os ∧ envAt env n = some (.cell c) ∧
    σ.cells[c]? = some cell ∧ cell.val = some (.ref l a wr)

/-- The handing invariant's per-borrow half (E11): a borrow of `l` tagged `via` that meets the
referent of a live `noalias` writing activation (an `&mut` parameter's) descends from its tag. -/
def NaSafe (σ : Store) (l : Loc) (via : Nat) : Prop :=
  ∀ a ∈ σ.acts, a.readonly = false → l.meets a.loc = true → descends σ.parent a.tag via via = true

/-- Every borrow of a chain from `v : t` is `NaSafe` (what `ExtR`'s hop arms would ask). -/
def ChainSafe (σ : Store) : Ty → Value → Prop
  | .ref u, .ref l ep _ => NaSafe σ l ep.via ∧ ∀ v, LocHolds σ l v → ChainSafe σ u v
  | _, _ => True

/-- The handing invariant on a context: every live borrow local holding a parameter's referent
(`OuterIn`, `ExtOK`'s chains) is `ChainSafe`. It discharges `NaBased` for a read through an `&`
parameter (docs/research/mut-operands-slice.md §3.1, third case). -/
def HandAt (σ : Store) (Γ : Ctx) (env : Env) : Prop :=
  ∀ n r c cell v, Γ.ent n = some (.ref r) → OsLive Γ.length r.os → OuterIn r.os →
    envAt env n = some (.cell c) → σ.cells[c]? = some cell → cell.val = some v →
    ChainSafe σ r.ty v

/-- `Config`'s arm for the running context `Γ`, `env`, `w` and the ghost `g`. -/
def CfgAt (p : Program) (C : Cert) (s : State) (g : Ghost) (Γ : Ctx) (env : Env) (w : Nat) :
    Prop :=
  match s.mode with
  | .eval e env' =>
    env' = env ∧ ∃ Γk o n, RealW p C (s.store g) Γ env w ∧ EnvOK w env ∧ w ≤ s.cells.length ∧
      n ≤ s.insts.length ∧ FinOK Γ env n s.k ∧
      chk p C Γ e = some o ∧ (o.ty ≠ .never → Ctx.Le p o.ctx Γk) ∧
      KTy p C (s.store g) Γk env o.ty o.os o.ab w n s.k ∧
      AbOK p C (s.store g) o.arr Γ env w n s.k ∧
      CodeOK p C (s.store g) Γ env s.k e ∧ SusOK (s.store g) Γ env s.k ∧ Ctx.Bnd Γ
  | .ret v =>
    ∃ T os ab n, RealW p C (s.store g) Γ env w ∧ EnvOK w env ∧ w ≤ s.cells.length ∧
      n ≤ s.insts.length ∧ FinOK Γ env n s.k ∧
      ValW p (s.store g) Γ env w v T os ∧ KTy p C (s.store g) Γ env T os ab w n s.k
  | .unwind u =>
    PayOK p C (s.store g) u ∧ ∃ n, RealW p C (s.store g) Γ env w ∧ EnvOK w env ∧
      w ≤ s.cells.length ∧ n ≤ s.insts.length ∧ FinOK Γ env n s.k ∧
      UTy p C (s.store g) u.target Γ env w n s.k

/-- `Config` is `CfgAt` for some running context. -/
theorem config_iff_cfgAt {p : Program} {C : Cert} {s : State} :
    Config p C s ↔ ∃ g Γ env w, CfgAt p C s g Γ env w := by
  unfold Config CfgAt
  generalize s.mode = m
  constructor
  · rintro ⟨g, h⟩
    cases m with
    | eval e env =>
      obtain ⟨Γ, Γk, o, w, n, h⟩ := h
      exact ⟨g, Γ, env, w, rfl, Γk, o, n, h⟩
    | ret v =>
      obtain ⟨Γ, env, T, os, ab, w, n, h⟩ := h
      exact ⟨g, Γ, env, w, T, os, ab, n, h⟩
    | unwind u =>
      obtain ⟨hp, Γ, env, w, n, h⟩ := h
      exact ⟨g, Γ, env, w, hp, n, h⟩
  · rintro ⟨g, Γ, env, w, h⟩
    refine ⟨g, ?_⟩
    cases m with
    | eval e env' =>
      obtain ⟨rfl, Γk, o, n, h⟩ := h
      exact ⟨Γ, Γk, o, w, n, h⟩
    | ret v =>
      obtain ⟨T, os, ab, n, h⟩ := h
      exact ⟨Γ, env, T, os, ab, w, n, h⟩
    | unwind u =>
      obtain ⟨hp, n, h⟩ := h
      exact ⟨hp, Γ, env, w, n, h⟩

/-- The configuration typing with both halves the wiring is for: the running context hands no
live writing activation's referent but through its tag (`HandAt`), and its live borrows keep
`ExclInvExcl` (`LiveIn`). The proof round makes this `WfState.config`. -/
def ConfigX (p : Program) (C : Cert) (s : State) : Prop :=
  ∃ g Γ env w, CfgAt p C s g Γ env w ∧ HandAt (s.store g) Γ env ∧
    ExclInvExclσ (LiveIn (s.store g) Γ env) (s.store g)

/-- The initial state: `main`'s context has no borrow local and no activation. -/
theorem initial_configX {p : Program} {C : Cert} {forced : List Bool} {s : State}
    (hck : check₂ p C = true) (hf : Frag p) (h : initial p forced = .ok s) : ConfigX p C s := by
  obtain ⟨g, Γ, env, w, hc⟩ := config_iff_cfgAt.mp (initial_wf hck hf h).config
  have hcells : s.cells = [] := by
    unfold initial at h
    split at h
    · contradiction
    unfold initialMain at h
    cases hfind : findFn p "main" with
    | none => simp [hfind] at h
    | some main =>
      simp only [hfind, bind, Except.bind] at h
      split at h
      · contradiction
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      rfl
  refine ⟨g, Γ, env, w, hc, fun _ _ _ cell _ _ _ _ _ hcell _ => ?_,
    fun _ _ ⟨_, _, _, cell, _, _, _, hcell, _⟩ => ?_⟩ <;>
    simp [State.store, hcells] at hcell

end KW.Excl
