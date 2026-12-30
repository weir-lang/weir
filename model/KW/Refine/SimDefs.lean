/-
The expression simulation's invariant (`Inv`) and what a quiet check of one expression
establishes (`Post`), relating `KW.Check`'s run to `KW.W2.chk` (core.md §9).
-/
module

public import KW.Refine.Spec
public import KW.Refine.Narrow
public import KW.Refine.FragFacts
public import KW.Refine.Shrinks
public import KW.Soundness.Defs

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy Summary Bound)

/-- Weir's level for the abort target the name `n` denotes: a capability's level, or for
`self` (an `abort(v)`) the clause's own `with`, one below the clause's base. -/
def NameLv (s : St) (n : String) (t : Int) : Prop :=
  (∃ ci, ((binds s.ctx).find? (·.1 == n)).map (·.2) = some (.cap ci) ∧ ci.level = t) ∨
  (n = "self" ∧ ∃ cl, s.ctx.clause = some cl ∧ t = cl.base - 1)

/-- An escape weir's edge for an abort point through the name `n` by ops `O` also takes: where
`n` is bound to a capability whose inline clause of an op of `O` aborts through what its instance
was given (`CapInfo.escapes`, R-Conform clause 3, decision 747), each such edge's level `t` with
its causes `fs`. -/
def EscLv (s : St) (n : String) (O : List String) (t : Int) (fs : Check.Fact) : Prop :=
  ∃ ci, ((binds s.ctx).find? (·.1 == n)).map (·.2) = some (.cap ci) ∧
    ∃ o ∈ O, ∃ ls, (o, ls) ∈ ci.escapes ∧ (t, fs) ∈ ls

/-- A level weir's edges for an abort point through `n` by ops `O` reach: its target, or an
escape's. -/
def ALv (s : St) (n : String) (O : List String) (t : Int) : Prop :=
  NameLv s n t ∨ ∃ fs, EscLv s n O t fs

/-- `ALv` reads only the bindings and the clause. -/
theorem ALv.of_eq {s s' : St} (hb : binds s'.ctx = binds s.ctx) (hc : s'.ctx.clause = s.ctx.clause)
    {n : String} {O : List String} {t : Int} : ALv s' n O t ↔ ALv s n O t := by
  unfold ALv EscLv NameLv
  rw [hb, hc]

theorem ALv.name {s : St} {n : String} {O : List String} {t : Int} (h : NameLv s n t) : ALv s n O t :=
  .inl h

/-- Locals only get added. -/
structure LocExt (s s' : St) : Prop where
  size : s.ctx.locals.size ≤ s'.ctx.locals.size
  same : ∀ (id : Nat) (l : Local), s.ctx.locals[id]? = some l → s'.ctx.locals[id]? = some l

/-- The abort paths recorded so far are only joined with more (weir's `mergeAborted`, quiet): a
live one stays live, its ownership only shrinks, and not at all for a local that must be
destroyed, and its origins only grow (decision 2482). A dead record (a `!` guard's run on a
crossing abort) is no path: a join with it is the other side (`mergePaths`). -/
def AbExt (p : Program) (s s' : St) : Prop :=
  ∀ t F, s.aborted.lookup t = some F → ∃ F', s'.aborted.lookup t = some F' ∧
    (F.dead = false → F'.dead = false ∧ (∀ id, F'.get id = true → F.get id = true) ∧
      (∀ (id : Nat) (l : Local), s.ctx.locals[id]? = some l → Check.mustDestroy p l.ty = true →
        F'.get id = F.get id) ∧
      ∀ id x, x ∈ F.orig id → x ∈ F'.orig id)

/-- Weir's dead frame node `f` (a `raise` clause's, which `chkClause` creates unowned) on flow `F`:
unowned, and in what local `id` holds in its origins (a borrow parameter's, `setOrig id [frame]`). -/
def StaleF (F : Flow) (f id : Nat) : Prop := F.get f = false ∧ f ∈ F.orig id

/-- `StaleF` on the current flow and on every recorded abort path (a `with` joins its record back
into the flow; decision 1722). -/
def StaleAll (s : St) (f id : Nat) : Prop :=
  StaleF s.flow f id ∧ ∀ u F, s.aborted.lookup u = some F → StaleF F f id

/-- Weir's clause frame node is owned on the flow and on every recorded abort path, dead records
included (decision 2482): `chkClause` creates it owned unless the clause is a `raise` one, and
only `resume`/`cancel` end it, so W₂ code keeps it (`FrAt`). -/
def FrLive (s : St) : Prop :=
  ∀ fr, s.ctx.frame = some fr → s.flow.get fr = true ∧
    ∀ u F, s.aborted.lookup u = some F → F.get fr = true

/-- `FrLive` moves to a state with the same frame node owning it where `s` does, on the flow and
on every abort path given all of `s`'s do (decision 2482). -/
theorem FrLive.of {s s' : St} (hfr : s'.ctx.frame = s.ctx.frame)
    (hf : ∀ fr, s.ctx.frame = some fr → s.flow.get fr = true → s'.flow.get fr = true)
    (ha : ∀ fr, s.ctx.frame = some fr → (∀ u F, s.aborted.lookup u = some F → F.get fr = true) →
      ∀ u F, s'.aborted.lookup u = some F → F.get fr = true)
    (h : FrLive s) : FrLive s' := fun fr he => by
  rw [hfr] at he
  exact ⟨hf fr he (h fr he).1, ha fr he (h fr he).2⟩

/-- `FrLive` moves to a state with the same frame node, its ownership and abort paths
(decision 2482). -/
theorem FrLive.of_eq {s s' : St} (hfr : s'.ctx.frame = s.ctx.frame)
    (hf : ∀ fr, s.ctx.frame = some fr → s'.flow.get fr = s.flow.get fr)
    (ha : s'.aborted = s.aborted) (h : FrLive s) : FrLive s' :=
  FrLive.of hfr (fun fr he h' => (hf fr he).trans h') (fun _ _ h' u F hF => h' u F (ha ▸ hF)) h

/-- `FrLive` along a step that keeps the frame node, the flow and the abort paths
(decision 2482). -/
theorem FrLive.ctx {s s' : St} (hfr : s'.ctx.frame = s.ctx.frame) (hf : s'.flow = s.flow)
    (ha : s'.aborted = s.aborted) : FrLive s → FrLive s' :=
  FrLive.of_eq hfr (fun _ _ => by rw [hf]) ha

/-- Setting the ownership of a node other than the frame node keeps `FrLive` (decision 2482). -/
theorem FrLive.set {s : St} {id : Nat} {b : Bool} (hn : ∀ fr, s.ctx.frame = some fr → fr ≠ id) :
    FrLive s → FrLive { s with flow := s.flow.set id b } :=
  FrLive.of_eq rfl (fun fr hfr => by
    show (s.flow.set id b).get fr = _
    rw [Flow.get_set, ite_eq_right (hn fr hfr)]) rfl

/-- `FrLive` of a clause other than a `raise` one moves along a step that keeps it and the
clause (decision 2482). -/
theorem FrLive.clause {s s' : St} (hc : s'.ctx.clause = s.ctx.clause) (hf : FrLive s → FrLive s')
    (h : ∀ cl, s.ctx.clause = some cl → cl.kind ≠ .raise → FrLive s) :
    ∀ cl, s'.ctx.clause = some cl → cl.kind ≠ .raise → FrLive s' :=
  fun cl hcl hk => hf (h cl (hc ▸ hcl) hk)

/-- No live abort path is recorded at `u` (decision 2482). -/
def NoLive (s : St) (u : Int) : Prop := ∀ F, s.aborted.lookup u = some F → F.dead = true

/-- Frame node `fr` is in local `id`'s origins on `s'`'s flow and on every abort path `s'`
recorded anew (not the path `s` had there) at a level `s` had none live at (decision 2482). -/
def OrigOn (s s' : St) (fr id : Nat) : Prop :=
  fr ∈ s'.flow.orig id ∧
    ∀ u F, s'.aborted.lookup u = some F → s.aborted.lookup u ≠ some F → NoLive s u → fr ∈ F.orig id

/-- No binding resolves to local `id`: a run of code may replace the origins of a bound local (an
assignment `x = v`, S1a), never of another node. -/
def Unbound (s : St) (id : Nat) : Prop := id ∉ locIds (binds s.ctx)

/-- No binding names a node across a run keeping the scopes. -/
theorem Unbound.of_scopes {s s' : St} {id : Nat} (hs : s'.ctx.scopes = s.ctx.scopes)
    (h : Unbound s id) : Unbound s' id := by
  unfold Unbound binds at *; rw [hs]; exact h

/-- What checking an expression restores of the context, and keeps of the rest. -/
structure Ctl (p : Program) (s s' : St) : Prop where
  keeps : Keeps s s'
  scopes : s'.ctx.scopes = s.ctx.scopes
  level : s'.ctx.level = s.ctx.level
  withs : s'.ctx.withs = s.ctx.withs
  guards : s'.ctx.guards = s.ctx.guards
  pending : s'.ctx.pending = s.ctx.pending
  clause : s'.ctx.clause = s.ctx.clause
  locals : LocExt s s'
  pend : ∀ id ∈ s.ctx.pending, s'.flow.get id = s.flow.get id
  ab : AbExt p s s'
  frame : s'.ctx.frame = s.ctx.frame
  resumeTy : s'.ctx.resumeTy = s.ctx.resumeTy
  /-- The frame node stays in what an older node no binding names holds on the flow, and is on
  every live path recorded since: origins only grow, a path is the flow it left, a join keeps a
  live side's (decision 2482). A bound local's origins are its value's after an assignment
  (S1a), which `Corr` reads off `Post.ok`. -/
  forig : ∀ fr id, s.ctx.frame = some fr → id < s.ctx.locals.size → Unbound s id →
    fr ∈ s.flow.orig id → OrigOn s s' fr id
  /-- The unit header `SelfRel`/`InstOwn` read (slice B): fixed while the unit's code runs. -/
  hdr : HdrEq s.ctx s'.ctx

/-- A clause's `self` as check₂ binds it: `.other`, or `.selfS hn none` of a handler with fields
(slice B; a clause owns its state, `fieldOwned none`). What an abort to `self` targets. -/
def SelfTgt : Option W2.Entry → Prop
  | some .other => True
  | some (.selfS _ none) => True
  | _ => False

theorem SelfTgt.cases {o : Option W2.Entry} (h : SelfTgt o) :
    o = some .other ∨ ∃ hn, o = some (.selfS hn none) := by
  unfold SelfTgt at h
  split at h
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩
  · exact h.elim

/-- The frame node stays dead and in what an older local's origins hold, on every path: no step
owns a node it did not create, origins only grow, a join keeps both sides' (decision 1722). What
a run of code assigning nothing keeps (`CtlAt`), read by the no-stale-name lemma (`NStAt`). -/
def StaleK (s s' : St) : Prop :=
  ∀ f id, s.ctx.frame = some f → id < s.ctx.locals.size → StaleAll s f id → StaleAll s' f id

/-- Every signature a W₂ context can bind a capability at: a function's, a handler's, a
handler's `finally` own capability's (`finSig`), and every one the certificate lists. -/
def SigU (p : Program) (C : W2.Cert) : List W2.Sig :=
  p.fns.flatMap (W2.fnSigs p C) ++ (p.handlers.map (W2.handlerSig p) ++
    (p.handlers.map (W2.finSig p) ++ C.bounds.flatMap (·.2)))

/-- The bounds a function body is checked at are the certificate's: one per capability
parameter, as the body instance settled them (`calleeSummary`, from the known summaries), of
its effect and at W₂ kinds, without the suspending ops the summary never pauses through
(`pauseB`); those a call takes abort points by are the same without the aborting ops the summary
never aborts through (`narrowB`, decision 341). -/
structure KnownOK (p : Program) (C : W2.Cert) (K : List (Check.Inst × Summary)) : Prop where
  fns : ∀ fd ∈ p.fns, ∃ sm, K.lookup (Check.Inst.body fd.name) = some sm ∧
    W2.fnSigs p C fd = pauseB sm ∧ W2.fnCalls p C fd = narrowB sm ∧
    sm.bounds.length = fd.caps.length ∧
    (∀ cb ∈ fd.caps.zip sm.bounds, cb.2.sig.effect = cb.1.effect ∧ CapOK p cb.2.sig ∧
      ∀ op ∈ cb.2.sig.kinds.map (·.1), op ∈ (W2.effOps p cb.1.effect).map (·.name))
  /-- Every signature the certificate lists names only its effect's ops. -/
  ops : ∀ e ∈ C.bounds, ∀ sg ∈ e.2, ∀ op ∈ sg.kinds.map (·.1),
    op ∈ (W2.effOps p sg.effect).map (·.name)

/-- A handler's answer type its body instance fixed is a concrete type (`clauseWithTy`). -/
def AnswersOK (K : List (Check.Inst × Summary)) : Prop :=
  ∀ hn sm, K.lookup (Check.Inst.handler hn) = some sm → ∀ hi, sm.handler = some hi →
    ∀ t, hi.answer = .fixed t → t.hasErr = false

/-- Every capability weir binds is at or below the current level. -/
def CapsLe (s : St) : Prop :=
  ∀ x ci, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.cap ci) → ci.level ≤ s.ctx.level

/-- No `&mut` is in force (decision 2460): no `&mut` parameter, footprint, footed operand or
marked call, as in every W₂ unit, which declares no `&mut`; and no `shared` node, which only
`&self.f` or a by-borrow `match` through a non-unique path makes (`sharedNode`), so `&x` and
`match &x` of a local are unique (`nonUnique`, S1b). Loans are in force since S1b: `&x` takes one
(`takeLoan`); shape nodes since S2: `match &x` makes one (`variantNode`, `shapeOf`), and a write's
`retireVariants` renames it in what holds it (`RenewSt`, decision 3511). -/
structure MutFree (p : Program) (c : Check.Ctx) : Prop where
  /-- The program has no `&mut` anywhere (`Check.usesMut`). -/
  prog : Check.usesMut p = false
  muts : c.muts = []
  foots : c.foots = []
  footed : c.footed = false
  footing : c.footing = false
  shared : c.shared = none
  /-- No clause borrow parameter has a referent of its own (`clause_param_refs`, an `&mut` op's). -/
  clauseRefs : c.clauseRefs = []

/-- `MutFree` reads only the program and six fields of the context. -/
theorem MutFree.of_ctx {p : Program} {c c' : Check.Ctx} (h : MutFree p c)
    (e : c'.muts = c.muts ∧ c'.foots = c.foots ∧ c'.footed = c.footed ∧ c'.footing = c.footing ∧
      c'.shared = c.shared ∧ c'.clauseRefs = c.clauseRefs := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    MutFree p c' :=
  ⟨h.prog, e.1.trans h.muts, e.2.1.trans h.foots, e.2.2.1.trans h.footed, e.2.2.2.1.trans h.footing,
    e.2.2.2.2.1.trans h.shared, e.2.2.2.2.2.trans h.clauseRefs⟩

/-- With no loan in force, a call's or perform's result that does not reach `self`'s state takes
none (`Check.resultLoan`). -/
theorem run_loanResult {s : Check.St} (h : s.ctx.loans = []) (b t os l)
    (hs : ∀ x, s.ctx.selfState = some x → x ∉ os) :
    (Check.loanResult b t os l).run s = (os, s) := by
  cases hx : s.ctx.selfState with
  | none => cases b <;> simp [Check.loanResult, Check.resultLoan, Check.getCtx, h, hx] <;> rfl
  | some x =>
    have hn := hs x hx
    cases b <;> simp [Check.loanResult, Check.resultLoan, Check.getCtx, h, hx, hn] <;> rfl

/-- Weir's clause frame node `f` (decision 2482): `chkClause` creates it at `OUTER`, of kind
`.frame`, after `self`'s nodes, Δ_inst's states and the answer node, and it is no loan generation;
every `with` of the unit is at or above `OUTER`, so no abort recorded at one kills it. The unit's
`self`, Δ_inst and answer nodes are older than it, and every loan generation is a `.generation`
local, so neither is a local the clause declares (its parameters, decisions 3661, 3662). -/
def FrameNode (c : Check.Ctx) (f : Nat) : Prop :=
  (c.locals.getD f default).kind = .frame ∧ (c.locals.getD f default).level = Check.OUTER ∧
    c.selfDeps ≠ some f ∧ f ∉ c.instStates ∧ c.endedLoan f = none ∧
    (∀ t ∈ c.withs, Check.OUTER ≤ t) ∧ f < c.locals.size ∧
    (∀ d, c.selfDeps = some d → d < f) ∧ (∀ d, c.selfState = some d → d < f) ∧
    (∀ i ∈ c.instStates, i < f) ∧
    (∀ q ∈ c.loanGens, q.2 < c.locals.size ∧ (c.locals.getD q.2 default).kind = .generation) ∧
    ∀ d, c.answer = some d → d < f

/-- `FrameNode` reads the locals, which may only grow, the unit's `self`, Δ_inst and answer nodes
and loan generations, and the `with`s, which may only gain levels at or above `OUTER`
(decision 2482). -/
theorem FrameNode.of_ctx {c c' : Check.Ctx} {f : Nat} (h : FrameNode c f)
    (hsz : c.locals.size ≤ c'.locals.size)
    (hL : ∀ n < c.locals.size, c'.locals.getD n default = c.locals.getD n default)
    (hs : c'.selfDeps = c.selfDeps) (hi : c'.instStates = c.instStates)
    (hg : c'.loanGens = c.loanGens) (hw : ∀ t ∈ c'.withs, t ∈ c.withs ∨ Check.OUTER ≤ t)
    (hss : c'.selfState = c.selfState)
    (han : c'.answer = c.answer := by first | rfl | assumption) : FrameNode c' f := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hf, hsd, hst, hin, hgk, han'⟩ := h
  refine ⟨by rw [hL f hf]; exact h1, by rw [hL f hf]; exact h2, hs ▸ h3, hi ▸ h4, ?_,
    fun t ht => ?_, Nat.lt_of_lt_of_le hf hsz,
    fun d hd => hsd d (by rw [← hs]; exact hd), fun d hd => hst d (by rw [← hss]; exact hd),
    fun i hi' => hin i (by rw [← hi]; exact hi'), fun q hq => ?_,
    fun d hd => han' d (by rw [← han]; exact hd)⟩
  · unfold Check.Ctx.endedLoan at h5 ⊢; rw [hg]; exact h5
  · rcases hw t ht with ht | ht
    · exact h6 t ht
    · exact ht
  · rw [hg] at hq
    obtain ⟨hq1, hq2⟩ := hgk q hq
    exact ⟨Nat.lt_of_lt_of_le hq1 hsz, by rw [hL _ hq1]; exact hq2⟩

/-- The structural facts every quiet run of the expression checker keeps (`ctl_chk`), whatever
the W₂ context: recorded abort paths are no larger than the locals, and end at a `with` of this
unit, below the current level; pending operands are fresh nodes no binding names and no guard
consumes, at or below the current level, owned on every recorded path at or above their level as
on this one; guards consume only existing locals; the flow is no larger than the locals; the level
is at least a unit's outermost one, and every capability in scope at or below it. A recorded path
may be dead (a `!` guard's run on a crossing abort): no join reads it. `WInv` adds the guard in
force's site (`GStack`). -/
structure WInv0 (p : Program) (s : St) : Prop where
  prog : s.prog = p
  mute : s.mute = 0
  abKeys : ∀ u F, s.aborted.lookup u = some F → u ∈ s.ctx.withs
  withsLt : ∀ t ∈ s.ctx.withs, t < s.ctx.level
  pendLe : ∀ id ∈ s.ctx.pending, lvlOf s id ≤ s.ctx.level
  pendSz : ∀ id ∈ s.ctx.pending, id < s.ctx.locals.size
  pendFresh : ∀ id ∈ s.ctx.pending, id ∉ locIds (binds s.ctx)
  pendNG : ∀ id ∈ s.ctx.pending, ¬ Guarded s id
  abPend : ∀ u F, s.aborted.lookup u = some F → ∀ id ∈ s.ctx.pending, lvlOf s id ≤ u →
    F.get id = s.flow.get id
  guardIds : ∀ g ∈ s.ctx.guards, ∀ id ∈ g.consumed, id < s.ctx.locals.size
  flowSz : s.flow.owned.size ≤ s.ctx.locals.size
  bindSz : ∀ id ∈ locIds (binds s.ctx), id < s.ctx.locals.size
  bindLe : ∀ id ∈ locIds (binds s.ctx), lvlOf s id ≤ s.ctx.level
  guardLe : ∀ g ∈ s.ctx.guards, g.level ≤ s.ctx.level
  abSz : ∀ u F, s.aborted.lookup u = some F → F.owned.size ≤ s.ctx.locals.size
  outer : Check.OUTER ≤ s.ctx.level
  capsLe : CapsLe s
  /-- The clause's frame node is no local this code binds or holds pending (`resume`/`cancel`
  end it), and is weir's frame node (`FrameNode`, decision 2482). -/
  frame : ∀ f, s.ctx.frame = some f → f < s.ctx.locals.size ∧ f ∉ locIds (binds s.ctx) ∧
    f ∉ s.ctx.pending ∧ FrameNode s.ctx f
  /-- `finally`'s field locals (slice B) are made before any local the code binds or holds
  pending, and none is the frame node (`chkFinally`'s `newLocal`s run first). -/
  selfIds : ∀ ws, s.ctx.selfFields = some ws → ∀ x id, (x, id) ∈ ws →
    id < s.ctx.locals.size ∧ id ∉ locIds (binds s.ctx) ∧ id ∉ s.ctx.pending ∧ s.ctx.frame ≠ some id
  /-- No handler field is `mut` (`DeclW3.mutFree`), so entering `finally`'s own capability writes
  no `self` (`Ctx.ownWrites`, R-ShapeStable clause 5). -/
  ownW : s.ctx.ownWrites = false
  /-- No `&mut` is in force: a W₂ unit declares none (decision 2460). -/
  mutFree : MutFree p s.ctx
  /-- `chkChain`'s mark is consumed at once (`chkExpr` reads and clears it), so it is down at every
  state an invariant is asserted at (S1b: `chkExpr`'s `let` chains start a block only through
  `chkChain`, whose run the *C statements take through `chkKind`). -/
  kb : s.ctx.keepBlock = false
  /-- Loan keys are loan-kind locals (S1b: a write's `writeEndsLoans` renames only loans). -/
  loanK : ∀ q ∈ s.ctx.loans, (s.ctx.locals.getD q.1 default).kind = .loan
  /-- Variant nodes are variant-kind locals (S2: a write's `retireVariants` renames only them). -/
  varK : ∀ q ∈ s.ctx.variants,
    (s.ctx.locals.getD q.2 default).kind = .variant ∧ q.2 < s.ctx.locals.size
  /-- Generations stay unowned and unbound (decision 6813, research/w4-asgderef.md item 2): weir
  makes each `.generation` local unowned (`renewLoan`, which reuses a loan's, and an assignment's
  `asgGen`), binds none, and owns none later, on the flow or on an abort record's (a `with` whose
  body ends dead continues on its record's flow, `mergePaths`). -/
  genU : ∀ j < s.ctx.locals.size, (s.ctx.locals.getD j default).kind = .generation →
    j ∉ locIds (binds s.ctx) ∧ s.flow.get j = false ∧
    ∀ u F, s.aborted.lookup u = some F → F.get j = false

/-- A W₄ type of a checker type (`!` for one W₄ has not): a borrow of one is a borrow (decision
2480). -/
def tyOfCTy : CTy → Ty
  | .unit => .unit
  | .int => .int
  | .bool => .bool
  | .str => .str
  | .struct n => .struct n
  | .enum n => .enum n
  | .ref t => match tyOfCTy t with
    | .never => .never
    | u => .ref u
  | _ => .never

theorem tyOfCTy_of : ∀ {u : CTy}, tyOfCTy u ≠ .never →
    CTy.of (tyOfCTy u) = u ∧ W4.tyW4 (tyOfCTy u) = true
  | .ref t, h => by
    have ht : tyOfCTy t ≠ .never := by
      intro he; apply h; simp [tyOfCTy, he]
    have ⟨h1, h2⟩ := tyOfCTy_of ht
    have hr : tyOfCTy (.ref t) = .ref (tyOfCTy t) := by
      cases hc : tyOfCTy t with
      | never => exact absurd hc ht
      | _ => simp [tyOfCTy, hc]
    rw [hr]
    exact ⟨by simp [CTy.of, h1], by simpa [W4.tyW4] using h2⟩
  | .unit, _ | .int, _ | .bool, _ | .str, _ | .struct _, _ | .enum _, _ => ⟨rfl, rfl⟩
  | .never, h | .err, h | .fresh, h | .refMut _, h | .cont .., h | .queue .., h | .answer _, h =>
    absurd rfl h

theorem tyOfCTy_eq : ∀ {T : Ty}, W4.tyW4 T = true → tyOfCTy (CTy.of T) = T
  | .ref u, h => by
    simp only [W4.tyW4] at h
    have ih := tyOfCTy_eq h
    have hn : u ≠ .never := by rintro rfl; simp [W4.tyW4, W2.tyW2] at h
    simp only [CTy.of, tyOfCTy, ih]
    all_goals (split <;> simp_all)
  | .unit, _ | .int, _ | .bool, _ | .str, _ | .struct _, _ | .enum _, _ => rfl
  | .never, h | .cont .., h | .queue .., h => by simp [W4.tyW4, W2.tyW2] at h

theorem retW4_tyOfCTy (u : CTy) : W4.retW4 (tyOfCTy u) = true := by
  by_cases h : tyOfCTy u = .never
  · rw [h]; rfl
  · simp [W4.retW4, (tyOfCTy_of h).2]

/-- A cause in a handler's facts that holds when its Δ_inst capability `j` is seen at `sigs[j]`:
`fixed` if `sigs[j]` can abort at all, or an op of it `sigs[j]` serves at an aborting kind whose
non-aborting partner the cause names (what lets a `with` keep the edge, `siteFact`, decision
334). -/
def HoldsIdx (sigs : List W2.Sig) (j : Nat) : Check.Cause → Bool
  | .fixed => (sigs[j]?).any (·.ab)
  | .cap i (.kind op k) => i == j && (sigs[j]?).any fun s =>
      (s.kinds.lookup op).any fun ks => W2.kindAb ks && Check.kindWithout ks Check.ONLY_A == some k
  | _ => false

/-- The ops of Δ_inst capability `j` by which a handler's facts' effect `e` aborts through it,
where the edge holds under `sigs` (`HoldsIdx`): the op a cause names, every op `sigs[j]` serves
at an aborting kind for a `fixed` one. -/
def escOpsOf (e : Check.Eff) (sigs : List W2.Sig) (j : Nat) : List String :=
  (e.abortsWhy (· == (j : Int))).flatMap fun c =>
    if HoldsIdx sigs j c then
      match c with
      | .cap _ (.kind op _) => [op]
      | _ => ((sigs[j]?).map fun s =>
          (s.kinds.map (·.1)).filter fun o => (s.kinds.lookup o).any W2.kindAb).getD []
    else []

/-- The capabilities of a handler, `n` of them, through which its facts' effect `e` aborts under
`sigs`, each with the ops by which (`HCert.finEscs`' form). -/
def escsOf (e : Check.Eff) (n : Nat) (sigs : List W2.Sig) : List (Nat × String) :=
  (List.range n).flatMap fun j => (escOpsOf e sigs j).map (j, ·)

/-- The pairs' op results (decision 1512): each op of the handler's clauses may return a borrow of
the perform site's frame. `clauseOsOk` reads a pair's `results`, and where there is handler state
so do `opOrigins`, `withEntry` and `finCtxW` for `.inst` entries; there no op returns a borrow
(`DeclW3.inert`), so `tyOs` cuts what `opOrigins` gives (decision 2483). This permissive choice
holds for any certificate `check₂` accepts and needs nothing of weir's facts; once an op of a
program with handler state may return a borrow, the pairs need weir's precise flags
(`WithFacts.results`), since a permissive `results` over-approximates `opOrigins`. -/
def certResults (h : HandlerDecl) : List (String × W2.OpRes) :=
  h.clauses.map fun cl => (cl.op, { frame := true })

theorem certResults_lookup {h : HandlerDecl} {cl : Clause} (hcl : cl ∈ h.clauses) :
    (certResults h).lookup cl.op = some { frame := true } := by
  unfold certResults
  generalize h.clauses = cls at hcl ⊢
  induction cls with
  | nil => cases hcl
  | cons c cs ih =>
    by_cases e : cl.op = c.op
    · simp [e]
    · have hm : cl ∈ cs := (List.mem_cons.mp hcl).resolve_left fun h => e (h ▸ rfl)
      simp only [List.map_cons, List.lookup, ih hm]
      split <;> rfl

/-- The certificate pair of handler `h` under `sigs`, read off its body instance's interface
`hi`: the `with` type its clauses fix, per clause the capabilities and ops its edges hold through
(`WithFacts.clauses`, R-With's ω_esc per op, decision 747), those of `finally`, whether `finally`
may abort, and the permissive op results (`certResults`). -/
def certEntry (h : HandlerDecl) (sigs : List W2.Sig) (hi : Check.HandlerIface) : W2.HCert :=
  let fin := escsOf (hi.facts.fin.getD {}) h.caps.length sigs
  { handler := h.name, sigs, wty := (match hi.answer with | .fixed t => tyOfCTy t | .open_ _ => .never),
    escs := h.clauses.zipIdx.flatMap (fun (cl, k) =>
      (escsOf ((hi.facts.clauses[k]?).join.getD {}) h.caps.length sigs).map fun (j, o) => (cl.op, j, o)),
    finEscs := fin, finAb := !fin.isEmpty, results := certResults h }

/-- `sigs` narrower than `bs`, pointwise. -/
def SigsLe (sigs : List W2.Sig) (bs : List Bound) : Prop :=
  sigs.length = bs.length ∧ ∀ (j : Nat) (sg : W2.Sig) (b : Bound), sigs[j]? = some sg → bs[j]? = some b → SigLe sg b.sig

/-- The certificate's pairs are read off the known summaries of the handlers' body instances
(decision 334), and those summaries are what a `with` reads of them. -/
structure CertOK (p : Program) (C : W2.Cert) (K : List (Check.Inst × Summary)) : Prop where
  /-- Every pair is `certEntry` of a handler's known summary, its `with` type a W₄ result type. -/
  pairs : ∀ ce ∈ C.handlers, W4.retW4 ce.wty = true ∧ ∃ h ∈ p.handlers, ∃ sm hi,
    K.lookup (Check.Inst.handler h.name) = some sm ∧ sm.handler = some hi ∧ ce = certEntry h ce.sigs hi
  /-- Every list of signatures W₂ may supply that is narrower than a handler's bounds has a pair. -/
  find : ∀ h ∈ p.handlers, ∀ sm hi, K.lookup (Check.Inst.handler h.name) = some sm → sm.handler = some hi →
    ∀ sigs, (∀ sg ∈ sigs, sg ∈ SigU p C) → SigsLe sigs sm.bounds →
      W2.findCert C h.name sigs = some (certEntry h sigs hi)
  /-- Every handler's body instance is known, with one bound per capability parameter, of its
  effect and listing exactly that effect's ops. -/
  known : ∀ h ∈ p.handlers, ∃ sm hi, K.lookup (Check.Inst.handler h.name) = some sm ∧
    sm.handler = some hi ∧ sm.bounds.length = h.caps.length ∧
    ∀ cb ∈ h.caps.zip sm.bounds, cb.2.sig.effect = cb.1.effect ∧
      (∀ op ∈ cb.2.sig.kinds.map (·.1), op ∈ (W2.effOps p cb.1.effect).map (·.name)) ∧
      ∀ od ∈ W2.effOps p cb.1.effect, (cb.2.sig.kinds.lookup od.name).isSome = true
  /-- R-Conform as the body instances checked it: every op of a handler's effect has a clause of
  its declared kind or a stricter one. -/
  sigs : ∀ h ∈ p.handlers, ∀ ed, Check.effectDecl p h.effect = some ed → ∀ o ∈ ed.ops,
    ∃ cl, h.clauses.find? (·.op == o.name) = some cl ∧ Check.kindConforms o.kind cl.kind = true
  /-- The `with`'s own part of a handler's facts (`WithFacts.esc`, weir's `at_with`) has every
  edge, with its causes, of a clause that does not run on its perform site or that resumes a body
  (`WithFacts.clauses`, per clause as `chkClauses` lists them, decision 747). -/
  atWith : ∀ h ∈ p.handlers, ∀ sm hi, K.lookup (Check.Inst.handler h.name) = some sm →
    sm.handler = some hi → ∀ (k : Nat) cl e, h.clauses[k]? = some cl →
      hi.facts.clauses[k]? = some (some e) →
      (Check.isTailLike cl.kind = false ∨ Check.writesResume cl.body = true) →
      ∀ (t : Int) c, c ∈ e.abortsWhy (· == t) → c ∈ hi.facts.esc.abortsWhy (· == t)
  /-- No function's result borrows a capability it is given (`callBorrows` is empty): without
  handler state a capability has no state to borrow (decision 1511). -/
  borrows : C.borrows = []
  /-- No unit has loan pairs (decision 2483): no value borrows handler state, so a call's
  `loanBad` checks nothing (`callUse`). -/
  loans : C.loans = []
  /-- No unit has `shared` bounds to check (decision 2483): a call's `modesOk` checks nothing, the
  direction the refinement allows (weir's `supplyCheck` may still report Mode). -/
  modes : C.modes = []

/-- A cause of an A edge that holds when the capability whose uid is `u` is seen at `sg`. -/
def Holds (sg : W2.Sig) (u : Nat) (c : Check.Cause) : Prop :=
  (c = .fixed ∧ sg.ab = true) ∨ ∃ op k ks, c = .cap u (.kind op k) ∧ sg.kinds.lookup op = some ks ∧
    W2.kindAb ks = true ∧ Check.kindWithout ks Check.ONLY_A = some k

/-- A cause of an A edge by op `op` that holds when the capability whose uid is `u` is seen at
`sg`: `sg` serves `op` at an aborting kind, and the cause is `fixed` or names `op` at that kind's
non-aborting partner. -/
def HoldsOp (sg : W2.Sig) (u : Nat) (op : String) (c : Check.Cause) : Prop :=
  ∃ ks, sg.kinds.lookup op = some ks ∧ W2.kindAb ks = true ∧
    (c = .fixed ∨ ∃ k, c = .cap u (.kind op k) ∧ Check.kindWithout ks Check.ONLY_A = some k)

/-- An abort point through capability `ci` (seen at `sg`) by ops `O`: some op, and for each a
cause in `e` of the A edge to `ci`'s level that holds by it. -/
def CauseOps (e : Check.Eff) (ci : CapInfo) (sg : W2.Sig) (O : List String) : Prop :=
  O ≠ [] ∧ ∀ op ∈ O, ∃ c ∈ e.abortsWhy (· == ci.level), HoldsOp sg ci.uid op c

theorem HoldsOp.holds {sg : W2.Sig} {u : Nat} {op : String} {c : Check.Cause}
    (h : HoldsOp sg u op c) : Holds sg u c := by
  obtain ⟨ks, hl, hab, hc⟩ := h
  rcases hc with rfl | ⟨k, rfl, hk⟩
  · refine .inl ⟨rfl, ?_⟩
    unfold W2.Sig.ab
    exact List.any_eq_true.mpr ⟨(op, ks), W2.lookup_mem hl, hab⟩
  · exact .inr ⟨op, k, ks, rfl, hl, hab, hk⟩

/-- Some cause of `ci`'s edge holds, from one per op. -/
theorem CauseOps.holds {e : Check.Eff} {ci : CapInfo} {sg : W2.Sig} {O : List String}
    (h : CauseOps e ci sg O) : ∃ c ∈ e.abortsWhy (· == ci.level), Holds sg ci.uid c := by
  obtain ⟨op, hop⟩ := List.exists_mem_of_ne_nil _ h.1
  obtain ⟨c, hc, hh⟩ := h.2 op hop
  exact ⟨c, hc, hh.holds⟩

theorem CauseOps.mono {e e' : Check.Eff} {ci : CapInfo} {sg : W2.Sig} {O : List String}
    (h : CauseOps e ci sg O) (he : ∀ c, c ∈ e.abortsWhy (· == ci.level) → c ∈ e'.abortsWhy (· == ci.level)) :
    CauseOps e' ci sg O :=
  ⟨h.1, fun op hop => let ⟨c, hc, hh⟩ := h.2 op hop; ⟨c, he c hc, hh⟩⟩

/-- Handler-local code binds its handler's capabilities and its clause's parameters by name:
distinct (W-Name) and none named `self`. -/
def HandlerNames (p : Program) : Prop :=
  ∀ h ∈ p.handlers, (h.caps.map (·.name)).Nodup ∧ (∀ c ∈ h.caps, c.name ≠ "self") ∧
    h.finallyCap ≠ some "self" ∧
    ∀ cl ∈ h.clauses, (cl.params.map (·.name)).Nodup ∧ ∀ q ∈ cl.params, q.name ≠ "self"

mutual
/-- No `on_abort` in `e` (a `with`'s clauses are not part of it): a guard in force (`synOK`'s
nested-guard clause) is over code with no guard of its own; that code is W₄ code (slice G). A
`with` in it gives a local declared outside its body no value naming one declared inside
(`outerAsg`, G2 (a)): the records of the aborts that end at it name only its outer levels, which
a guard's run in a function body, its records not immortal, reads (`wm_core`). -/
def noGuard : Expr → Bool
  | .let_ _ _ _ a b | .seq _ a b | .bin _ _ a b => noGuard a && noGuard b
  | .onAbort .. => false
  | .if_ _ c t e => noGuard c && noGuard t && noGuard e
  | .event _ e | .abort _ e | .resume _ _ e | .assign _ _ e => noGuard e
  | .match_ _ _ e _ bodies => noGuard e && noGuardL bodies
  | .call _ _ _ _ args | .perform _ _ _ args | .variant _ _ _ args => noGuardL args
  | .with_ _ _ _ _ args body => noGuardL args && noGuard body && outerAsg [] body
  | _ => true
def noGuardL : List Expr → Bool
  | [] => true
  | e :: es => noGuard e && noGuardL es
end

mutual
/-- The syntactic side conditions of the refinement (core.md §9): no binder and no `with`
capability argument is named `self`; in `x on_abort { g }`, `x` names no local `g` names and has
no `on_abort` of its own (`unwind`'s guard-after-guard run is not simulated). -/
def synOK : Expr → Bool
  | .let_ _ x _ a b => x != "self" && synOK a && synOK b
  | .seq _ a b | .bin _ _ a b => synOK a && synOK b
  | .onAbort _ x g =>
    synOK x && synOK g && noGuard x && (W2.fv x).all fun y => !(W2.fv g).contains y
  | .if_ _ c t e => synOK c && synOK t && synOK e
  | .event _ e | .abort _ e | .resume _ _ e | .assign _ _ e => synOK e
  | .match_ _ _ e pats bodies =>
    synOK e && synOKL bodies && pats.all fun pt => pt.binders.all fun b => b.1 != "self"
  | .call _ _ _ _ args | .perform _ _ _ args | .variant _ _ _ args => synOKL args
  | .with_ _ c _ cs args body =>
    c != "self" && synOKL args && synOK body && cs.all (· != "self")
  | _ => true
def synOKL : List Expr → Bool
  | [] => true
  | e :: es => synOK e && synOKL es
end
/-- Guard `g` was installed in state `s1` (its frame read off `s1`'s context, the guards outside
it `s1`'s) and `s` is a state inside its guarded expression: `s`'s context extends `s1`'s below
the frame's scopes, `with`s and pending operands, every `with` it adds at or above the guard's
level; the locals only grew, and the clause and its frame node are `s1`'s. -/
structure GuardAt (s1 : St) (g : Check.GuardFrame) (s : St) : Prop where
  level : g.level = s1.ctx.level
  scopes : s.ctx.scopes.drop (s.ctx.scopes.length - g.depth) = s1.ctx.scopes
  withs : s.ctx.withs.drop (s.ctx.withs.length - g.withs) = s1.ctx.withs
  withsHi : ∀ t ∈ s.ctx.withs, t < g.level → t ∈ s1.ctx.withs
  pending : s.ctx.pending.drop (s.ctx.pending.length - g.pending) = s1.ctx.pending
  locals : LocExt s1 s
  frame : s.ctx.frame = s1.ctx.frame
  clause : s.ctx.clause = s1.ctx.clause
  depth : g.depth = s1.ctx.scopes.length
  withsLen : g.withs = s1.ctx.withs.length
  pendLen : g.pending = s1.ctx.pending.length
  levelLe : g.level ≤ s.ctx.level
  kb : g.keepBlock = false

/-- The pending operands pushed inside guard `g`'s guarded expression (above the frame's count)
sit at or above its level: they are made there, at the current level (`hold`). -/
def PendHi (g : Check.GuardFrame) (s : St) : Prop :=
  ∀ id ∈ s.ctx.pending.take (s.ctx.pending.length - g.pending),
    ∃ l, s.ctx.locals[id]? = some l ∧ g.level ≤ l.level

/-- The guard in force, as the frames see it (decision 809): at most one (`synOK`'s
nested-guard clause), installed at `s1` with none in force there (`WInv0` at its site, which
`runGuard`'s cut state reads), its block `synOK` S1 code (slice G; whose block's run keeps the
frame node owned, decision 2482); the operands pushed inside it at or above its level (`PendHi`,
decision 812). -/
def GStack (p : Program) (s : St) : Prop :=
  s.ctx.guards = [] ∨ ∃ g s1, s.ctx.guards = [g] ∧ WInv0 p s1 ∧ s1.ctx.guards = [] ∧
    GuardAt s1 g s ∧ synOK g.body = true ∧ codeS1 g.body = true ∧ PendHi g s

/-- The frame invariant: `WInv0` and the guard stack. -/
structure WInv (p : Program) (s : St) : Prop extends WInv0 p s where
  stack : GStack p s

/-- A clause's own `with` (`self`'s level, `base - 1`) is no `with` of its code: every `with` it
checks is pushed at or above `base`. -/
def SelfOut (s : St) : Prop := ∀ cl, s.ctx.clause = some cl → cl.base - 1 ∉ s.ctx.withs

theorem SelfOut.of_ctx {s s' : St} (h : SelfOut s) (hc : s'.ctx.clause = s.ctx.clause)
    (hw : s'.ctx.withs = s.ctx.withs) : SelfOut s' := by
  intro cl hcl; rw [hw]; exact h cl (hc ▸ hcl)

/-- The code a frame statement covers and the state it starts in: `synOK`, and a guard in force
only over code with no `on_abort` of its own (the nested-guard clause). An abort recorded across
the guard in force runs its block there (`qs_pointCheck_ctl`, decision 814). -/
structure GSyn (s : St) (e : Expr) : Prop where
  syn : synOK e = true
  /-- A guard is in force only over code with no `on_abort` of its own. -/
  nest : s.ctx.guards = [] ∨ noGuard e = true

/-- `GSyn` of operands. -/
structure GSynL (s : St) (es : List Expr) : Prop where
  syn : synOKL es = true
  nest : s.ctx.guards = [] ∨ noGuardL es = true

/-- `GSyn` of a part `e'` of `e`, from a state with the same guards. -/
theorem GSyn.of {s s' : St} {e e' : Expr} (h : GSyn s e) (hg : s'.ctx.guards = s.ctx.guards)
    (hs : synOK e' = true) (hn : noGuard e = true → noGuard e' = true) : GSyn s' e' :=
  ⟨hs, by rw [hg]; exact h.nest.imp id hn⟩

/-- A part of an expression keeps `synOK` and `noGuard`: one conjunct of its parent's. -/
macro "gpart" : tactic => `(tactic|
  (intro h
   simp only [synOK, noGuard, synOKL, noGuardL, Bool.and_eq_true, Bool.false_eq_true] at h ⊢ <;>
   first
   | exact h | exact h.1 | exact h.2 | exact h.1.1 | exact h.1.2 | exact h.2.1 | exact h.2.2
   | exact h.1.1.1 | exact h.1.1.2 | exact h.1.2.1 | exact h.1.2.2 | exact h.2.1.1 | exact h.2.1.2
   | exact h.2.2.1 | exact h.2.2.2 | exact h.1.1.1.1 | exact h.1.1.1.2 | exact h.1.1.2.1
   | exact h.1.1.2.2 | exact h.2.2.2.1 | exact h.2.2.2.2))

/-- `GSyn` of a part `e'` of `e` (`gpart` gives the two implications). -/
theorem GSyn.sub {s s' : St} {e e' : Expr} (h : GSyn s e) (hg : s'.ctx.guards = s.ctx.guards)
    (hs : synOK e = true → synOK e' = true)
    (hn : noGuard e = true → noGuard e' = true) : GSyn s' e' := h.of hg (hs h.syn) hn

/-- `GSynL` of the operands of `e`. -/
theorem GSyn.subL {s s' : St} {e : Expr} {es : List Expr} (h : GSyn s e)
    (hg : s'.ctx.guards = s.ctx.guards)
    (hs : synOK e = true → synOKL es = true) (hn : noGuard e = true → noGuardL es = true) :
    GSynL s' es := ⟨hs h.syn, by rw [hg]; exact h.nest.imp id hn⟩

/-- `GSyn` from a simulation's facts: `synOK` and the nested-guard condition of `e` where the
state started. -/
theorem GSyn.mk' {s s' : St} {e : Expr} (hg : s'.ctx.guards = s.ctx.guards) (hs : synOK e = true)
    (hnt : s.ctx.guards = [] ∨ noGuard e = true) : GSyn s' e :=
  ⟨hs, by rw [hg]; exact hnt⟩

/-- `GSyn` of the same code from a state with the same guards. -/
theorem GSyn.mv {s s' : St} {e : Expr} (h : GSyn s e) (hg : s'.ctx.guards = s.ctx.guards) :
    GSyn s' e := h.of hg h.syn id

theorem GSyn.ctl {p : Program} {s s' : St} {e : Expr} (h : GSyn s e) (hc : Ctl p s s') : GSyn s' e :=
  h.mv hc.guards

theorem GSynL.mv {s s' : St} {es : List Expr} (h : GSynL s es) (hg : s'.ctx.guards = s.ctx.guards) :
    GSynL s' es :=
  ⟨h.syn, by rw [hg]; exact h.nest⟩

theorem GSynL.of {s s' : St} {e : Expr} {es : List Expr} (h : GSyn s e) (hg : s'.ctx.guards = s.ctx.guards)
    (hs : synOKL es = true) (hn : noGuard e = true → noGuardL es = true) : GSynL s' es :=
  ⟨hs, by rw [hg]; exact h.nest.imp id hn⟩

theorem synOKL_mem : ∀ {es : List Expr}, synOKL es = true → ∀ e ∈ es, synOK e = true
  | [], _, _, h => nomatch h
  | e :: es, h, e', he => by
    simp only [synOKL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact synOKL_mem h.2 e' he

theorem argsIns_mem {sig : W4.Sigs} :
    ∀ {es : List Expr}, W4.argsIns sig es = true → ∀ e ∈ es, W4.argsIn sig e = true
  | [], _, _, h => nomatch h
  | e :: es, h, e', he => by
    simp only [W4.argsIns, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact argsIns_mem h.2 e' he

theorem noGuardL_mem : ∀ {es : List Expr}, noGuardL es = true → ∀ e ∈ es, noGuard e = true
  | [], _, _, h => nomatch h
  | e :: es, h, e', he => by
    simp only [noGuardL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact noGuardL_mem h.2 e' he

/-- `GSyn` of operand `a` of `es`. -/
theorem GSynL.mem {s s' : St} {es : List Expr} {a : Expr} (h : GSynL s es) (ha : a ∈ es)
    (hg : s'.ctx.guards = s.ctx.guards) : GSyn s' a :=
  ⟨synOKL_mem h.syn a ha, by rw [hg]; exact h.nest.imp id fun hn => noGuardL_mem hn a ha⟩

/-- Every code unit's body: functions, drop glue, clauses and `finally`. -/
def unitBodies (p : Program) : List Expr :=
  p.fns.map (·.body) ++ p.structs.filterMap (·.drop) ++
    p.handlers.flatMap fun h => h.clauses.map (·.body) ++ h.finBody.toList

/-- The syntactic side conditions (`synOK`) hold in every unit body. -/
def SynOK (p : Program) : Prop := ∀ e ∈ unitBodies p, synOK e = true

/-- Each handler's clauses handle distinct declared ops, and exactly the suspending ones bind a
continuation (W-Name and W-Cont, from `checkDecls`). -/
def ClauseOps (p : Program) : Prop :=
  ∀ h ∈ p.handlers, (h.clauses.map (·.op)).Nodup ∧
    ∀ cl ∈ h.clauses, (W2.findOp p h.effect cl.op).isSome = true ∧ cl.cont.isSome = W2.kindS cl.kind

theorem ClauseOps.cont_none {p : Program} (ho : ClauseOps p) {h : HandlerDecl} (hh : h ∈ p.handlers)
    {cl : Clause} (hcl : cl ∈ h.clauses) (hk : W2.kindS cl.kind = false) : cl.cont = none := by
  have := ((ho h hh).2 cl hcl).2
  rw [hk] at this
  cases hc : cl.cont with
  | none => rfl
  | some _ => rw [hc] at this; cases this

theorem locIds_append : ∀ (a b : List (String × Binding)), locIds (a ++ b) = locIds a ++ locIds b
  | [], _ => rfl
  | (_, .loc _) :: a, b => by simp [locIds, locIds_append a b]
  | (_, .cap _) :: a, b => by simp [locIds, locIds_append a b]

/-- A W₂ context with no entry a guard holds. -/
def NoHeld (Γ : W2.Ctx) : Prop := ∀ x u, (x, W2.Entry.held u) ∉ Γ

theorem NoHeld.tail {x : String} {e : W2.Entry} {Γ : W2.Ctx} (h : NoHeld ((x, e) :: Γ)) : NoHeld Γ :=
  fun y u hm => h y u (List.mem_cons_of_mem _ hm)

theorem NoHeld.cons {x : String} {e : W2.Entry} {Γ : W2.Ctx} (h : NoHeld Γ)
    (he : ∀ u, e ≠ .held u) : NoHeld ((x, e) :: Γ) := fun y u hm => by
  rcases List.mem_cons.mp hm with hm | hm
  · cases hm; exact he u rfl
  · exact h y u hm

/-- A context refining one with no held entry holds none (`Ctx.GLe` keeps held entries held). -/
theorem NoHeld.gle : ∀ {Γ' Γ : W2.Ctx}, KW.Soundness.Ctx.GLe p Γ' Γ → NoHeld Γ → NoHeld Γ'
  | [], _, _, _ => fun _ _ h => nomatch h
  | _ :: _, [], hg, _ => by simp [KW.Soundness.Ctx.GLe] at hg
  | (x, a) :: Γ', (y, b) :: Γ, hg, h => by
    obtain ⟨_, ha, hr⟩ := hg
    refine NoHeld.cons (NoHeld.gle hr h.tail) fun u e => ?_
    subst e
    cases b <;> first | exact h y _ List.mem_cons_self | simp [KW.Soundness.Entry.GLe] at ha

/-- The guard's held locals given back (`Ctx.restore`) over a context that holds nothing leave
nothing held. -/
theorem NoHeld.restore {H : List String} : ∀ {A Γ : W2.Ctx}, NoHeld Γ →
    KW.Soundness.Ctx.GLe p A (Γ.hold H) → NoHeld (W2.Ctx.restore A Γ)
  | [], _, _, _ => fun _ _ h => by cases h
  | _ :: _, [], _, hg => by simp [W2.Ctx.hold, KW.Soundness.Ctx.GLe] at hg
  | (x, a) :: A, (y, b) :: Γ, h, hg => by
    simp only [W2.Ctx.restore]
    simp only [W2.Ctx.hold, List.map_cons] at hg
    obtain ⟨_, ha, hr⟩ := hg
    refine NoHeld.cons (NoHeld.restore h.tail hr) fun u e => ?_
    cases a with
    | held t =>
      cases b with
      | loc _ _ => simp [W2.Entry.restore] at e
      | held v => exact h y v List.mem_cons_self
      | _ => split at ha <;> simp [W2.Entry.hold, KW.Soundness.Entry.GLe] at ha
    | _ => simp [W2.Entry.restore] at e

theorem NoHeld.prune {Γ : W2.Ctx} (h : NoHeld Γ) : NoHeld Γ.prune := by
  intro x u hm
  simp only [W2.Ctx.prune, List.mem_map] at hm
  obtain ⟨⟨y, e⟩, he, heq⟩ := hm
  cases e with
  | ref r => dsimp only at heq; split at heq <;> simp at heq
  | held v => simp only [Prod.mk.injEq, W2.Entry.held.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq; exact h _ _ he
  | _ => simp at heq

/-- Every local bound outside the capability of one of this unit's `with`s is at or below its
level: a `with` pushes its capability at the current level, with every bound local at or below
it, and later locals go on top (what `unwind`'s `KillAbove` by level and W₂'s `abortFreeTo` by
position agree on). -/
def WithLow (s : St) : Prop :=
  ∀ (pre : List (String × Binding)) (x : String) (ci : CapInfo) (post : List (String × Binding)),
    binds s.ctx = pre ++ (x, .cap ci) :: post → ci.level ∈ s.ctx.withs →
    ∀ id ∈ locIds post, lvlOf s id ≤ ci.level

theorem WithLow.nil {s : St} (h : s.ctx.withs = []) : WithLow s := fun _ _ _ _ _ hw => by
  rw [h] at hw; cases hw

theorem WithLow.of_eq {s s' : St} (h : WithLow s) (hb : binds s'.ctx = binds s.ctx)
    (hw : s'.ctx.withs = s.ctx.withs) (hlv : ∀ id ∈ locIds (binds s.ctx), lvlOf s' id = lvlOf s id) :
    WithLow s' := fun pre x ci post he hc id hid => by
  rw [hb] at he; rw [hw] at hc
  have hm : id ∈ locIds (binds s.ctx) := by
    rw [he, locIds_append]; exact List.mem_append_right _ (by simpa [locIds] using hid)
  rw [hlv id hm]; exact h pre x ci post he hc id hid

/-- `WithLow` where locals (no capability) are bound on top. -/
theorem WithLow.push {s s' : St} (h : WithLow s) {xs : List (String × Binding)}
    (hb : binds s'.ctx = xs ++ binds s.ctx) (hx : ∀ x ci, (x, Binding.cap ci) ∉ xs)
    (hw : s'.ctx.withs = s.ctx.withs) (hlv : ∀ id ∈ locIds (binds s.ctx), lvlOf s' id = lvlOf s id) :
    WithLow s' := fun pre x ci post he hc id hid => by
  rw [hw] at hc
  rw [hb] at he
  obtain ⟨pre0, hpre⟩ : ∃ pre0, binds s.ctx = pre0 ++ (x, .cap ci) :: post := by
    rcases List.append_eq_append_iff.mp he with ⟨a, rfl, h2⟩ | ⟨c', h1, h2⟩
    · exact ⟨a, h2⟩
    · cases c' with
      | nil => exact ⟨[], by simpa using h2.symm⟩
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at h2
        exact absurd (h1 ▸ List.mem_append_right pre (h2.1 ▸ List.mem_cons_self)) (hx x ci)
  have hm : id ∈ locIds (binds s.ctx) := by
    rw [hpre, locIds_append]; exact List.mem_append_right _ (by simpa [locIds] using hid)
  rw [hlv id hm]; exact h pre0 x ci post hpre hc id hid

/-- `WithLow` where a `with` binds its capability at the current level, every bound local at or
below it. -/
theorem WithLow.cap {s s' : St} (h : WithLow s) {c : String} {ci : CapInfo}
    (hb : binds s'.ctx = (c, .cap ci) :: binds s.ctx) (hci : ci.level = s.ctx.level)
    (hw : s'.ctx.withs = s.ctx.level :: s.ctx.withs)
    (hle : ∀ id ∈ locIds (binds s.ctx), lvlOf s id ≤ s.ctx.level)
    (hlv : ∀ id ∈ locIds (binds s.ctx), lvlOf s' id = lvlOf s id) : WithLow s' :=
  fun pre x ci' post he hc id hid => by
  rw [hb] at he
  have hpost : ∃ pre0, binds s.ctx = pre0 ++ (x, .cap ci') :: post ∨
      (binds s.ctx = post ∧ ci' = ci) := by
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq, Binding.cap.injEq] at he
      exact ⟨[], .inr ⟨he.2, he.1.2.symm⟩⟩
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at he
      exact ⟨ys, .inl he.2⟩
  obtain ⟨pre0, hpre | ⟨hpost, rfl⟩⟩ := hpost
  · have hm : id ∈ locIds (binds s.ctx) := by
      rw [hpre, locIds_append]; exact List.mem_append_right _ (by simpa [locIds] using hid)
    rw [hlv id hm]
    rw [hw] at hc
    rcases List.mem_cons.mp hc with hc | hc
    · rw [hc]; exact hle id hm
    · exact h pre0 x ci' post hpre hc id hid
  · have hm : id ∈ locIds (binds s.ctx) := by rw [hpost]; exact hid
    rw [hlv id hm, hci]; exact hle id hm

/-- The signature a name supplies as a capability argument: a capability's, an instance's
(decision 2483: lookups of W₂ capabilities read it, so a program with handler state, where every
capability is an instance, reads the same). -/
def capSig : Option W2.Entry → Option W2.Sig
  | some (.cap s) => some s
  | some (.inst i) => some i.sig
  | _ => none

/-- `capSig` of a found entry (decision 2483). -/
theorem capSig_some {o : Option W2.Entry} {s : W2.Sig} (h : capSig o = some s) :
    ∃ e, o = some e ∧ capSig (some e) = some s := by
  cases o with
  | none => cases h
  | some e => exact ⟨e, rfl, h⟩

/-- The abort order keeps every capability's signature (decision 2483). -/
theorem capSig_gle_eq {p : Program} : ∀ {Γ Δ : W2.Ctx} (n : String),
    KW.Soundness.Ctx.GLe p Γ Δ → capSig (Γ.find n) = capSig (Δ.find n)
  | [], [], _, _ => rfl
  | (x, a) :: Γ, (y, b) :: Δ, n, ⟨hxy, hab, hg⟩ => by
    subst hxy
    simp only [W2.Ctx.find]
    split
    · cases a <;> cases b <;> simp only [KW.Soundness.Entry.GLe] at hab <;> simp_all [capSig]
    · exact capSig_gle_eq n hg
  | [], _ :: _, _, h | _ :: _, [], _, h => absurd h id

/-- `capSig_gle_eq`, forwards (decision 2483). -/
theorem capSig_gle {p : Program} {Γ Δ : W2.Ctx} {n : String} {s : W2.Sig}
    (hg : KW.Soundness.Ctx.GLe p Γ Δ) (h : capSig (Γ.find n) = some s) : capSig (Δ.find n) = some s :=
  (capSig_gle_eq n hg) ▸ h

/-- `capSig_gle_eq`, backwards (decision 2483). -/
theorem capSig_gle_rev {p : Program} {Γ Δ : W2.Ctx} {n : String} {s : W2.Sig}
    (hg : KW.Soundness.Ctx.GLe p Γ Δ) (h : capSig (Δ.find n) = some s) : capSig (Γ.find n) = some s :=
  (capSig_gle_eq n hg).symm ▸ h

/-- What `capSig` finds: a capability or an instance at the signature (decision 2483). -/
theorem capSig_cases {o : Option W2.Entry} {s : W2.Sig} (h : capSig o = some s) :
    o = some (.cap s) ∨ ∃ i, o = some (.inst i) ∧ i.sig = s := by
  cases o with
  | none => cases h
  | some e =>
    cases e with
    | cap s' => cases h; exact .inl rfl
    | inst i => cases h; exact .inr ⟨i, rfl, rfl⟩
    | _ => cases h

/-- `capSig` of a capability entry (decision 2483). -/
theorem capSig_cap {o : Option W2.Entry} {s : W2.Sig} (h : o = some (.cap s)) : capSig o = some s := by
  subst h; rfl

/-- The simulation invariant before checking an expression in `Γ`. -/
structure Inv (p : Program) (C : W2.Cert) (s : St) (Γ : W2.Ctx) (cm : Int) (mk : List Bool) :
    Prop where
  prog : s.prog = p
  mute : s.mute = 0
  corr : Corr p s s.flow (Guarded s) cm (binds s.ctx) Γ mk
  live : s.flow.dead = false
  lvl : cm < s.ctx.level
  noself : ∀ b ∈ binds s.ctx, b.1 ≠ "self"
  nodup : (locIds (binds s.ctx)).Nodup
  pendK : ∀ id ∈ s.ctx.pending, ∃ l, s.ctx.locals[id]? = some l ∧ l.kind = .pending
  self : ∀ cl, s.ctx.clause = some cl → cl.kind = .fallible → SelfTgt (W2.Ctx.find Γ "self")
  /-- In a handler's unit (a clause or `finally`) weir reads `self.f` through the clause context's
  fields, never a struct `self` (slice B), and check₂ binds `self` of a handler with fields as
  `.selfS` (`clauseCtxW`, `finCtxW`). -/
  selfF : ∀ cl, s.ctx.clause = some cl → s.ctx.selfTy = none ∧
    (cl.fields ≠ [] → ∃ hn own, W2.Ctx.find Γ "self" = some (.selfS hn own))
  /-- A `fallible` clause has weir's frame node, older than every local its code binds, so no
  bound local is `self`'s dependencies, the answer, a Δ_inst state or a loan generation
  (`FrameNode`): weir's `handedValue` reports an `abort` value reaching one (decision 3750). -/
  clFr : ∀ cl, s.ctx.clause = some cl → cl.kind = .fallible →
    ∃ f, s.ctx.frame = some f ∧ ∀ id ∈ locIds (binds s.ctx), f < id
  known : KnownOK p C s.known
  winv : WInv p s
  frag : FragW4R p
  decl : DeclW3 p
  cont : ContSynS p
  cert : CertOK p C s.known
  /-- R-Kinds: a copy type needs no destruction (weir unowns a consumed copy local, W₂ keeps it). -/
  kinds : ∀ t, W2.copyTy p t = true → W2.md p t = false
  /-- An abort to `self` reaches no `with` of this unit. -/
  selfOut : SelfOut s
  guardLv : ∀ g ∈ s.ctx.guards, ∀ id ∈ g.consumed, id ∈ locIds (binds s.ctx) → lvlOf s id ≤ g.level
  effs : ∀ h ∈ p.handlers, (W2.findEffect p h.effect).isSome = true
  /-- An abort target outside this unit's `with`s (a function's capability, a clause's `self`)
  is below every local weir binds. -/
  capLow : ∀ c t, NameLv s c t → t ∉ s.ctx.withs → ∀ id ∈ locIds (binds s.ctx), t < lvlOf s id
  capLv : ∀ c t, NameLv s c t → t ∉ s.ctx.withs → t < s.ctx.level
  /-- So is the level of an escape outside them (a capability given to a `with` of this unit). -/
  escLow : ∀ c O t fs, EscLv s c O t fs → t ∉ s.ctx.withs → ∀ id ∈ locIds (binds s.ctx), t < lvlOf s id
  escLv : ∀ c O t fs, EscLv s c O t fs → t ∉ s.ctx.withs → t < s.ctx.level
  /-- Every level this code runs at, and every local it binds, is above `OUTER` (an escape of a
  `with` to `OUTER`, from a handler's facts, is below them all). -/
  outLow : Check.OUTER < s.ctx.level ∧ ∀ id ∈ locIds (binds s.ctx), Check.OUTER < lvlOf s id
  hnames : HandlerNames p
  answers : AnswersOK s.known
  syn : SynOK p
  ops : ClauseOps p
  /-- Every capability W₂ sees is at a signature some unit binds. -/
  capsU : ∀ x sg, capSig (W2.Ctx.find Γ x) = some sg → sg ∈ SigU p C
  /-- Every local bound outside a `with`'s capability is at or below its level. -/
  withLow : WithLow s
  /-- With no guard in force, no W₂ entry is held. -/
  noHeld : s.ctx.guards = [] → NoHeld Γ
  /-- Weir's clause frame node is owned, on the flow and on every abort path, in a clause other
  than a `raise` one: the clause preamble creates it owned and W₂ code keeps it (`FrAt`,
  decision 2482). -/
  frLive : ∀ cl, s.ctx.clause = some cl → cl.kind ≠ .raise → FrLive s

/-- `Inv.clFr` carries over a step that keeps the clause and the frame and binds only locals that
were bound or are newer than the frame (decision 3750). -/
theorem clFr_mono {s s' : St}
    (h : ∀ cl, s.ctx.clause = some cl → cl.kind = .fallible →
      ∃ f, s.ctx.frame = some f ∧ ∀ id ∈ locIds (binds s.ctx), f < id)
    (hc : s'.ctx.clause = s.ctx.clause) (hf : s'.ctx.frame = s.ctx.frame)
    (hb : ∀ f, s.ctx.frame = some f → ∀ id ∈ locIds (binds s'.ctx), id ∈ locIds (binds s.ctx) ∨ f < id) :
    ∀ cl, s'.ctx.clause = some cl → cl.kind = .fallible →
      ∃ f, s'.ctx.frame = some f ∧ ∀ id ∈ locIds (binds s'.ctx), f < id := fun cl hcl hk => by
  obtain ⟨f, hf0, hlt⟩ := h cl (hc ▸ hcl) hk
  exact ⟨f, hf ▸ hf0, fun j hj => (hb f hf0 j hj).elim (hlt j) _root_.id⟩

/-- No name `e` uses free is masked by a guard's view, held by an enclosing guard, or a
continuation, and none it uses whole (other than as `*b` or `*b = v`, `Check.nonDerefNames`) is a
`match &mut` binder, which check₂ reads only through `*` (S2b, decision 3522). -/
def Vis (Γ : W2.Ctx) (mk : List Bool) (e : Expr) : Prop :=
  ∀ x ∈ W2.fv e, maskOf Γ mk x = false ∧ (∀ t, W2.Ctx.find Γ x ≠ some (.held t)) ∧
    (∀ T kd o, W2.Ctx.find Γ x ≠ some (.loc (.cont T kd) o)) ∧
    (x ∈ Check.nonDerefNames e → ∀ r, W2.Ctx.find Γ x = some (.ref r) → r.mu = false)

/-- No entry named `x` is a moved local. -/
def NoMv (Γ : W2.Ctx) (x : String) : Prop := ∀ y ∈ Γ, y.1 = x → ∀ t, y.2 ≠ .loc t false

/-- Origins naming no level whose entry is named `x`, by its local or its variant (S2). -/
def OsNoX (Γ : W2.Ctx) (x : String) (os : List W2.Node) : Prop :=
  ∀ n, LvIn n os → nameAt Γ n ≠ some x

/-- No borrow local holds a level whose entry is named `x` (S1b). -/
def NoBr (Γ : W2.Ctx) (x : String) : Prop := ∀ y r, (y, W2.Entry.ref r) ∈ Γ → OsNoX Γ x r.os

/-- A local `e` assigns is moved in check₂'s context under no name: check₂ re-initialises only a
moved local that need not be destroyed (step 8.6), and S1a code consumes no name before it writes
it (`codeS1`), so a write never meets a moved one (S1a). Nor does a borrow hold a level of that
name: S1b code borrows no name before it writes it, so weir's fresh generation of a moved local
(`asgGen`) cuts no borrow's origin (S1b). -/
def AsgOK (Γ : W2.Ctx) (e : Expr) : Prop := ∀ x ∈ asgs e, NoMv Γ x ∧ NoBr Γ x

/-- A borrow entry `find` meets past a pushed prefix `L`: one of `L`'s, or `Γ`'s with no entry of
`L` named so. -/
theorem find_append_ref : ∀ (L : W2.Ctx) {Γ : W2.Ctx} {x : String} {r : W2.RefE},
    W2.Ctx.find (L ++ Γ) x = some (.ref r) →
      (x, W2.Entry.ref r) ∈ L ∨ ((∀ e ∈ L, e.1 ≠ x) ∧ W2.Ctx.find Γ x = some (.ref r))
  | [], _, _, _, h => .inr ⟨by simp, by simpa using h⟩
  | (y, e) :: L, Γ, x, r, h => by
    simp only [List.cons_append, W2.Ctx.find] at h
    split at h
    · rename_i hy
      cases h
      have : y = x := by simpa using hy
      subst this
      exact .inl List.mem_cons_self
    · rename_i hy
      rcases find_append_ref L h with hy' | ⟨hn, h'⟩
      · exact .inl (List.mem_cons_of_mem _ hy')
      · refine .inr ⟨fun e he => ?_, h'⟩
        rcases List.mem_cons.mp he with rfl | he
        · simpa using hy
        · exact hn e he

/-- A list member's whole uses are the list's. -/
theorem nd_mem {a : Expr} : ∀ {as : List Expr}, a ∈ as →
    ∀ x ∈ Check.nonDerefNames a, x ∈ Check.nonDerefNamesList as
  | b :: bs, h, x, hx => by
    simp only [Check.nonDerefNamesList, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl hx
    · exact .inr (nd_mem h x hx)

/-- Closes `∀ x ∈ Check.nonDerefNames e', x ∈ Check.nonDerefNames e` for a subterm `e'` of `e`
(`Vis.sub`'s default). -/
macro "nd_sub" : tactic => `(tactic| first
  | (intro x hx; exact hx)
  | (intro x hx
     simp only [Check.nonDerefNames, Check.nonDerefNamesList, List.mem_append, List.mem_cons,
       List.mem_nil_iff, or_false, false_or]
     simp only [hx, true_or, or_true])
  | (intro x hx
     simp only [Check.nonDerefNames, Check.nonDerefNamesList, List.mem_append, List.mem_cons,
       List.mem_nil_iff, or_false, false_or] at hx ⊢
     grind))

/-- `Vis` of a subterm: fewer names used, and fewer used whole. -/
theorem Vis.sub {Γ : W2.Ctx} {mk : List Bool} {e e' : Expr} (h : Vis Γ mk e)
    (hs : ∀ x ∈ W2.fv e', x ∈ W2.fv e)
    (hn : ∀ x ∈ Check.nonDerefNames e', x ∈ Check.nonDerefNames e := by nd_sub) : Vis Γ mk e' :=
  fun x hx => let h' := h x (hs x hx); ⟨h'.1, h'.2.1, h'.2.2.1, fun hd => h'.2.2.2 (hn x hd)⟩

/-- The local of a binding whose W₂ entry, unmasked, owns a value that must be destroyed. -/
def mdHere (p : Program) : (String × Binding) → W2.Entry → Bool → List Nat
  | (_, .loc id), .loc T o, m => if o = true ∧ m = false ∧ W2.md p T = true then [id] else []
  | _, _, _ => []

/-- The locals weir binds whose W₂ entry, along `Corr`'s alignment, owns a value that must be
destroyed, unmasked (what `Corr` makes the flow own, decision 817). `self` (`.other`, or `.selfS`
of a handler with fields, slice B) has no weir binding. -/
def mdOwnIds (p : Program) : List (String × Binding) → W2.Ctx → List Bool → List Nat
  | bs, (_, e) :: Γ, m :: mk => match e with
    | .other | .selfS _ _ => mdOwnIds p bs Γ mk
    | _ => match bs with
      | [] => []
      | b :: bs => mdHere p b e m ++ mdOwnIds p bs Γ mk
  | _, _, _ => []


/-- No `self` of `Γ` owns fields (`.selfS _ (some _)`: `finally`'s of a handler with fields). -/
def NoSelfFin (Γ : W2.Ctx) : Prop := ∀ y hn fs, (y, W2.Entry.selfS hn (some fs)) ∈ Γ → False

/-- A context below `Γ` in the abort order has a `self` owning fields only where `Γ` has one
(`SelfGLe`: the same fields). -/
theorem NoSelfFin.gle {p : Program} : ∀ {Δ Γ : W2.Ctx}, Soundness.Ctx.GLe p Δ Γ → NoSelfFin Γ →
    NoSelfFin Δ
  | [], [], _, _ => fun _ _ _ h => by simp at h
  | (y, a) :: Δ, (z, b) :: Γ, ⟨hyz, hab, hr⟩, hn => fun x hn' fs hm => by
    subst hyz
    simp only [List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · cases b <;> simp only [Soundness.Entry.GLe] at hab
      rename_i g ob
      obtain ⟨rfl, hm, -⟩ := hab
      cases ob with
      | none => simp at hm
      | some gs => exact hn _ _ gs List.mem_cons_self
    · exact NoSelfFin.gle hr (fun x' a' b' h' => hn x' a' b' (List.mem_cons_of_mem _ h')) _ _ _ hm
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

theorem NoSelfFin.cons {Γ : W2.Ctx} {x : String} {e : W2.Entry}
    (he : ∀ hn fs, e ≠ .selfS hn (some fs)) (h : NoSelfFin Γ) : NoSelfFin ((x, e) :: Γ) :=
  fun y hn fs hm => by
    rcases List.mem_cons.mp hm with hm | hm
    · simp only [Prod.mk.injEq] at hm; exact he hn fs hm.2.symm
    · exact h y hn fs hm

theorem NoSelfFin.bindE {Γ : W2.Ctx} {x : String} {t : Ty} {os : List W2.Node} (h : NoSelfFin Γ) :
    NoSelfFin ((x, W2.bindE t os) :: Γ) :=
  h.cons fun _ _ e => by unfold W2.bindE at e; split at e <;> cases e

theorem NoSelfFin.pushBinds (bs : List (String × Ty)) {Γ : W2.Ctx} (h : NoSelfFin Γ) :
    NoSelfFin (W2.pushBinds bs Γ) := by
  unfold W2.pushBinds
  induction bs generalizing Γ with
  | nil => exact h
  | cons b bs ih => exact ih (h.cons fun _ _ e => by cases e)

theorem NoSelfFin.pushRefs {mt : Bool} {os : List W2.Node} (bs : List (String × Ty)) {Γ : W2.Ctx}
    (h : NoSelfFin Γ) : NoSelfFin (W2.pushRefs mt os bs Γ) := by
  unfold W2.pushRefs
  induction bs generalizing Γ with
  | nil => exact h
  | cons b bs ih => exact ih (h.cons fun _ _ e => by cases e)

theorem NoSelfFin.hold {Γ : W2.Ctx} {H : List String} (h : NoSelfFin Γ) : NoSelfFin (Γ.hold H) := by
  intro y hn fs hm
  simp only [W2.Ctx.hold, List.mem_map] at hm
  obtain ⟨⟨z, e⟩, he, heq⟩ := hm
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, heq⟩ := heq
  split at heq
  · cases e with
    | loc t o => cases o <;> simp [W2.Entry.hold] at heq
    | selfS a o => simp only [W2.Entry.hold] at heq; cases heq; exact h _ _ _ he
    | _ => simp [W2.Entry.hold] at heq
  · subst heq; exact h _ _ _ he

theorem NoSelfFin.view {Γ : W2.Ctx} {H : List String} (h : NoSelfFin Γ) : NoSelfFin (Γ.view H) := by
  intro y hn fs hm
  simp only [W2.Ctx.view, List.mem_map] at hm
  obtain ⟨⟨z, e⟩, he, heq⟩ := hm
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, heq⟩ := heq
  split at heq
  · subst heq; exact h _ _ _ he
  · cases e with
    | selfS a o =>
      cases o with
      | none => simp [W2.Entry.disown] at heq
      | some gs => exact h _ _ _ he
    | ref r => simp only [W2.Entry.disown] at heq; split at heq <;> simp at heq
    | _ => simp [W2.Entry.disown] at heq

theorem NoSelfFin.restore : ∀ {A Γ0 : W2.Ctx}, NoSelfFin A → NoSelfFin (W2.Ctx.restore A Γ0)
  | [], _, h => by simpa [W2.Ctx.restore] using h
  | _ :: _, [], h => by simpa [W2.Ctx.restore] using h
  | (y, a) :: A, (_, b) :: Γ0, h => by
    simp only [W2.Ctx.restore]
    refine NoSelfFin.cons ?_
      (NoSelfFin.restore fun y' hn fs hm => h y' hn fs (List.mem_cons_of_mem _ hm))
    intro hn fs e
    have hr : a.restore b = a ∨ ∃ t, a.restore b = .loc t true := by
      unfold W2.Entry.restore; split
      · exact .inr ⟨_, rfl⟩
      · exact .inl rfl
    rcases hr with hr | ⟨t, hr⟩
    · rw [hr] at e; subst e; exact h y hn fs List.mem_cons_self
    · rw [hr] at e; cases e

theorem NoSelfFin.prune {Γ : W2.Ctx} (h : NoSelfFin Γ) : NoSelfFin Γ.prune := by
  intro y hn fs hm
  simp only [W2.Ctx.prune, List.mem_map] at hm
  obtain ⟨⟨z, e⟩, he, heq⟩ := hm
  cases e with
  | ref r => dsimp only at heq; split at heq <;> simp at heq
  | selfS a o =>
    simp only [Prod.mk.injEq, W2.Entry.selfS.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq; exact h _ _ _ he
  | _ => simp at heq

/-- Outside a handler's unit (no clause context) the related context has no `self` owning fields:
`SelfRel` reads a clause context. -/
theorem CorrN.noSelfFin {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) (hc : s.ctx.clause = none) : NoSelfFin Γ := by
  induction h
  case nil => exact fun _ _ _ hm => by simp at hm
  case selfS h3 _ _ =>
    obtain ⟨-, ⟨_, cl, -, hcl, -⟩, -⟩ := h3
    rw [hc] at hcl; cases hcl
  all_goals
    rename_i ih
    intro y hn fs hm
    rcases List.mem_cons.mp hm with hm | hm
    · simp at hm
    · exact ih y hn fs hm

theorem Corr.noSelfFin {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} (h : Corr p s f G cm bs Γ mk)
    (hc : s.ctx.clause = none) : NoSelfFin Γ :=
  CorrN.noSelfFin h hc

/-- Guard `g` in force at `s`, the simulation at W₂ context `Γ` and mask `mk`: installed at `s1`
after its install-time check from `s0` in `Γ0` (`cm0`, `mk0`), no guard in force there; the
guarded code started in `Γ0.hold H`, which a relation of the install's bindings realizes; `Γ` is
the guarded code's own entries over a refinement `A` of that start context (the stack
invariant's entry for one guard, decision 807). -/
structure GInst (p : Program) (C : W2.Cert) (g : Check.GuardFrame) (s : St) (Γ : W2.Ctx)
    (mk : List Bool) (s0 s1 : St) (Γ0 : W2.Ctx) (cm0 : Int) (mk0 : List Bool) (H : List String) :
    Prop where
  inv0 : Inv p C s0 Γ0 cm0 mk0
  ctl1 : Ctl p s0 s1
  winv1 : WInv p s1
  guards1 : s1.ctx.guards = []
  at_ : GuardAt s1 g s
  known : s.known = s0.known
  start : ∃ f0 G0, Corr p s1 f0 G0 cm0 (binds s1.ctx) (Γ0.hold H) mk0
  /-- The guard's block is S1 code with the side conditions (slice G); in a clause body it borrows
  nothing (`clauseB`). -/
  inst : codeS1 g.body = true ∧ synOK g.body = true ∧
    (s0.ctx.clause ≠ none → bfree g.body = true) ∧ Vis Γ0 mk0 g.body
  /-- The guard's block is `W4.argsIn` code, as the unit's (its operands after a borrow one are
  atomic, `SimAt`'s premise). -/
  args : W4.argsIn (W4.sigOf p) g.body = true
  /-- The guarded code holds every local the guard names (`W2.Ctx.hold`): a local the start
  context owns that the guard names is no entry the guarded code can own outright. -/
  names : ∀ x ∈ W2.fv g.body, x ∈ H
  /-- The guard was installed where no `self` owns fields (`GImm`'s last conjunct at its
  `on_abort`). -/
  nsf : NoSelfFin Γ0
  /-- The guarded code's own entries over `A`, a refinement of its start. -/
  split : ∃ Γ1 A mk1, Γ = Γ1 ++ A ∧ mk = mk1 ++ mk0 ∧
    Γ1.length = ((s.ctx.scopes.take (s.ctx.scopes.length - g.depth)).flatMap List.reverse).length ∧
    mk1.length = Γ1.length ∧ (∀ e ∈ Γ1, e.1 ≠ "self") ∧ KW.Soundness.Ctx.GLe p A (Γ0.hold H)

theorem capsU_cons_other {p : Program} {C : W2.Cert} {Γ : W2.Ctx} {x : String} {e : W2.Entry}
    (h : ∀ x sg, capSig (W2.Ctx.find Γ x) = some sg → sg ∈ SigU p C) (he : capSig (some e) = none) :
    ∀ y sg, capSig (W2.Ctx.find ((x, e) :: Γ) y) = some sg → sg ∈ SigU p C := by
  intro y sg hf
  simp only [W2.Ctx.find] at hf
  split at hf
  · rw [he] at hf; cases hf
  · exact h y sg hf

/-- A capability entry at signature `s` keeps every signature found in `SigU` (decision 2483: a
capability or an instance). -/
theorem capsU_cons_sig {p : Program} {C : W2.Cert} {Γ : W2.Ctx} {x : String} {e : W2.Entry}
    {s : W2.Sig} (h : ∀ x sg, capSig (W2.Ctx.find Γ x) = some sg → sg ∈ SigU p C)
    (he : capSig (some e) = some s) (hs : s ∈ SigU p C) :
    ∀ y sg, capSig (W2.Ctx.find ((x, e) :: Γ) y) = some sg → sg ∈ SigU p C := by
  intro y sg hf
  simp only [W2.Ctx.find] at hf
  split at hf
  · rw [he] at hf; cases hf; exact hs
  · exact h y sg hf

/-- The locals weir binds whose W₂ entry an enclosing guard holds, along `Corr`'s alignment. -/
def heldIds : List (String × Binding) → W2.Ctx → List Bool → List Nat
  | bs, (_, .other) :: Γ, _ :: mk | bs, (_, .selfS _ _) :: Γ, _ :: mk => heldIds bs Γ mk
  | (_, .loc id) :: bs, (_, .held _) :: Γ, _ :: mk => id :: heldIds bs Γ mk
  | _ :: bs, _ :: Γ, _ :: mk => heldIds bs Γ mk
  | _, _, _ => []

/-- No guard in force sits above `t`: an abort to `t` crosses none. -/
def GuardsLe (s : St) (t : Int) : Prop := ∀ g ∈ s.ctx.guards, g.level ≤ t

/-- What an abort record to the `with` at level `t` keeps of the weir locals its outer holders
name (G2 (c)): a borrow entry whose local sits at or below `t` names, through the level map `ν`, a
local above `t` only if it is dead on the record `F` (`DeadF`): the abort's `unwind` left every
local above `t` unowned, and a copy `.var` one held by an outer local makes `unwoundHolders` report
(Check.lean). -/
def RecDeadL (p : Program) (s : St) (F : Flow) (t : Int) (bs : List (String × Binding))
    (Γ : W2.Ctx) (ν : Nat → Option Nat) : Prop :=
  ∀ m r, W2.Ctx.ent Γ m = some (.ref r) → ∀ id, nuOf bs Γ m = some id → lvlOf s id ≤ t →
    ∀ n, LvIn n r.os → ∀ j, ν n = some j → t < lvlOf s j →
      j < s.ctx.locals.size ∧ DeadF p s F j = true

/-- `RecDeadL`, and every level a `let` popped from the record (at or above the context's length)
maps to an existing `let` local above `t` (one the `with`'s body declared). -/
def RecDead (p : Program) (s : St) (F : Flow) (t : Int) (bs : List (String × Binding))
    (Γ : W2.Ctx) (ν : Nat → Option Nat) : Prop :=
  (∀ n j, Γ.length ≤ n → ν n = some j → j < s.ctx.locals.size ∧ t < lvlOf s j ∧
    (s.ctx.locals.getD j default).kind = .var) ∧
    RecDeadL p s F t bs Γ ν

/-- A dead holder of an abort record (G2 (c)): `DeadH`'s witness, unbound either in the record's
bindings `bs` or at `s`. A record's flow is never written, only joined, so a witness the state
binds again (an inner local of a guarded code, back in scope after the guard's run) cannot revive;
at the `with`'s join, whose bindings are `bs`, it is `DeadH` (`DeadHR.toH`). -/
def DeadHR (p : Program) (s : St) (F : Flow) (bs : List (String × Binding)) (id : Nat) : Prop :=
  ∃ j ∈ F.orig id, j ≠ id ∧ j < s.ctx.locals.size ∧
    (j ∉ locIds bs ∨ j ∉ locIds (binds s.ctx)) ∧
    (s.ctx.locals.getD j default).kind = .var ∧ DeadF p s F j = true

theorem DeadH.toR {p : Program} {s : St} {F : Flow} {id : Nat} (h : DeadH p s F id)
    (bs : List (String × Binding)) : DeadHR p s F bs id :=
  let ⟨j, hj, hne, hlt, hub, hv, hd⟩ := h; ⟨j, hj, hne, hlt, .inr hub, hv, hd⟩

/-- A record's dead holder is `DeadH` where the state binds nothing beyond `bs`. -/
theorem DeadHR.toH {p : Program} {s : St} {F : Flow} {bs : List (String × Binding)} {id : Nat}
    (h : DeadHR p s F bs id) (hbs : ∀ j ∈ locIds (binds s.ctx), j ∈ locIds bs) : DeadH p s F id :=
  let ⟨j, hj, hne, hlt, hub, hv, hd⟩ := h
  ⟨j, hj, hne, hlt, hub.elim (fun h' h'' => h' (hbs j h'')) fun h => h, hv, hd⟩

theorem DeadHR.keep {p : Program} {s : St} {F F' : Flow} {bs : List (String × Binding)} {id : Nat}
    (h : DeadHR p s F bs id)
    (ho : ∀ k, (k = id ∨ k < s.ctx.locals.size) → ∀ j ∈ F.orig k, j ∈ F'.orig k)
    (hown : ∀ j < s.ctx.locals.size, F.get j = false → F'.get j = false) : DeadHR p s F' bs id := by
  obtain ⟨j, hj, hne, hlt, hub, hv, hd⟩ := h
  refine ⟨j, ho id (.inl rfl) j hj, hne, hlt, hub, hv, ?_⟩
  unfold DeadF at hd ⊢
  have := hown j hlt
  cases hg : F.get j <;> simp_all

theorem DeadHR.of_locals {p : Program} {s s' : St} {F : Flow} {bs : List (String × Binding)}
    {id : Nat} (h : DeadHR p s F bs id)
    (hl : ∀ j < s.ctx.locals.size, j < s'.ctx.locals.size ∧
      s'.ctx.locals.getD j default = s.ctx.locals.getD j default)
    (hb : ∀ j < s.ctx.locals.size, j ∉ locIds (binds s.ctx) → j ∉ locIds (binds s'.ctx) := by
      first | exact fun _ _ h => h | simp_all) : DeadHR p s' F bs id := by
  obtain ⟨j, hj, hne, hlt, hub, hv, hd⟩ := h
  refine ⟨j, hj, hne, (hl j hlt).1, hub.imp (fun h => h) (hb j hlt), by rw [(hl j hlt).2]; exact hv, ?_⟩
  unfold DeadF at hd ⊢; rw [(hl j hlt).2]; exact hd

theorem DeadHR.of_get {p : Program} {s s' : St} {F : Flow} {bs : List (String × Binding)} {id : Nat}
    (h : DeadHR p s F bs id)
    (hs : ∀ (j : Nat) (l : Local), s.ctx.locals[j]? = some l → s'.ctx.locals[j]? = some l)
    (hb : ∀ j < s.ctx.locals.size, j ∉ locIds (binds s.ctx) → j ∉ locIds (binds s'.ctx) := by
      first | exact fun _ _ h => h | simp_all) : DeadHR p s' F bs id :=
  h.of_locals (fun j hj => by
    have h0 : s.ctx.locals[j]? = some s.ctx.locals[j] := Array.getElem?_eq_getElem hj
    have h1 := hs j _ h0
    exact ⟨(Array.getElem?_eq_some_iff.mp h1).1,
      by simp only [Array.getD_eq_getD_getElem?, h0, h1]⟩) hb

/-- A record's dead holder under other bindings naming no further local. -/
theorem DeadHR.bs {p : Program} {s : St} {F : Flow} {bs bs' : List (String × Binding)} {id : Nat}
    (h : DeadHR p s F bs id) (hb : ∀ j ∈ locIds bs', j ∈ locIds bs) : DeadHR p s F bs' id :=
  let ⟨j, hj, hne, hlt, hub, hv, hd⟩ := h
  ⟨j, hj, hne, hlt, hub.imp (fun h' h'' => h' (hb j h'')) fun h => h, hv, hd⟩

/-- An abort record to the `with` at level `t` (slice G): its own level map `ν`, which agrees with
the alignment's `nuOf` on every level the context has but keeps the weir local of a level a `let`
popped from the record without pruning it. Dead holders are exempt (`DeadHR`, G2 (c)), as in
`Corr`; what the outer holders name above `t` is dead (`RecDead`), so the `with`'s join may prune
them. -/
def RecRel (p : Program) (s : St) (F : Flow) (t : Int) (cm : Int) (bs : List (String × Binding))
    (Γ : W2.Ctx) (mk : List Bool) : Prop :=
  ∃ ν, (∀ n < Γ.length, ν n = nuOf bs Γ n) ∧
    CorrN p s F (fun _ => False) (DeadHR p s F bs) ν cm bs Γ mk ∧ RecDead p s F t bs Γ ν

/-- A record `Corr` relates is `RecRel`, given what its outer holders name above `t` is dead. -/
theorem RecRel.of_corr {p : Program} {s : St} {F : Flow} {t cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : Corr p s F (fun _ => False) cm bs Γ mk) (hd : RecDeadL p s F t bs Γ (nuOf bs Γ)) :
    RecRel p s F t cm bs Γ mk :=
  ⟨nuOf bs Γ, fun _ _ => rfl, h.X_mono fun _ d => d.toR bs,
    fun _ _ hn hj => absurd (nuOf_lt hj) (by omega), hd⟩

/-- A record relation with a record's dead holders (`DeadHR`) is `RecRel`, given `RecDeadL`. -/
theorem RecRel.of_corrR {p : Program} {s : St} {F : Flow} {t cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s F (fun _ => False) (DeadHR p s F bs) (nuOf bs Γ) cm bs Γ mk)
    (hd : RecDeadL p s F t bs Γ (nuOf bs Γ)) : RecRel p s F t cm bs Γ mk :=
  ⟨nuOf bs Γ, fun _ _ => rfl, h, fun _ _ hn hj => absurd (nuOf_lt hj) (by omega), hd⟩

/-- `corr_ctx` of an abort record (`RecRel`): the locals, clause and frame node kept, no
further existing local bound (`hb`, automatic where the bindings are kept). -/
theorem RecRel.of_ctx {p : Program} {s s' : St} {F : Flow} {t cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (hl : s'.ctx.locals = s.ctx.locals) (hc : s'.ctx.clause = s.ctx.clause)
    (hf : s'.ctx.frame = s.ctx.frame) (h : RecRel p s F t cm bs Γ mk)
    (hb : ∀ j < s.ctx.locals.size, j ∉ locIds (binds s.ctx) → j ∉ locIds (binds s'.ctx) := by
      first | exact fun _ _ h => h | simp_all)
    (hh : HdrEq s.ctx s'.ctx := by exact ⟨rfl, rfl, rfl, rfl⟩) : RecRel p s' F t cm bs Γ mk := by
  obtain ⟨ν, hν, h, hd⟩ := h
  refine ⟨ν, hν, (corr_ctx hl hc hf h hh).X_mono fun _ hd => hd.of_get (fun _ _ h => by rw [hl]; exact h) hb, ?_⟩
  unfold RecDead RecDeadL lvlOf DeadF at *
  rw [hl]; exact hd

/-- The record `s'` keeps at `t` for an abort through `c` across guard `g` (installed from `s0` in
`Γ0` at `cm0`, `mk0`), where `A` is the abort's context cut to the install's: check₂ runs `g` on
`A` with the guard's locals given back (`W2.guardArr`), and where that run is not `!`, the record
is live and realizes its output (decision 805; the edge check's run gives it whatever `c` is, so a
`with`'s escape through another capability reads the body's record, decision 820). -/
def CrossRec (p : Program) (C : W2.Cert) (g : Check.GuardFrame) (s0 : St) (Γ0 : W2.Ctx) (cm0 : Int)
    (mk0 : List Bool) (s' : St) (t : Int) (_c : String) (A : W2.Ctx) : Prop :=
  ∃ F, s'.aborted.lookup t = some F ∧ ∃ og, W2.chk p C (W2.Ctx.restore A Γ0).prune g.body = some og ∧
    (og.ty ≠ .never → F.dead = false ∧ RecRel p s' F t cm0 (binds s0.ctx) og.ctx mk0)

/-- What the guarded code leaves of the install's part `A` of an abort record, for the guard's
run on it (G2): its borrows name install levels only (`outerAsg`, `chk_outerBnd`), so check₂'s
prune kills nothing, and the block's assigned names are no moved local and held by no borrow
(`synOK`'s disjointness, `chk_noMvO`, `chk_noBrO`; trivial while the block assigns nothing). -/
def CutOK (A : W2.Ctx) (g : Expr) : Prop := ABnd A ∧ AsgOK A g

/-- An abort through `c` to `t` from context `L`, inside the guarded code of a guard in force
above `t` at `s` (W₂ context `Γ`, mask `mk`): for each entry of that guard (`GInst`), the record
`CrossRec` describes, `A` the suffix of `L` the install's context is the refinement of. -/
def CrossAb (p : Program) (C : W2.Cert) (s : St) (Γ : W2.Ctx) (mk : List Bool) (s' : St) (t : Int)
    (c : String) (L : W2.Ctx) : Prop :=
  ∀ g ∈ s.ctx.guards, t < g.level → ∀ s0 s1 Γ0 cm0 mk0 H, GInst p C g s Γ mk s0 s1 Γ0 cm0 mk0 H →
    ∀ Γ1 A, L = Γ1 ++ A → A.length = Γ0.length → CutOK A g.body → CrossRec p C g s0 Γ0 cm0 mk0 s' t c A

/-- R-Edge after the guard in force at an abort point through `c` with context `L` reaching `t`,
inside its guarded code at `s` (W₂ context `Γ`, mask `mk`): for each entry of that guard
(`GInst`), check₂'s run of it on `A`, the suffix of `L` the install's context is the refinement
of, with the guard's locals given back (`W2.guardArr`), succeeds with no abort point of its own at
type `unit` or `!`, and where it completes, its context owes nothing down to `c` and owns no
must-destroy local above `t`: weir's abort path, run through the guard, ends none owed (decision
2880's judgement). Existence (slice G): weir's run of `g` at the abort point (`unwind`'s
`runGuard`) gives check₂'s. -/
def CrossOk (p : Program) (C : W2.Cert) (s : St) (Γ : W2.Ctx) (mk : List Bool) (t : Int)
    (c : String) (L : W2.Ctx) : Prop :=
  ∀ g ∈ s.ctx.guards, t < g.level → ∀ s0 s1 Γ0 cm0 mk0 H, GInst p C g s Γ mk s0 s1 Γ0 cm0 mk0 H →
    ∀ Γ1 A, L = Γ1 ++ A → A.length = Γ0.length → CutOK A g.body → ∃ og,
      W2.chk p C (W2.Ctx.restore A Γ0).prune g.body = some og ∧ og.arr = [] ∧
      (og.ty = .unit ∨ og.ty = .never) ∧
      (og.ty ≠ .never → (NameLv s0 c t → W2.Ctx.abortFreeTo p og.ctx c = true) ∧
        ∀ id ∈ mdOwnIds p (binds s0.ctx) og.ctx mk0, lvlOf s0 id ≤ t)

/-- A node a value's origins may hold (S1b): outside the unit, or a local by level, or its variant
(S2), or the variant of a borrow parameter's referent (S3). No `.stale`: a value is read off
origins `check₂` found alive. -/
def ValNode : W2.Node → Prop
  | .ext | .frame | .loc _ | .variant _ none | .variantOut => True
  | _ => False

theorem LiveNode.val {n : W2.Node} (h : LiveNode n) : ValNode n := by
  cases n <;> simp_all [LiveNode, ValNode]

/-- φ of a value (decision 2482, S1b): weir's origins `os` hold the frame node when check₂'s origins
`os₂` of a value of type `t` hold `.frame`; `.ext` only outside a clause; the weir local the
level map `ν` gives a `.loc n` (or `.variant n none`, S2) one; `.variantOut` only in a suspending
clause (S3). -/
def PhiVal (s : St) (ν : Nat → Option Nat) (os : List Nat) (t : Ty) (os₂ : List W2.Node) : Prop :=
  (W2.Node.frame ∈ W2.tyOs t os₂ → ∃ fr, s.ctx.frame = some fr ∧ fr ∈ os) ∧
  (W2.Node.ext ∈ W2.tyOs t os₂ → s.ctx.clause = none) ∧
  (∀ n, LvIn n (W2.tyOs t os₂) → ∃ j, ν n = some j ∧ j ∈ os) ∧
  (W2.Node.variantOut ∈ W2.tyOs t os₂ → OutK s)

/-- φ of operands (decision 2482, S1b): weir's per-operand origins `oss` hold the frame node when
check₂'s pending origins `aos` hold `.frame`; `.ext` only outside a clause; the weir local the
level map `ν` gives a `.loc n` (or `.variant n none`, S2) one; `.variantOut` only in a suspending
clause (S3). -/
def PhiOs (s : St) (ν : Nat → Option Nat) (oss : List (List Nat)) (aos : List W2.Node) : Prop :=
  (W2.Node.frame ∈ aos → ∃ fr, s.ctx.frame = some fr ∧ ∃ os ∈ oss, fr ∈ os) ∧
  (W2.Node.ext ∈ aos → s.ctx.clause = none) ∧
  (∀ n, LvIn n aos → ∃ j, ν n = some j ∧ ∃ os ∈ oss, j ∈ os) ∧
  (W2.Node.variantOut ∈ aos → OutK s)

/-- A property of every level's entry extends to a pushed entry that has it. -/
theorem ent_push {Q : Nat → W2.Entry → Prop} {a : String × W2.Entry} {Γ : W2.Ctx}
    (h : ∀ n e, Γ.ent n = some e → Q n e) (ha : Q Γ.length a.2) :
    ∀ n e, W2.Ctx.ent (a :: Γ) n = some e → Q n e := by
  intro n e hn
  rcases Nat.lt_or_ge n Γ.length with hlt | hge
  · rw [ent_cons_lt hlt] at hn; exact h n e hn
  · have := ent_lt hn
    obtain rfl : n = Γ.length := by simp at this; omega
    rw [ent_cons_top] at hn; cases hn; exact ha

/-- What `Ctx.Bnd` asks of the entry `e` at level `n` (borrows below `L`). -/
abbrev BndQ (L n : Nat) (e : W2.Entry) : Prop :=
  (∀ r, e = .ref r → KW.Soundness.OsBnd L r.os) ∧ (∀ i, e = .inst i → ∀ m ∈ i.reach.getD [], m < n)

/-- `CorrN`'s borrows name only levels `ν` maps (below `L`), and its instances reach below them. -/
theorem CorrN.bndEnt {p : Program} {s : St} {f : Check.Flow} {G X : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    {L : Nat} (h : CorrN p s f G X ν cm bs Γ mk) (hν : ∀ n j, ν n = some j → n < L) :
    ∀ n e, Γ.ent n = some e → BndQ L n e := by
  induction h with
  | nil => intro n e hn; simp [W2.Ctx.ent] at hn
  | loc _ _ _ _ _ _ ih | masked _ _ _ ih | held _ _ _ _ ih | cap _ _ _ _ ih | self _ _ _ ih
  | selfS _ _ _ _ ih =>
    exact ent_push (Q := BndQ L) ih ⟨fun _ e => (nomatch e), fun _ e => (nomatch e)⟩
  | inst _ _ _ _ h5 _ _ ih =>
    exact ent_push (Q := BndQ L) ih ⟨fun _ e => (nomatch e), fun _ e => by
      cases e; exact fun m hm => (h5 m hm).1⟩
  | ref _ _ hr hφ _ ih =>
    refine ent_push (Q := BndQ L) ih ⟨fun _ e => ?_, fun _ e => nomatch e⟩
    cases e
    intro o ho m hm
    have hl := hr.1 o ho
    cases o with
    | loc k =>
      cases hm
      obtain ⟨j, hj, -⟩ := hφ.2.2.1 _ (.inl ho)
      exact hν _ _ hj
    | variant k g =>
      cases g with
      | none =>
        cases hm
        obtain ⟨j, hj, -⟩ := hφ.2.2.1 _ (.inr ho)
        exact hν _ _ hj
      | some _ => simp [LocNode] at hl
    | ext | frame | stale | variantOut => cases hm
    | _ => simp [LocNode] at hl

/-- `Corr`'s contexts name only levels they have (S1b): a `.loc n` origin is mapped by `nuOf`, which
names only levels the context has (`nuOf_lt`); what an instance reaches is below it. -/
theorem Corr.bnd {p : Program} {s : St} {f : Check.Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : Corr p s f G cm bs Γ mk) : KW.Soundness.Ctx.Bnd Γ :=
  have hb := CorrN.bndEnt (L := Γ.length) h fun _ _ hj => nuOf_lt hj
  ⟨fun n r hn => (hb n _ hn).1 r rfl, fun n i hn => (hb n _ hn).2 i rfl⟩

/-- What a quiet check of an expression with W₂ outcome `o` (value `i`, final state `s'`)
establishes, from `s` in `Γ`: a value of a W₂ type, or a borrow of what outlives the unit
(decision 1162) or of a local by level (S1b) whose weir origins are check₂'s through the level map
(`PhiVal`, decision 2482). `E` is the `let` chain the checked code ends a block of (weir's `block`,
S1b): a holder of it a chain `let`'s end pruned may be dead in `o.ctx` (`Ex`), since the chain's
scope ends report or pop it before any code reads it; `Post` has none. -/
structure PostE (p : Program) (C : W2.Cert) (s : St) (Γ : W2.Ctx) (cm : Int) (mk : List Bool)
    (E : List Nat) (o : W2.Out) (i : Check.Info) (s' : St) : Prop where
  ctl : Ctl p s s'
  winv : WInv p s'
  ok : o.ty ≠ .never →
    CorrX p s' s'.flow (Guarded s') (Ex E s' s'.flow) cm (binds s.ctx) o.ctx mk ∧
    s'.flow.dead = false ∧ i.ty = CTy.of o.ty ∧
    (W4.tyW4 o.ty = true ∧ ∀ n ∈ o.os, ValNode n) ∧
    PhiVal s' (nuOf (binds s.ctx) o.ctx) i.origins o.ty o.os
  eff : ∀ r ∈ o.arr, ∃ t, NameLv s r.cap t ∧ t ∈ i.eff.aborts.map (·.1)
  /-- The record of an abort point's `with` level no guard in force sits above realizes its
  context (`RecRel`, slice G). -/
  ab : ∀ r ∈ o.arr, ∀ t, ALv s r.cap r.ops t → t ∈ s.ctx.withs → GuardsLe s t →
    ∃ F, s'.aborted.lookup t = some F ∧
    F.dead = false ∧ RecRel p s' F t cm (binds s.ctx) r.ctx mk
  /-- R-Edge on pending operands: an abort point owes no must-destroy operand above its target. -/
  pend : ∀ r ∈ o.arr, ∀ t, ALv s r.cap r.ops t → ∀ id ∈ s.ctx.pending, t < lvlOf s id →
    s.flow.get id = true → Check.mustDestroy p (s.ctx.locals.getD id default).ty = false
  /-- R-Edge after the guard in force: its run on an abort point's context owes nothing above a
  level the point reaches (`CrossOk`). -/
  crossOk : ∀ r ∈ o.arr, ∀ t, ALv s r.cap r.ops t → CrossOk p C s Γ mk t r.cap r.ctx
  /-- An abort to `self` is a `fallible` clause's `abort(v)`, its value of the clause's type and a W₄
  type (a borrow borrows nothing, decision 2480). -/
  selfOk : ∀ r ∈ o.arr, r.cap = "self" → ∃ cl, s.ctx.clause = some cl ∧ cl.kind = .fallible ∧
    (r.val = .never ∨ cl.withTy.hasErr = true ∨
      (cl.withTy.same (CTy.of r.val) = true ∧ W4.tyW4 r.val = true))
  /-- Weir's edge for an abort point through a capability has, per op it is by, a cause that
  holds at its W₂ signature (what lets a `with` keep a clause's escape, decision 334). -/
  cause : ∀ r ∈ o.arr, ∀ ci, ((binds s.ctx).find? (·.1 == r.cap)).map (·.2) = some (.cap ci) →
    ∀ sg, capSig (W2.Ctx.find Γ r.cap) = some sg → CauseOps i.eff ci sg r.ops
  /-- An abort point's escapes are edges of the expression, with their causes (`escape_into`). -/
  escEff : ∀ r ∈ o.arr, ∀ t fs, EscLv s r.cap r.ops t fs →
    t ∈ i.eff.aborts.map (·.1) ∧ ∀ c ∈ fs, c ∈ i.eff.abortsWhy (· == t)
  /-- R-Edge on the arrival: every local an unmasked entry of an abort point's context owns and
  must destroy sits at or below each level the point reaches, so the context owes nothing down
  to a capability bound there (`abortFreeTo`, `corr_gle_abortFreeTo`; decision 819). Not of an
  abort to `self`: a `!` guard passes its record on with the guard's context (`W2.guardArr`). -/
  afT : ∀ r ∈ o.arr, r.cap ≠ "self" → ∀ t, ALv s r.cap r.ops t →
    ∀ id ∈ mdOwnIds p (binds s.ctx) r.ctx mk, lvlOf s id ≤ t
  /-- One the guard in force sits above: what the guard's run on it leaves (decision 805). -/
  abX : ∀ r ∈ o.arr, ∀ t, ALv s r.cap r.ops t → t ∈ s.ctx.withs →
    CrossAb p C s Γ mk s' t r.cap r.ctx

/-- `PostE` with no block exemption: what every statement but a `let` chain's reads. -/
abbrev Post (p : Program) (C : W2.Cert) (s : St) (Γ : W2.Ctx) (cm : Int) (mk : List Bool)
    (o : W2.Out) (i : Check.Info) (s' : St) : Prop :=
  PostE p C s Γ cm mk [] o i s'

/-! ## The simulation statements, per fuel -/

mutual
/-- Nesting depth of an expression within its code unit (a `with` checks no clause since decision
334: its handler's clauses are their own unit). An `on_abort` counts its guard on top of the guarded
code: weir runs the guard at an abort point inside it (`runGuard`) with the fuel left there. -/
def wd : Expr → Nat
  | .let_ _ _ _ a b | .seq _ a b | .bin _ _ a b => max (wd a) (wd b) + 1
  | .onAbort _ a b => wd a + wd b + 1
  | .if_ _ c t e => max (wd c) (max (wd t) (wd e)) + 1
  | .event _ e | .abort _ e | .resume _ _ e | .assign _ _ e => wd e + 1
  | .match_ _ _ e _ bodies => max (wd e) (wdL bodies) + 1
  | .call _ _ _ _ args | .perform _ _ _ args | .variant _ _ _ args => wdL args + 1
  | .with_ _ _ _ _ args body => max (wdL args) (wd body) + 2
  | _ => 1
def wdL : List Expr → Nat
  | [] => 0
  | e :: es => max (wd e) (wdL es)
end

theorem wd_le_wdL : ∀ (es : List Expr) {e : Expr}, e ∈ es → wd e ≤ wdL es
  | x :: xs, e, h => by
    simp only [wdL]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (wd_le_wdL xs h) (Nat.le_max_right _ _)


/-- The guard stack at a point of the simulation (decision 808): every guard in force has its
entry (`GInst`), and its block is shallow enough for the fuel `gf` the point's check leaves
(`runGuard` checks it there with that fuel); a guard is in force only over code with no
`on_abort` of its own (`ng`, `synOK`'s nested-guard clause), so each one is installed with none in
force. -/
structure GH (p : Program) (C : W2.Cert) (s : St) (Γ : W2.Ctx) (mk : List Bool) (ng : Bool)
    (gf : Nat) : Prop where
  stack : ∀ g ∈ s.ctx.guards, ∃ s0 s1 Γ0 cm0 mk0 H, GInst p C g s Γ mk s0 s1 Γ0 cm0 mk0 H
  fuel : ∀ g ∈ s.ctx.guards, 3 * wd g.body < gf
  nest : s.ctx.guards = [] ∨ ng = true

/-- What the simulation asks of the context the code runs in (G2 (a)): the mask closure
(`MaskCl`: an unmasked borrow reaches only unmasked levels, given at a guard's view by
`guardLvls`, kept by `chk_maskCl`); in a clause body, where `clauseB` makes code holding a guard
borrow nothing, such code and code under a guard in force borrow nothing over an immortal context
(restriction 1); and code under a guard in force takes no payload borrow (`guardSide`,
restriction 6). A clause body holding an `abort` may borrow (decision 3750). Code holding a guard,
or under one, runs where no `self` owns fields (slice B: such a `self` is `finally`'s of a handler
with fields, whose body has no guard, `DeclW3.finGuard`). -/
def GImm (s : St) (Γ : W2.Ctx) (mk : List Bool) (hasG bf tp : Bool) : Prop :=
  MaskCl Γ mk ∧
  ((hasG = true ∨ s.ctx.guards ≠ []) ∧ s.ctx.clause ≠ none → bf = true ∧ ImmCtx Γ) ∧
  (s.ctx.guards ≠ [] → tp = false) ∧
  (hasG = true ∨ s.ctx.guards ≠ [] → NoSelfFin Γ)

/-- What weir's check of `e` at fuel `n` (via `run`) and `chk` agree on, from every state the
invariant relates to `Γ`: `chk` succeeds with an outcome the run realises. `E s` is the `let` chain
the run may end a block of (`PostE`, S1b): weir's `block` for `chkKind`, the given one for
`chkChain`, none for `chkExpr` and `chkBlock` (`WInv0.kb`: they start a block of their own). -/
def SimAtE (p : Program) (C : W2.Cert) (run : Expr → Check.M Check.Info) (e : Expr) (gf : Nat)
    (E : St → List Nat) : Prop :=
  ∀ s Γ cm mk, codeS1 e = true → synOK e = true → W4.argsIn (W4.sigOf p) e = true →
    Vis Γ mk e → AsgOK Γ e →
    GImm s Γ mk (hasGuard e) (bfree e) (Check.takesPayload e) →
    Inv p C s Γ cm mk → GH p C s Γ mk (noGuard e) gf →
    QS (run e) s fun i s' => ∃ o, W2.chk p C Γ e = some o ∧ PostE p C s Γ cm mk (E s) o i s' ∧
      -- an abort point outside this unit's `with`s owes nothing unguarded (a guard re-contexts
      -- its arrivals, so only without one)
      (noGuard e = true → ∀ r ∈ o.arr, ∀ t, ALv s r.cap r.ops t → t ∉ s.ctx.withs →
        r.ctx.abortFree p = true)

/-- `SimAtE` with no block exemption. -/
abbrev SimAt (p : Program) (C : W2.Cert) (run : Expr → Check.M Check.Info) (e : Expr) (gf : Nat) :
    Prop :=
  SimAtE p C run e gf fun _ => []

/-- The fuel bound `gf` a guard's block in force must keep below (`GH.fuel`): what a point
inside the checked expression has left for `runGuard`'s `chkBlock` (decision 808). -/
def SimE (p : Program) (C : W2.Cert) (n : Nat) : Prop :=
  ∀ e, 3 * wd e < n → SimAt p C (Check.chkExpr n) e (n - 3 * wd e)
def SimK (p : Program) (C : W2.Cert) (n : Nat) : Prop :=
  ∀ e, 3 * wd e < n + 1 → SimAtE p C (Check.chkKind n) e (n + 1 - 3 * wd e) fun s => s.ctx.block
def SimB (p : Program) (C : W2.Cert) (n : Nat) : Prop :=
  ∀ e, 3 * wd e + 1 < n → SimAt p C (Check.chkBlock n) e (n - 1 - 3 * wd e)
def SimC (p : Program) (C : W2.Cert) (n : Nat) : Prop :=
  ∀ e blk, 3 * wd e + 1 < n → SimAtE p C (Check.chkChain n blk) e (n - 1 - 3 * wd e) fun _ => blk

/-- Operands: weir's `chkArgs` against `W2.chkArgs` from no pending operand. A parameter may be a
borrow anywhere: the operands after the first borrow one are atomic (`W4.argsOkTs`, the unit's
`W4.argsIn` code), so `W2.chkArgs` checks them above its pending `""` entries as below them
(`chkArgs_pend`), and what the operands borrow outlives the unit, weir's held origins holding the
frame node where check₂'s hold `.frame` (`PhiOs`, decision 2482). -/
def SimA (p : Program) (C : W2.Cert) (n : Nat) : Prop :=
  ∀ (ts : List Ty) (args : List Expr) (extra : List String) (line : Nat) s Γ cm mk,
    3 * wdL args + 1 < n → codesS1 args = true → asgsL args = [] → synOKL args = true →
    W4.argsIns (W4.sigOf p) args = true → (∀ a ∈ args, Vis Γ mk a) →
    ts.all W4.tyW4 = true → W4.argsOkTs ts args = true →
    GImm s Γ mk (hasGuardL args) (bfreeL args) (args.any Check.takesPayload) →
    Inv p C s Γ cm mk → GH p C s Γ mk (noGuardL args) (n - 1 - 3 * wdL args) →
    QS (Check.chkArgs n (ts.map CTy.of) args extra line) s fun r s' =>
      r.2.1.length = args.length ∧
      -- weir's `chkArgs` does not compare operand types; its caller does (`expectTy`)
      ((∀ q ∈ (ts.map CTy.of).zip r.2.1, q.2 = .never ∨ q.2.hasErr = true ∨ q.1.same q.2 = true) →
      ∃ Γ' arr dead aos, W2.chkArgs p C Γ [] ts args = some (Γ', arr, dead, aos) ∧
        Ctl p s s' ∧ WInv p s' ∧
        (dead = false → Corr p s' s'.flow (Guarded s') cm (binds s.ctx) Γ' mk ∧
          s'.flow.dead = false ∧ r.2.1 = ts.map CTy.of ∧ (∀ n ∈ aos, ValNode n) ∧
          PhiOs s' (nuOf (binds s.ctx) Γ') r.2.2.1 aos) ∧
        (∀ r' ∈ arr, ∃ t, NameLv s r'.cap t ∧ t ∈ r.1.aborts.map (·.1)) ∧
        (∀ r' ∈ arr, ∀ t, ALv s r'.cap r'.ops t → t ∈ s.ctx.withs → GuardsLe s t →
          ∃ F, s'.aborted.lookup t = some F ∧
          F.dead = false ∧ RecRel p s' F t cm (binds s.ctx) r'.ctx mk) ∧
        (∀ r' ∈ arr, ∀ t, ALv s r'.cap r'.ops t → ∀ id ∈ s.ctx.pending, t < lvlOf s id →
          s.flow.get id = true → Check.mustDestroy p (s.ctx.locals.getD id default).ty = false) ∧
        (noGuardL args = true → ∀ r' ∈ arr, ∀ t, ALv s r'.cap r'.ops t → t ∉ s.ctx.withs →
          r'.ctx.abortFree p = true) ∧
        (∀ r' ∈ arr, ∀ t, ALv s r'.cap r'.ops t → CrossOk p C s Γ mk t r'.cap r'.ctx) ∧
        (∀ r' ∈ arr, r'.cap = "self" → ∃ cl, s.ctx.clause = some cl ∧ cl.kind = .fallible ∧
          (r'.val = .never ∨ cl.withTy.hasErr = true ∨
            (cl.withTy.same (CTy.of r'.val) = true ∧ W4.tyW4 r'.val = true))) ∧
        (∀ r' ∈ arr, ∀ ci, ((binds s.ctx).find? (·.1 == r'.cap)).map (·.2) = some (.cap ci) →
          ∀ sg, capSig (W2.Ctx.find Γ r'.cap) = some sg → CauseOps r.1 ci sg r'.ops) ∧
        (∀ r' ∈ arr, ∀ t fs, EscLv s r'.cap r'.ops t fs →
          t ∈ r.1.aborts.map (·.1) ∧ ∀ c ∈ fs, c ∈ r.1.abortsWhy (· == t)) ∧
        (∀ r' ∈ arr, r'.cap ≠ "self" → ∀ t, ALv s r'.cap r'.ops t →
          ∀ id ∈ mdOwnIds p (binds s.ctx) r'.ctx mk, lvlOf s id ≤ t) ∧
        (∀ r' ∈ arr, ∀ t, ALv s r'.cap r'.ops t → t ∈ s.ctx.withs →
          CrossAb p C s Γ mk s' t r'.cap r'.ctx))

/-! ## Program-level side conditions -/

/-- Weir's model never runs out of fuel on the program (`Check.fuel` bounds the depth of each
code unit's expressions): every unit body is shallow enough. -/
def FuelOK (p : Program) : Prop :=
  ∀ e ∈ unitBodies p, 3 * wd e + 20 < Check.fuel

/-- What weir's bindings say of capabilities, as a W₂ scope sees them (the `with` case reads the
signature a capability argument is supplied at from it): a capability at its signature, a local as
`none`. -/
def CapScope (p : Program) (s : St) (sc : W2.Scope) : Prop :=
  ∀ x, x ≠ "self" →
    match (((binds s.ctx).find? (·.1 == x)).map (·.2) : Option Binding) with
    | some (.cap ci) => (∃ sg, sc.lookup x = some (some sg)) ∧ CapOK p ci.sig
    | some (.loc _) => sc.lookup x = some none
    | none => sc.lookup x = none

/-- The facts about the program, the certificate and the known summaries every check reads. -/
structure Glob (p : Program) (C : W2.Cert) (s : St) : Prop where
  known : KnownOK p C s.known
  frag : FragW4R p
  decl : DeclW3 p
  cont : ContSynS p
  cert : CertOK p C s.known
  kinds : ∀ t, W2.copyTy p t = true → W2.md p t = false
  /-- Every handler's effect is declared (W-Name), so `chkWith` never stops silently. -/
  effs : ∀ h ∈ p.handlers, (W2.findEffect p h.effect).isSome = true
  answers : AnswersOK s.known
  hnames : HandlerNames p
  syn : SynOK p
  ops : ClauseOps p

/-! ## The frame statements: any quiet run, whatever the W₂ context

Weir keeps checking after a subterm `chk` types `!` (the right operand of `+`, both branches of
an `if` on an `abort(v)`), from a state the simulation invariant no longer covers. -/

/-- The locals of the guarded expression's blocks, which have ended where an abort runs `g`. -/
def innerIds (c : Check.Ctx) (g : Check.GuardFrame) : List Nat :=
  (c.scopes.take (c.scopes.length - g.depth)).flatMap fun sc => sc.filterMap fun x =>
    match x.snd with
    | .loc i => some i
    | .cap _ => none

/-- The bindings at guard `g`'s site, what its block's names resolve to where an abort runs it
(`runGuard`'s cut state). -/
def siteBinds (c : Check.Ctx) (g : Check.GuardFrame) : List (String × Binding) :=
  (c.scopes.drop (c.scopes.length - g.depth)).flatMap List.reverse

/-- An abort to `t` crosses a guard whose run there may change the ownership of `id`: one whose
install-time check consumed it, whose block names it at its site, or whose guarded expression's
blocks bind it (ended before the guard runs). -/
def Crossed (c : Check.Ctx) (t : Int) (id : Nat) : Prop :=
  ∃ g ∈ c.guards, t < g.level ∧ (id ∈ g.consumed ∨ id ∈ innerIds c g ∨
    ∃ x ∈ W2.fv g.body, ((siteBinds c g).find? (·.1 == x)).map (·.2) = some (.loc id))

/-- No name in `names` resolves to local `id`. -/
def Unnamed (s : St) (names : List String) (id : Nat) : Prop :=
  ∀ x ∈ names, ((binds s.ctx).find? (·.1 == x)).map (·.2) ≠ some (.loc id)

/-- Weir changes the ownership of a local it binds only where the code names it: on this path,
and on the abort paths it records (at or above the current level) unless a guard consumes it. -/
structure Keep (names : List String) (s s' : St) : Prop where
  flow : ∀ id ∈ locIds (binds s.ctx), Unnamed s names id → s.flow.get id = true → s'.flow.get id = true
  paths : ∀ u F, s'.aborted.lookup u = some F → s.aborted.lookup u = none →
    ∀ id ∈ locIds (binds s.ctx), lvlOf s id ≤ u → Unnamed s names id → ¬ Crossed s.ctx u id →
    s.flow.get id = true → F.get id = true
  /-- A record it had is joined only with paths that keep such a local. -/
  old : ∀ u F F', s.aborted.lookup u = some F → s'.aborted.lookup u = some F' →
    ∀ id ∈ locIds (binds s.ctx), lvlOf s id ≤ u → Unnamed s names id → ¬ Crossed s.ctx u id →
    s.flow.get id = true → F.get id = true → F'.get id = true

/-- The guards in force assign nothing (G2 (b)): where a run keeps the dead frame node across a
guard's run (`StaleK`; only a `raise` clause's frame is dead, and its body assigns nothing). -/
def GuardsQ (s : St) : Prop := ∀ g ∈ s.ctx.guards, asgs g.body = []

/-- `Ctl` keeps the guards in force, so `GuardsQ`. -/
theorem GuardsQ.ctl {p : Program} {s s' : St} (h : Ctl p s s') (hq : GuardsQ s) : GuardsQ s' :=
  fun g hg => hq g (h.guards ▸ hg)

/-- What a quiet run of `e` keeps: the context's frame (`Ctl`), the frame invariant, the
ownership of what `e` does not name (`Keep`), and, where `e` assigns nothing, the dead frame node
in older locals' origins (`StaleK`, decision 1722; an assignment replaces its local's, S1a). -/
def CtlAt (p : Program) (run : Expr → Check.M Check.Info) (e : Expr) : Prop :=
  ∀ s, codeT e = true → WInv p s → GSyn s e →
    QS (run e) s fun _ s' => Ctl p s s' ∧ WInv p s' ∧ Keep (W2.fv e) s s' ∧
      (asgs e = [] → GuardsQ s → StaleK s s')

/-- S1a code is code `CtlAt` covers. -/
theorem w2T {e : Expr} (h : codeS1 e = true) : codeT e = true := codeT_of_code e h

def CtlE (p : Program) (n : Nat) : Prop := ∀ e, CtlAt p (Check.chkExpr n) e
def CtlK (p : Program) (n : Nat) : Prop := ∀ e, CtlAt p (Check.chkKind n) e
def CtlB (p : Program) (n : Nat) : Prop := ∀ e, CtlAt p (Check.chkBlock n) e
def CtlC (p : Program) (n : Nat) : Prop := ∀ e blk, CtlAt p (Check.chkChain n blk) e
def CtlA (p : Program) (n : Nat) : Prop :=
  ∀ ts args extra line s, codesS1 args = true → WInv p s → GSynL s args →
    QS (Check.chkArgs n ts args extra line) s fun _ s' => Ctl p s s' ∧ WInv p s' ∧
      Keep (W2.fvs args) s s' ∧ (asgsL args = [] → GuardsQ s → StaleK s s')

/-- A quiet run of W₂ code keeps weir's clause frame node owned, on the flow and on every abort
path (`FrLive`, decision 2482): only `resume`/`cancel` end it. -/
def FrAt (p : Program) (run : Expr → Check.M Check.Info) (e : Expr) : Prop :=
  ∀ s, codeS1 e = true → WInv p s → GSyn s e → QS (run e) s fun _ s' => FrLive s → FrLive s'

/-- `FrAt` of `chkExpr n` (decision 2482). -/
def FrE (p : Program) (n : Nat) : Prop := ∀ e, FrAt p (Check.chkExpr n) e
/-- `FrAt` of `chkKind n` (decision 2482). -/
def FrK (p : Program) (n : Nat) : Prop := ∀ e, FrAt p (Check.chkKind n) e
/-- `FrAt` of `chkBlock n` (decision 2482). -/
def FrB (p : Program) (n : Nat) : Prop := ∀ e, FrAt p (Check.chkBlock n) e
/-- `FrAt` of `chkChain n` (decision 2482). -/
def FrC (p : Program) (n : Nat) : Prop := ∀ e blk, FrAt p (Check.chkChain n blk) e
/-- `FrAt` of the operand loop `chkArgs n` (decision 2482). -/
def FrA (p : Program) (n : Nat) : Prop :=
  ∀ ts args extra line s, codesS1 args = true → WInv p s → GSynL s args →
    QS (Check.chkArgs n ts args extra line) s fun _ s' => FrLive s → FrLive s'

/-! ## Pairs installed where `chk` does not look, and no silent error type

A `with` after a subterm `chk` types `!` is checked by weir but not by `chk`; its pair is still in
the certificate (whose keys are syntactic), so its `certOk` must come from weir's check of that
site, which needs no relation of the outer state beyond the capabilities (`CapScope`). With enough
fuel, a quiet run never yields a type with the error type in it (`chkKind 0`, `chkWith 0` and a
handler of an undeclared effect are its only silent sources), which `if` needs of a branch `chk`
types `!` and a `with` site of its body's type. -/

/-- Weir's bound locals have no error type in them (they come from quiet checks or W₂
declarations). -/
def BindTy (s : St) : Prop :=
  ∀ id ∈ locIds (binds s.ctx), (s.ctx.locals.getD id default).ty.hasErr = false

/-- The site lemma: a quiet run of `e` gives it a type with no error type in it. -/
def GoodAt (p : Program) (C : W2.Cert) (run : Expr → Check.M Check.Info) (e : Expr) : Prop :=
  ∀ s sc, codeS1 e = true → synOK e = true → WInv p s → GSyn s e → Glob p C s → CapScope p s sc →
    BindTy s → QS (run e) s fun i _ => i.ty.hasErr = false

def GoodE (p : Program) (C : W2.Cert) (n : Nat) : Prop :=
  ∀ e, 3 * wd e < n → GoodAt p C (Check.chkExpr n) e
def GoodK (p : Program) (C : W2.Cert) (n : Nat) : Prop :=
  ∀ e, 3 * wd e < n + 1 → GoodAt p C (Check.chkKind n) e
def GoodB (p : Program) (C : W2.Cert) (n : Nat) : Prop :=
  ∀ e, 3 * wd e + 1 < n → GoodAt p C (Check.chkBlock n) e
def GoodC (p : Program) (C : W2.Cert) (n : Nat) : Prop :=
  ∀ e blk, 3 * wd e + 1 < n → GoodAt p C (Check.chkChain n blk) e
def GoodA (p : Program) (C : W2.Cert) (n : Nat) : Prop :=
  ∀ ts args extra line s sc, 3 * wdL args + 1 < n → codesS1 args = true →
    synOKL args = true → WInv p s → GSynL s args → Glob p C s → CapScope p s sc → BindTy s →
    QS (Check.chkArgs n ts args extra line) s fun r _ => ∀ t ∈ r.2.1, t ≠ .err

end KW.Refine
