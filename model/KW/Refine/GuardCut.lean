/-
`runGuard` under quietness: the state a crossed guard's block is checked from (`cutSt`), the
state the run leaves (`restSt`), and `unwind`/`edgeCheck` with a recorded run across the guard in
force, as the frame statements see them (Kernel W step 8.4).
-/
module

public import KW.Refine.EdgeSpec

@[expose] public section

namespace KW.Refine
open KW.Check (St Flow CTy Eff GuardFrame Local)

/-- A quiet guard block check changes nothing: the guard is `()` or `!` and takes no A edge. -/
theorem qs_guardBlockCheck {gi : Check.Info} {g : Expr} {s : St} (hm : s.mute = 0) :
    QS (Check.guardBlockCheck gi g) s fun _ s' => s' = s ∧
      (gi.ty == .unit || gi.ty == .never || gi.ty == .err) = true ∧ gi.eff.aborts.isEmpty = true := by
  refine qs_mono (qs_and (qs_noop_eq (noop_guardBlockCheck gi g)) ?_) fun _ _ h => ⟨h.1, h.2⟩
  unfold Check.guardBlockCheck
  by_cases h1 : (gi.ty == .unit || gi.ty == .never || gi.ty == .err) = true
  · rw [ite_eq_left h1, pure_bind]
    by_cases h2 : gi.eff.aborts.isEmpty = true
    · rw [ite_eq_left h2]; exact qs_pure ⟨h1, h2⟩
    · rw [ite_eq_right h2]; exact qs_errBlamed hm
  · rw [ite_eq_right h1]
    exact qs_bind (fr_err _ _) (fun _ => by split <;> fr_tac) (qs_err hm)

/-- The state `runGuard` checks guard `g`'s block from, in `s` on the flow `st` the abort reaches
it with, the guards `o` outside it still in force: `s`'s context cut back to the guard's site, the
abort paths recorded to `with`s inside the guarded expression set aside. -/
def cutSt (s : St) (g : GuardFrame) (o : List GuardFrame) (st : Flow) : St :=
  { s with
    ctx := { s.ctx with
      scopes := s.ctx.scopes.drop (s.ctx.scopes.length - g.depth)
      level := g.level
      withs := s.ctx.withs.drop (s.ctx.withs.length - g.withs)
      guards := o
      pending := s.ctx.pending.drop (s.ctx.pending.length - g.pending)
      later := g.later
      block := g.block
      keepBlock := g.keepBlock
      inGuard := true }
    flow := st
    aborted := s.aborted.filter (·.1 < g.level) }

/-- The state `runGuard` leaves from `s` once the guard's block, checked from `cutSt`, ended in
`s1`: `s`'s lexical context, flow and abort paths, the rest (the nodes the run made) `s1`'s. -/
def restSt (s s1 : St) : St :=
  { s1 with
    ctx := { s1.ctx with
      scopes := s.ctx.scopes, level := s.ctx.level, withs := s.ctx.withs, guards := s.ctx.guards
      pending := s.ctx.pending, later := s.ctx.later, block := s.ctx.block
      keepBlock := s.ctx.keepBlock, inGuard := s.ctx.inGuard }
    flow := s.flow
    aborted := s.aborted }

/-- What a quiet `guardBlockCheck` says of the guard block's check (`qs_guardBlockCheck`): `()`,
`!` or the error type, and no A edge. -/
def GuardTy (gi : Check.Info) : Prop :=
  (gi.ty == .unit || gi.ty == .never || gi.ty == .err) = true ∧ gi.eff.aborts.isEmpty = true

/-- A quiet `runGuard`: its guard's block, checked from `cutSt`, ends in some `s1` that `P` (what
the block's check establishes from there) holds of, the run leaves `restSt` of it and returns its
flow. -/
theorem qs_runGuard {blk : Expr → Check.M Check.Info} (fr_blk : ∀ e, Fr (blk e)) {g : GuardFrame}
    {o : List GuardFrame} {st : Flow} {s : St} {P : Check.Info → St → Prop} (hm : s.mute = 0)
    (h : QS (blk g.body) (cutSt s g o st) P) :
    QS (Check.runGuard blk g o st) s fun out s' =>
      ∃ i s1, P i s1 ∧ GuardTy i ∧ s' = restSt s s1 ∧ out = s1.flow := by
  unfold Check.runGuard Check.markRun
  qs_bindc
  split
  · exact qs_err hm
  apply qs_pure
  intro _ _
  qs_bindc
  apply qs_get
  intro _ _
  qs_bindc
  apply qs_modifyCtx
  intro _ _
  qs_bindc
  apply qs_modify
  intro _ _
  qs_bind0
  · exact fr_blk _
  · intro _; fr_tac
  refine qs_mono h fun i s1 hP hm2 _ => ?_
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_mono (qs_guardBlockCheck (hm2.trans hm)) fun _ s2 ⟨hs2, hg⟩ _ _ => ?_
  subst hs2
  qs_bindc
  apply qs_getFlow
  intro _ _
  qs_bindc
  apply qs_modifyCtx
  intro _ _
  qs_bindc
  apply qs_modify
  intro _ _
  exact qs_pure ⟨i, _, hP, hg, rfl, rfl⟩

/-- A run of the guard's block that keeps what checking an expression keeps leaves, once
`runGuard` put back the context, the flow and the abort paths, what checking keeps of `s`. -/
theorem ctl_restSt {p : Program} {s s1 : St} {g : GuardFrame} {o : List GuardFrame} {st : Flow}
    (hc : Ctl p (cutSt s g o st) s1) : Ctl p s (restSt s s1) :=
  ⟨(keeps_triv (s := s) (s' := cutSt s g o st) rfl rfl rfl rfl rfl rfl rfl).trans
      (hc.keeps.trans (keeps_triv (s := s1) (s' := restSt s s1) rfl rfl rfl rfl rfl rfl rfl)),
    rfl, rfl, rfl, rfl, rfl, hc.clause, ⟨hc.locals.1, hc.locals.2⟩, fun _ _ => rfl, AbExt.of_eq rfl,
    hc.frame, hc.resumeTy, fun _ _ _ _ _ h => OrigOn.of_eq h rfl, hc.hdr⟩

/-- `WInv` after a guard run (`restSt`): only the locals grew. -/
theorem winv_restSt {p : Program} {s s1 : St} {g : GuardFrame} {o : List GuardFrame} {st : Flow}
    (hw : WInv p s) (hc : Ctl p (cutSt s g o st) s1) (hown : s1.ctx.ownWrites = false)
    (hmf : MutFree p s1.ctx) (hfn : ∀ f, s1.ctx.frame = some f → FrameNode s1.ctx f)
    (hlk : ∀ q ∈ s1.ctx.loans, (s1.ctx.locals.getD q.1 default).kind = .loan)
    (hvk : ∀ q ∈ s1.ctx.variants,
      (s1.ctx.locals.getD q.2 default).kind = .variant ∧ q.2 < s1.ctx.locals.size) :
    WInv p (restSt s s1) := by
  have hl : LocExt s (restSt s s1) := ⟨hc.locals.1, hc.locals.2⟩
  have hk := (ctl_restSt hc).keeps
  have hlv : ∀ id, id < s.ctx.locals.size → lvlOf (restSt s s1) id = lvlOf s id := fun id h => LocExt.lvl hl h
  refine ⟨⟨hk.prog.trans hw.prog, hk.mute.trans hw.mute, hw.abKeys, hw.withsLt,
    fun id hid => by rw [hlv id (hw.pendSz id hid)]; exact hw.pendLe id hid,
    fun id hid => Nat.lt_of_lt_of_le (hw.pendSz id hid) hl.size, hw.pendFresh, hw.pendNG,
    fun u F hF id hid hu => hw.abPend u F hF id hid (by rw [← hlv id (hw.pendSz id hid)]; exact hu),
    fun g' hg id hid => Nat.lt_of_lt_of_le (hw.guardIds g' hg id hid) hl.size,
    Nat.le_trans hw.flowSz hl.size,
    fun id hid => Nat.lt_of_lt_of_le (hw.bindSz id hid) hl.size,
    fun id hid => by rw [hlv id (hw.bindSz id hid)]; exact hw.bindLe id hid,
    hw.guardLe, fun u F hF => Nat.le_trans (hw.abSz u F hF) hl.size, hw.outer,
    hw.capsLe.of_ctx rfl rfl, fun f hf => ?_, fun ws hws x id hm => ?_, hown, MutFree.of_ctx hmf, hw.kb, hlk, hvk,
    fun j hj hk => ?_⟩,
    hw.stack.lex rfl rfl rfl rfl (Int.le_refl _) hl hc.frame hc.clause⟩
  rotate_left
  · obtain ⟨h1, h2, h3, h4⟩ := hw.selfIds ws (hc.hdr.2.1.symm.trans hws) x id hm
    exact ⟨Nat.lt_of_lt_of_le h1 hl.size, h2, h3, fun e => h4 (hc.frame.symm.trans e)⟩
  · by_cases hs : j < s.ctx.locals.size
    · exact hw.genU j hs ((congrArg (·.kind) (hl.getD hs)).symm.trans hk)
    · exact ⟨fun hm => hs (hw.bindSz j hm), Flow.get_ge (by show s.flow.owned.size ≤ j; have := hw.flowSz; omega),
        fun u F hF => Flow.get_ge (by have := hw.abSz u F hF; omega)⟩
  have hf' : s.ctx.frame = some f := hc.frame.symm.trans hf
  obtain ⟨h1, h2, h3, h4⟩ := hw.frame f hf'
  exact ⟨Nat.lt_of_lt_of_le h1 hl.size, h2, h3,
    (hfn f hf).of_ctx (Nat.le_refl _) (fun _ _ => rfl) rfl rfl rfl
      (fun t ht => .inr (h4.2.2.2.2.2.1 t ht)) rfl⟩

/-! ## `unwind` across one guard -/

/-- The flow `unwind` starts from: the ownership, origins, stores, owners and routes of `f`, live. -/
def unwBase (f : Flow) : Flow :=
  { owned := f.owned, origins := f.origins, stores := f.stores, owners := f.owners,
    routes := f.routes }

/-- The guarded expression's operands pending at a point inside it: those above the frame's count,
which the guard, run at its site, cannot see. -/
def innerPend (c : Check.Ctx) (g : GuardFrame) : List Nat :=
  c.pending.take (c.pending.length - g.pending)

/-- The nodes of the `with`s inside the guarded expression, which an abort leaves before it reaches
the guard. -/
def crossedNodes (c : Check.Ctx) (g : GuardFrame) : List Nat :=
  Check.crossedIds (scopeIds c) c.locals g.level

theorem not_crossed {c : Check.Ctx} {g : GuardFrame} {id : Nat} (h : id ∈ scopeIds c) :
    id ∉ crossedNodes c g := by
  simp [crossedNodes, Check.crossedIds, h]

theorem crossed_spec {c : Check.Ctx} {g : GuardFrame} {id : Nat} (h : id ∈ crossedNodes c g) :
    id < c.locals.size ∧
      ((c.locals.getD id default).kind = .inst ∨ (c.locals.getD id default).kind = .state) := by
  simp only [crossedNodes, Check.crossedIds, List.mem_filter, List.mem_range, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2.1.1
  revert h2
  generalize (c.locals.getD id default).kind = k
  cases k <;> first
    | exact fun _ => .inl rfl
    | exact fun _ => .inr rfl
    | exact fun h => absurd h (by decide)

/-- The flow an abort from `c` with flow `f` reaches guard `g` with: the guarded expression's block
locals and pending operands have ended, and the instances of the `with`s in it. -/
def guardIn (c : Check.Ctx) (g : GuardFrame) (f : Flow) : Flow :=
  (innerIds c g ++ innerPend c g ++ crossedNodes c g).foldl (fun st x => st.set x false) (unwBase f)

/-- The flow a guard is reached with keeps a dead frame node: it only unowns, origins as they
are. -/
theorem guardIn_stale {c : Check.Ctx} {g : GuardFrame} {f : Flow} {fr id : Nat} (h : StaleF f fr id) :
    StaleF (guardIn c g f) fr id := by
  unfold guardIn
  suffices ∀ (xs : List Nat) (st : Flow), StaleF st fr id →
      StaleF (xs.foldl (fun st x => st.set x false) st) fr id from this _ _ ⟨h.1, h.2⟩
  intro xs
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro st hs
    refine ih _ ⟨?_, hs.2⟩
    rw [Flow.get_set]; split
    · rfl
    · exact hs.1

/-- The flow a guard is reached with has the abort's origins (decision 2482). -/
theorem guardIn_orig (c : Check.Ctx) (g : GuardFrame) (f : Flow) (id : Nat) :
    (guardIn c g f).orig id = f.orig id := by
  unfold guardIn
  suffices ∀ (xs : List Nat) (st : Flow), (xs.foldl (fun st x => st.set x false) st).orig id = st.orig id
    from this _ _
  intro xs
  induction xs with
  | nil => exact fun _ => rfl
  | cons x xs ih => intro st; rw [List.foldl_cons, ih]; rfl

theorem foldl_unown_get (xs : List Nat) (f : Flow) (id : Nat) :
    (xs.foldl (fun st x => st.set x false) f).get id = if id ∈ xs then false else f.get id := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Flow.get_set]
    by_cases h1 : id ∈ xs <;> by_cases h2 : id = x <;> simp [h1, h2]

/-- A quiet `probe` leaves the state as it was; its run, quiet, satisfies what `m`'s does. -/
theorem qs_probe {α} {m : Check.M α} {s : St} {P : α → St → Prop} (h : QS m s P) :
    QS (Check.probe m) s fun r s' => s' = s ∧ ∃ s1, P r s1 := by
  intro hq
  change ({ s with diags := (m.run s).2.diags } : St).diags = s.diags at hq
  refine ⟨?_, _, h hq⟩
  change ({ s with diags := (m.run s).2.diags } : St) = s
  rw [hq]

/-- `KillAbove` keeps the origins (decision 2482). -/
theorem KillAbove.orig {ls : Array Check.Local} {t : Int} {f st : Flow} (h : KillAbove ls t f st)
    (id : Nat) : st.orig id = f.orig id := by
  show st.origins.getD id [] = f.origins.getD id []
  rw [h.2.2.2.2]

/-- What `unwind`'s quiet loop over guard `g`'s touched locals establishes on the flow `st` the
abort reaches `g` with, from `s` (`Check.unwind`): each touched local is owned or of a copy type,
no local its origins reach but itself is gone (`lostDep`: unowned and a node or not of a copy
type), and its reach meets no block local of the guarded expression (`innerIds`). -/
def TouchOK (s : St) (g : GuardFrame) (st : Flow) : Prop :=
  ∀ id ∈ g.touched,
    (st.get id = true ∨ Check.isCopy s.prog (s.ctx.locals.getD id default).ty = true) ∧
    (∀ o ∈ (st.reach (st.orig id)).filter (· != id), st.get o = true ∨
      ((s.ctx.locals.getD o default).kind.isNode = false ∧
        Check.isCopy s.prog (s.ctx.locals.getD o default).ty = true)) ∧
    ∀ o ∈ st.reach (st.orig id), o ∉ innerIds s.ctx g

/-- A loop of no-op steps, each either continuing, keeping `I` and establishing `Q` of its
element, or stopping with `D`: it ends in `D`, or in `I` with `Q` of every element. -/
theorem gc_forIn_all {γ β : Type} {xs : List γ} {b : β} {f : γ → β → Check.M (ForInStep β)}
    (I : β → Prop) (Q : γ → Prop) (D : β → Prop) {s : St} (hn : ∀ a b, NoOp (f a b))
    (hf : ∀ a ∈ xs, ∀ b, I b → QS (f a b) s fun r _ =>
      (∃ b', r = .yield b' ∧ I b' ∧ Q a) ∨ ∃ b', r = .done b' ∧ D b') (hb : I b) :
    QS (forIn xs b f) s fun r s' => ((I r ∧ ∀ a ∈ xs, Q a) ∨ D r) ∧ s' = s := by
  induction xs generalizing b with
  | nil => exact qs_pure ⟨.inl ⟨hb, fun _ h => nomatch h⟩, rfl⟩
  | cons a xs ih =>
    rw [List.forIn_cons]
    refine qs_bind' (hn a b s).1 (fun r => ?_) (qs_mono (qs_and (hf a List.mem_cons_self b hb)
      (qs_noop_eq (hn a b))) fun r s1 ⟨hI, hs⟩ _ _ => ?_)
    · cases r with
      | done => exact fr_pure _
      | yield => exact (noop_forIn fun a b => hn a b) s |>.1
    · subst hs
      rcases hI with ⟨b', rfl, hI, hQ⟩ | ⟨b', rfl, hD⟩
      · refine qs_mono (ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)) hI) fun r s2 ⟨h, hs2⟩ =>
          ⟨?_, hs2⟩
        rcases h with ⟨hI', hQ'⟩ | hD
        · refine .inl ⟨hI', fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hQ
          · exact hQ' x hx
        · exact .inr hD
      · exact qs_pure ⟨.inr hD, rfl⟩

/-- A quiet `lostDep` that finds nothing: every other local the origins of `id` reach is owned,
or neither a node nor of a non-copy type. -/
theorem qs_lostDep {st : Flow} {id : Nat} {s : St} :
    QS (Check.lostDep st id) s fun r s' => s' = s ∧ (r = none →
      ∀ o ∈ (st.reach (st.orig id)).filter (· != id), st.get o = true ∨
        ((s.ctx.locals.getD o default).kind.isNode = false ∧
          Check.isCopy s.prog (s.ctx.locals.getD o default).ty = true)) := by
  unfold Check.lostDep
  dsimp only
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_mono (gc_forIn_all (fun b : Option (Option Nat) × Unit => b.1 = none)
    (fun o => st.get o = true ∨ ((s.ctx.locals.getD o default).kind.isNode = false ∧
      Check.isCopy s.prog (s.ctx.locals.getD o default).ty = true))
    (fun b => ∃ o, b.1 = some (some o)) (fun _ _ => by no_tac) ?_ rfl)
    fun r s1 ⟨h, hs1⟩ _ _ => ?_
  · intro o _ b _
    qs_bindc; apply qs_local; intro _ _
    qs_bindc; apply qs_prog; intro _ _
    split
    · exact qs_pure (.inr ⟨_, rfl, _, rfl⟩)
    · rename_i hc
      refine qs_pure (.inl ⟨_, rfl, rfl, ?_⟩)
      revert hc
      cases st.get o <;> cases (s.ctx.locals.getD o default).kind.isNode <;>
        cases Check.isCopy s.prog (s.ctx.locals.getD o default).ty <;> simp
  · subst hs1
    rcases h with ⟨h1, hQ⟩ | ⟨o, ho⟩
    · rw [h1]; exact qs_pure ⟨rfl, fun _ => hQ⟩
    · rw [ho]; exact qs_pure ⟨rfl, fun h => nomatch h⟩

/-- `unwind`'s last loop unowns every local above `t`. -/
theorem qs_killAbove_hi {t : Int} {sc : List Nat} {s : St} (f : Flow) (e0 : List Nat) :
    QS (forIn (List.range s.ctx.locals.size) (f, e0) fun id (b : Flow × List Nat) => do
        let c ← Check.getCtx
        if (c.locals.getD id default).level > t then do
          let l ← Check.local_ id
          let o ← Check.owes l
          if (sc.contains id && b.1.get id && o) = true then
            pure (ForInStep.yield (b.1.set id false, b.2 ++ [id]))
          else pure (ForInStep.yield (b.1.set id false, b.2))
        else pure (ForInStep.yield (b.1, b.2))) s fun r s' =>
      s' = s ∧ ∀ id, id < s.ctx.locals.size → t < (s.ctx.locals.getD id default).level →
        r.1.get id = false := by
  let I : List Nat → Flow × List Nat → Prop := fun pre b =>
    ∀ id ∈ pre, t < (s.ctx.locals.getD id default).level → b.1.get id = false
  refine qs_mono (qs_forIn_pre I (fun _ _ => by no_tac) _ [] _ (fun _ h => nomatch h) ?_)
    fun r s1 ⟨hI, hs1⟩ => ⟨hs1, fun id hid hlt => hI id (by simpa using hid) hlt⟩
  intro id _ pre b hb
  have hset : ∀ (e : List Nat), I (pre ++ [id]) (b.1.set id false, e) := fun e j hj hlt => by
    rw [Flow.get_set]
    split
    · rfl
    · rcases List.mem_append.mp hj with hj | hj
      · exact hb j hj hlt
      · rename_i hne; exact absurd (List.mem_singleton.mp hj) hne
  qs_bindc
  apply qs_getCtx
  intro _ _
  refine qs_ite (fun hlt => ?_) (fun hlt => ?_)
  · qs_bindc
    apply qs_local
    intro _ _
    qs_bindc
    apply qs_owes
    intro _ _
    refine qs_ite (fun _ => qs_pure ⟨_, rfl, hset _⟩) (fun _ => qs_pure ⟨_, rfl, hset _⟩)
  · refine qs_pure ⟨_, rfl, fun j hj hlt' => ?_⟩
    rcases List.mem_append.mp hj with hj | hj
    · exact hb j hj hlt'
    · rw [List.mem_singleton.mp hj] at hlt'; exact absurd hlt' hlt

set_option maxHeartbeats 4000000 in
/-- A quiet `unwind` to `t` that crosses exactly one guard `g`: the guarded expression's block
locals and operands end where the abort reaches `g`, each still owed there listed (`e`); `g`'s
block is checked from `cutSt` on the flow the abort reaches it with (`guardIn`); a recorded abort
(to a `with` of this unit) keeps the run (`restSt`), one that leaves the unit only its diagnostics
(`probe`); the path is what the block left, the locals above `t` unowned, each in scope there that
the block left owed listed. -/
theorem qs_unwind_one {blk : Expr → Check.M Check.Info} (fr_blk : ∀ e, Fr (blk e)) {t : Int}
    {s : St} {g : GuardFrame} {i : Nat} {P : Check.Info → St → Prop} (hm : s.mute = 0)
    (hf : s.ctx.guards.zipIdx.filter (fun x => decide (x.1.level > t)) = [(g, i)])
    (hb : TouchOK s g (guardIn s.ctx g s.flow) →
      QS (blk g.body) (cutSt s g (s.ctx.guards.drop (i + 1)) (guardIn s.ctx g s.flow)) P) :
    QS (Check.unwind blk t) s fun r s' => (∀ e, r = .error e → s' = s) ∧ ∀ st e, r = .ok (st, e) →
      ∃ gi s1, P gi s1 ∧ GuardTy gi ∧ s' = (if t ∈ s.ctx.withs then restSt s s1 else s) ∧
        KillAbove s'.ctx.locals t s1.flow st ∧
        (∀ id ∈ innerIds s.ctx g ++ innerPend s.ctx g, s.flow.get id = true →
          Check.mustDestroy s.prog (s.ctx.locals.getD id default).ty = true → id ∈ e) ∧
        (∀ id ∈ scopeIds s.ctx, t < (s'.ctx.locals.getD id default).level → s1.flow.get id = true →
          Check.mustDestroy s.prog (s'.ctx.locals.getD id default).ty = true → id ∈ e) ∧
        ∀ id, id < s'.ctx.locals.size → t < (s'.ctx.locals.getD id default).level → st.get id = false := by
  unfold Check.unwind
  qs_bindc
  apply qs_getFlow
  intro _ _
  qs_bindc
  apply qs_getCtx
  intro _ _
  qs_bindc
  qs_noopc
  intro _ _
  have h1 : decide (1 < [(g, i)].length) = false := rfl
  simp only [hf, h1, Bool.or_false, List.forIn_cons, List.forIn_nil, bind_assoc]
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  let Ii : List Nat → Flow × List Nat → Prop := fun pre b =>
    b.1 = pre.foldl (fun st x => st.set x false) (unwBase s.flow) ∧
      ∀ x ∈ pre, s.flow.get x = true →
        Check.mustDestroy s.prog (s.ctx.locals.getD x default).ty = true → x ∈ b.2
  refine qs_mono (qs_forIn_pre Ii (fun _ _ => by no_tac) _ [] _ ⟨rfl, fun _ h => nomatch h⟩ ?_)
    fun r0 s0 ⟨⟨hr0, he0⟩, hs0⟩ _ _ => ?_
  · intro x _ pre b ⟨hb1, hb2⟩
    qs_bindc
    apply qs_local
    intro _ _
    qs_bindc
    apply qs_owes
    intro _ _
    have hset : b.1.set x false = (pre ++ [x]).foldl (fun st x => st.set x false) (unwBase s.flow) := by
      rw [List.foldl_append, ← hb1]; rfl
    refine qs_ite (fun hc => ?_) (fun hc => ?_)
    · apply qs_pure
      refine ⟨_, rfl, hset, fun y hy hown hmd => ?_⟩
      rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_append_left _ (hb2 y hy hown hmd)
      · rw [List.mem_singleton.mp hy]; exact List.mem_append_right _ (List.mem_singleton_self _)
    · apply qs_pure
      refine ⟨_, rfl, hset, fun y hy hown hmd => ?_⟩
      rcases List.mem_append.mp hy with hy | hy
      · exact hb2 y hy hown hmd
      · obtain rfl := List.mem_singleton.mp hy
        by_cases hp : y ∈ pre
        · exact hb2 y hp hown hmd
        · exfalso; apply hc
          have : b.1.get y = s.flow.get y := by
            rw [hb1, foldl_unown_get, ite_eq_right hp]; rfl
          simp only [Bool.and_eq_true]; exact ⟨by rw [this]; exact hown, hmd⟩
  subst s0
  have hin : ∀ x ∈ innerIds s.ctx g ++ innerPend s.ctx g, s.flow.get x = true →
      Check.mustDestroy s.prog (s.ctx.locals.getD x default).ty = true → x ∈ r0.2 := he0
  generalize hst0 : Check.endCrossed _ s.ctx.locals g.level r0.1 = st0
  have hgin : st0 = guardIn s.ctx g s.flow := by
    rw [← hst0, hr0]; exact (List.foldl_append ..).symm
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_mono (gc_forIn_all
      (fun b : Option (Except (Option String) (Flow × List Nat)) × Unit => b.1 = none)
      (fun id => (st0.get id = true ∨ Check.isCopy s.prog (s.ctx.locals.getD id default).ty = true) ∧
        (∀ o ∈ (st0.reach (st0.orig id)).filter (· != id), st0.get o = true ∨
          ((s.ctx.locals.getD o default).kind.isNode = false ∧
            Check.isCopy s.prog (s.ctx.locals.getD o default).ty = true)) ∧
        ∀ o ∈ st0.reach (st0.orig id), o ∉ innerIds s.ctx g)
      (fun b => ∃ e, b.1 = some (.error e)) (fun _ _ => by no_tac) ?_ rfl)
    fun r1 s1 ⟨hr1, hs1⟩ _ _ => ?_
  · intro id _ b _
    qs_bindc
    apply qs_local
    intro _ _
    qs_bindc
    apply qs_prog
    intro _ _
    split
    · exact qs_pure (.inr ⟨_, rfl, _, rfl⟩)
    rename_i h1
    qs_bind0
    · fr_tac
    · intro _; fr_tac
    refine qs_mono qs_lostDep fun r s2 ⟨hs2, h2⟩ _ _ => ?_
    subst s2
    split
    · qs_bindc
      qs_noopc
      intro _ _
      exact qs_pure (.inr ⟨_, rfl, _, rfl⟩)
    rename_i hld
    split
    · qs_bindc
      qs_noopc
      intro _ _
      exact qs_pure (.inr ⟨_, rfl, _, rfl⟩)
    rename_i hfd
    refine qs_pure (.inl ⟨_, rfl, rfl, ?_, h2 (by revert hld; cases r <;> simp), ?_⟩)
    · revert h1
      cases st0.get id <;> cases Check.isCopy s.prog (s.ctx.locals.getD id default).ty <;> simp
    · intro o ho hi
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp
        ((List.find?_isSome (p := fun x => (innerIds s.ctx g).contains x)).mpr
          ⟨o, ho, by simpa using hi⟩)
      exact hfd n hn
  subst s1
  rcases hr1 with ⟨hr1, htouch⟩ | ⟨e, he⟩
  · rw [hr1]
    dsimp only
    rw [← hgin] at hb
    have hb := hb htouch
    by_cases hw : t ∈ s.ctx.withs
    · have hwc : s.ctx.withs.contains t = true := by simpa using hw
      simp only [hwc, ↓reduceIte, bind_assoc, pure_bind]
      qs_bind0
      · exact fr_runGuard _ fr_blk _ _ _
      · intro _; fr_tac
      refine qs_mono (qs_runGuard fr_blk hm hb) fun out s2 ⟨gi, s3, hP, hg, hs2, hout⟩ _ hk2 => ?_
      qs_bindc
      apply qs_getCtx
      intro _ _
      qs_bind0
      · fr_tac
      · intro _; fr_tac
      refine qs_mono (qs_and (qs_killAbove (sc := scopeIds s.ctx) out r0.2)
          (qs_killAbove_hi (t := t) (sc := scopeIds s.ctx) out r0.2))
        fun r s4 ⟨⟨hs4, hk, h0, he⟩, _, hhi⟩ _ _ => ?_
      subst s4
      refine qs_pure ⟨fun _ h => (nomatch h), fun st e h => ?_⟩
      cases h
      subst hout
      refine ⟨gi, s3, hP, hg, by rw [ite_eq_left hw, hs2], hk, fun x hx hown hmd => h0 x (hin x hx hown hmd),
        fun id hid hlt hown hmd => he id hid hlt hown ?_, hhi⟩
      rwa [hk2.prog]
    · have hwc : s.ctx.withs.contains t = false := by simpa using hw
      simp only [hwc, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
      qs_bind0
      · exact fr_probe _ (fr_runGuard _ fr_blk _ _ _)
      · intro _; fr_tac
      refine qs_mono (qs_probe (qs_runGuard fr_blk hm hb))
        fun out s2 ⟨hs2, _, gi, s3, hP, hg, _, hout⟩ _ _ => ?_
      subst s2
      qs_bindc
      apply qs_getCtx
      intro _ _
      qs_bind0
      · fr_tac
      · intro _; fr_tac
      refine qs_mono (qs_and (qs_killAbove (sc := scopeIds s.ctx) out r0.2)
          (qs_killAbove_hi (t := t) (sc := scopeIds s.ctx) out r0.2))
        fun r s4 ⟨⟨hs4, hk, h0, he⟩, _, hhi⟩ _ _ => ?_
      subst s4
      refine qs_pure ⟨fun _ h => (nomatch h), fun st e h => ?_⟩
      cases h
      subst hout
      exact ⟨gi, s3, hP, hg, by rw [ite_eq_right hw], hk, fun x hx hown hmd => h0 x (hin x hx hown hmd), he,
        hhi⟩
  · rw [he]
    exact qs_pure ⟨fun _ _ => rfl, fun _ _ h => nomatch h⟩

/-! ## The cut state's frame invariant -/

/-- The guarded code's block locals are locals the context binds. -/
theorem innerIds_locIds {c : Check.Ctx} {g : GuardFrame} {id : Nat} (h : id ∈ innerIds c g) :
    id ∈ locIds (binds c) := by
  simp only [innerIds, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨sc, hsc, ⟨x, b⟩, hx, hb⟩ := h
  cases b with
  | loc j =>
    dsimp only at hb; cases hb
    exact locIds_of_mem (x := x) (by
      simp only [binds, List.mem_flatMap, List.mem_reverse]
      exact ⟨sc, List.mem_of_mem_take hsc, hx⟩)
  | cap _ => dsimp only at hb; cases hb

theorem foldl_unown_size (xs : List Nat) (f : Flow) (n : Nat) (hx : ∀ x ∈ xs, x < n)
    (hf : f.owned.size ≤ n) : (xs.foldl (fun st x => st.set x false) f).owned.size ≤ n := by
  induction xs generalizing f with
  | nil => exact hf
  | cons x xs ih =>
    rw [List.foldl_cons]
    exact ih _ (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      (setAt_size_le _ _ _ _ _ hf (hx x List.mem_cons_self))

theorem foldl_unown_dead (xs : List Nat) (f : Flow) :
    (xs.foldl (fun st x => st.set x false) f).dead = f.dead := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih]; rfl

theorem guardIn_get (c : Check.Ctx) (g : GuardFrame) (f : Flow) (id : Nat) :
    (guardIn c g f).get id =
      if id ∈ innerIds c g ++ innerPend c g ++ crossedNodes c g then false else f.get id :=
  foldl_unown_get _ _ _

theorem guardIn_dead (c : Check.Ctx) (g : GuardFrame) (f : Flow) : (guardIn c g f).dead = false :=
  (foldl_unown_dead _ _).trans rfl

/-- Kept records: a record of the filtered list is one of the list's, below the bound. -/
theorem lookup_filter_lt {β : Type} {c : Int} : ∀ {l : List (Int × β)} {u : Int} {F : β},
    (l.filter (·.1 < c)).lookup u = some F → l.lookup u = some F ∧ u < c
  | [], _, _, h => by simp at h
  | (k, b) :: l, u, F, h => by
    by_cases hk : k < c
    · rw [List.filter_cons_of_pos (by simpa using hk)] at h
      by_cases hu : u = k
      · subst hu; simp only [List.lookup, beq_self_eq_true] at h ⊢; exact ⟨h, hk⟩
      · have hb : (u == k) = false := by simpa using hu
        simp only [List.lookup, hb] at h ⊢; exact lookup_filter_lt h
    · rw [List.filter_cons_of_neg (by simpa using hk)] at h
      obtain ⟨h1, h2⟩ := lookup_filter_lt h
      have hb : (u == k) = false := by simp only [beq_eq_false_iff_ne]; intro e; subst e; exact hk h2
      simp only [List.lookup, hb]; exact ⟨h1, h2⟩

/-- The cut state on the flow an abort reaches a guard with keeps a dead frame node. -/
theorem stale_cutSt {s : St} {g : GuardFrame} {o : List GuardFrame} {fr id : Nat}
    (h : StaleAll s fr id) : StaleAll (cutSt s g o (guardIn s.ctx g s.flow)) fr id :=
  ⟨guardIn_stale h.1, fun u F hF => h.2 u F (lookup_filter_lt hF).1⟩

theorem GuardAt.binds {s1 s : St} {g : GuardFrame} (h : GuardAt s1 g s) (o : List GuardFrame)
    (st : Flow) : binds (cutSt s g o st).ctx = binds s1.ctx := by
  unfold KW.Refine.binds; dsimp only [cutSt]; rw [h.scopes]

theorem GuardAt.pend {s1 s : St} {g : GuardFrame} (h : GuardAt s1 g s) {id : Nat}
    (hid : id ∈ s1.ctx.pending) : id ∈ s.ctx.pending := by
  rw [← h.pending] at hid; exact List.mem_of_mem_drop hid

/-- The cut state binds a suffix of the state's bindings: no binding there names an unbound node. -/
theorem Unbound.cut {s : St} {g : GuardFrame} {o : List GuardFrame} {st : Flow} {id : Nat}
    (h : Unbound s id) : Unbound (cutSt s g o st) id := fun hm => h (by
  have e : binds s.ctx = (s.ctx.scopes.take (s.ctx.scopes.length - g.depth)).flatMap List.reverse ++
      siteBinds s.ctx g := by
    unfold KW.Refine.binds siteBinds; rw [← List.flatMap_append, List.take_append_drop]
  rw [e, locIds_append]; exact List.mem_append_right _ hm)


/-- The state `runGuard` checks a guard from keeps the frame invariant: its context is the
guard's site's over the locals grown since, its flow the abort's with the guarded code's block
locals unowned, its abort paths those to the site's `with`s. -/
theorem winv_cutSt {p : Program} {s1 s : St} {g : GuardFrame} (hw1 : WInv p s1) (hw : WInv p s)
    (h : GuardAt s1 g s) (hph : PendHi g s) :
    WInv p (cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)) := by
  have hb := h.binds s1.ctx.guards (guardIn s.ctx g s.flow)
  have hsz := h.locals.size
  have hlv : ∀ id, id < s1.ctx.locals.size →
      lvlOf (cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)) id = lvlOf s1 id :=
    fun id hid => LocExt.lvl h.locals hid
  refine { prog := hw.prog, mute := hw.mute, abKeys := ?_, withsLt := ?_,
           pendLe := ?_, pendSz := ?_, pendFresh := ?_, pendNG := ?_, abPend := ?_,
           guardIds := ?_, flowSz := ?_, bindSz := ?_, bindLe := ?_, guardLe := ?_, abSz := ?_,
           outer := ?_, capsLe := ?_, frame := ?_, selfIds := ?_, ownW := hw.ownW,
           mutFree := MutFree.of_ctx hw.mutFree, kb := h.kb, loanK := hw.loanK, varK := hw.varK,
           genU := fun j hj hk => by
             obtain ⟨a, c, d⟩ := hw.genU j hj hk
             refine ⟨Unbound.cut a, ?_, fun u F hF => d u F (lookup_filter_lt hF).1⟩
             show (guardIn s.ctx g s.flow).get j = false
             rw [guardIn_get]; split
             · rfl
             · exact c,
           stack := hw1.stack.lex rfl h.scopes h.withs h.pending (Int.le_of_eq h.level.symm)
             ⟨h.locals.1, h.locals.2⟩ h.frame h.clause }
  · intro u F hF
    obtain ⟨hF, hu⟩ := lookup_filter_lt hF
    show u ∈ s.ctx.withs.drop (s.ctx.withs.length - g.withs)
    rw [h.withs]; exact h.withsHi u (hw.abKeys u F hF) hu
  · intro t ht
    change t ∈ s.ctx.withs.drop (s.ctx.withs.length - g.withs) at ht
    rw [h.withs] at ht
    show t < g.level
    rw [h.level]; exact hw1.withsLt t ht
  · intro id hid
    change id ∈ s.ctx.pending.drop (s.ctx.pending.length - g.pending) at hid
    rw [h.pending] at hid
    rw [hlv id (hw1.pendSz id hid)]; show _ ≤ g.level; rw [h.level]; exact hw1.pendLe id hid
  · intro id hid
    change id ∈ s.ctx.pending.drop (s.ctx.pending.length - g.pending) at hid
    rw [h.pending] at hid
    exact Nat.lt_of_lt_of_le (hw1.pendSz id hid) hsz
  · intro id hid
    change id ∈ s.ctx.pending.drop (s.ctx.pending.length - g.pending) at hid
    rw [h.pending] at hid; rw [hb]; exact hw1.pendFresh id hid
  · intro id hid
    change id ∈ s.ctx.pending.drop (s.ctx.pending.length - g.pending) at hid
    rw [h.pending] at hid; exact hw1.pendNG id hid
  · intro u F hF' id hid hle
    obtain ⟨hF, _⟩ := lookup_filter_lt hF'
    change id ∈ s.ctx.pending.drop (s.ctx.pending.length - g.pending) at hid
    have hid' : id ∈ s.ctx.pending := List.mem_of_mem_drop hid
    rw [hw.abPend u F hF id hid' hle]
    show s.flow.get id = (guardIn s.ctx g s.flow).get id
    rw [guardIn_get]
    split
    · rename_i hin
      rcases List.mem_append.mp hin with hin | hin
      rcases List.mem_append.mp hin with hin | hin
      rotate_left 2
      · exact absurd hin (not_crossed (pend_scopeIds hid'))
      · exact absurd (innerIds_locIds hin) (hw.pendFresh id hid')
      · obtain ⟨l, hl, hge⟩ := hph id hin
        have hu : u < g.level := (lookup_filter_lt hF').2
        have : lvlOf s id = l.level := by simp [lvlOf, Array.getD_eq_getD_getElem?, hl]
        change lvlOf s id ≤ u at hle
        omega
    · rfl
  · intro g' hg id hid; exact Nat.lt_of_lt_of_le (hw1.guardIds g' hg id hid) hsz
  · exact foldl_unown_size _ _ _ (fun x hx => (List.mem_append.mp hx).elim
      (fun hx => (List.mem_append.mp hx).elim
        (fun hx => hw.bindSz x (innerIds_locIds hx))
        (fun hx => hw.pendSz x (List.mem_of_mem_take hx)))
      (fun hx => (crossed_spec hx).1)) hw.flowSz
  · intro id hid; rw [hb] at hid; exact Nat.lt_of_lt_of_le (hw1.bindSz id hid) hsz
  · intro id hid; rw [hb] at hid
    rw [hlv id (hw1.bindSz id hid)]; show _ ≤ g.level; rw [h.level]; exact hw1.bindLe id hid
  · intro g' hg; show g'.level ≤ g.level; rw [h.level]; exact hw1.guardLe g' hg
  · intro u F hF; exact hw.abSz u F (lookup_filter_lt hF).1
  · show Check.OUTER ≤ g.level; rw [h.level]; exact hw1.outer
  · intro x ci hx; rw [hb] at hx; show ci.level ≤ g.level; rw [h.level]; exact hw1.capsLe x ci hx
  · intro f hf
    change s.ctx.frame = some f at hf
    rw [h.frame] at hf
    obtain ⟨h1, h2, h3, -⟩ := hw1.frame f hf
    refine ⟨Nat.lt_of_lt_of_le h1 hsz, by rw [hb]; exact h2, ?_, ?_⟩
    · change f ∉ s.ctx.pending.drop (s.ctx.pending.length - g.pending)
      rw [h.pending]; exact h3
    · exact (hw.frame f (h.frame.trans hf)).2.2.2.of_ctx (Nat.le_refl _) (fun _ _ => rfl) rfl rfl rfl
        (fun t ht => .inl (List.mem_of_mem_drop ht)) rfl
  · intro ws hws x id hm
    obtain ⟨h1, h2, h3, h4⟩ := hw.selfIds ws hws x id hm
    refine ⟨h1, fun h2' => h2 ?_, fun h3' => h3 (List.mem_of_mem_drop h3'), h4⟩
    have e : binds s.ctx = (s.ctx.scopes.take (s.ctx.scopes.length - g.depth)).flatMap
        List.reverse ++ binds (cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)).ctx := by
      unfold KW.Refine.binds cutSt; rw [← List.flatMap_append, List.take_append_drop]
    rw [e, locIds_append]; exact List.mem_append_right _ h2'

/-! ## `edgeCheck` across the guard in force, as the frames see it (decision 813) -/

/-- A local bound in `c` is a block local of guard `g`'s guarded expression or bound at its site. -/
theorem locIds_inner_site {c : Check.Ctx} {g : GuardFrame} {id : Nat}
    (h : id ∈ locIds (binds c)) : id ∈ innerIds c g ∨ id ∈ locIds (siteBinds c g) := by
  have e : binds c = (c.scopes.take (c.scopes.length - g.depth)).flatMap List.reverse ++
      siteBinds c g := by
    unfold KW.Refine.binds siteBinds; rw [← List.flatMap_append, List.take_append_drop]
  rw [e, locIds_append] at h
  rcases List.mem_append.mp h with h | h
  · left
    obtain ⟨x, hx⟩ := mem_locIds h
    simp only [List.mem_flatMap, List.mem_reverse] at hx
    obtain ⟨sc, hsc, hx⟩ := hx
    simp only [innerIds, List.mem_flatMap, List.mem_filterMap]
    exact ⟨sc, hsc, (x, .loc id), hx, rfl⟩
  · exact .inr h

set_option maxHeartbeats 8000000 in
/-- A quiet `unwind` to `t` from a `WInv` state, the guard in force's block checked by
`chkBlock n` under the frame statement (`hB`): an error leaves the mute count; a result keeps
what checking keeps, and for a recorded abort the path owns each bound local at or below `t`
that no crossed guard's run may change as the flow does, and each pending operand at or below `t`
as the flow does. Without a guard above `t` that is `qs_unwind`; across the guard in force it is
`qs_unwind_one` on the run `hB` gives from the cut state, its operands pushed inside the guarded
expression above `t` (`PendHi`); a crossing that leaves the unit runs it as a probe, which changes
nothing. -/
theorem qs_unwind_ctl {p : Program} {n : Nat} {t : Int} {s : St} (hB : CtlB p n) (hw : WInv p s) :
    QS (Check.unwind (Check.chkBlock n) t) s fun r s' => s'.mute = s.mute ∧ ∀ st e, r = .ok (st, e) →
      Ctl p s s' ∧ WInv p s' ∧ s'.flow = s.flow ∧ s'.aborted = s.aborted ∧
      (t ∈ s.ctx.withs → (∀ j < s'.ctx.locals.size, (s'.ctx.locals.getD j default).kind = .generation →
          st.get j = false) ∧
        (∀ id ∈ locIds (binds s.ctx), lvlOf s id ≤ t → ¬ Crossed s.ctx t id →
          s.flow.get id = true → st.get id = true) ∧
        (∀ id ∈ s.ctx.pending, lvlOf s id ≤ t → st.get id = s.flow.get id) ∧
        st.owned.size ≤ s'.ctx.locals.size ∧
        (GuardsQ s → ∀ fr id, s.ctx.frame = some fr → id < s.ctx.locals.size → StaleAll s fr id →
          StaleF st fr id) ∧
        ∀ fr id, s.ctx.frame = some fr → id < s.ctx.locals.size → Unbound s id → fr ∈ s.flow.orig id →
          fr ∈ st.orig id) := by
  have lv : ∀ {id : Nat} {u : Int}, lvlOf s id ≤ u → ∀ l, s.ctx.locals[id]? = some l → l.level ≤ u :=
    fun {id u} h l hl => by simpa [lvlOf, Array.getD_eq_getD_getElem?, hl] using h
  by_cases hx : GuardsLe s t
  · refine qs_mono (qs_unwind (fr_chkBlock n) hx) fun r s' ⟨hs', hst⟩ => ?_
    rw [hs']
    refine ⟨rfl, fun st e hr => ⟨Ctl.refl p s, hw, rfl, rfl, fun _ => ?_⟩⟩
    have hu := (hst st e hr).1
    have hnc : ∀ id, ¬ Crossed s.ctx t id := fun id ⟨g, hg, hlt, _⟩ => by
      have := hx g hg; omega
    exact ⟨fun j hj hk => Bool.eq_false_iff.mpr fun e' => (by
        have := hu.1 _ e'; rw [(hw.genU j hj hk).2.1] at this; cases this),
      fun id _ hlv hcr hown => by rw [hu.2.1 id hcr (lv hlv)]; exact hown,
      fun id _ hlv => hu.2.1 id (hnc id) (lv hlv), hu.2.2.2.1 hw.flowSz hw.guardIds,
      fun _ _ _ _ _ hs => unwState_stale hu hs.1, fun _ id _ _ _ h => by
        show _ ∈ st.origins.getD id []; rw [hu.2.2.2.2]; exact h⟩
  obtain ⟨g0, hg0, hlt0⟩ : ∃ g ∈ s.ctx.guards, t < g.level :=
    Classical.byContradiction fun hn => hx fun g hg => Int.not_lt.mp fun h => hn ⟨g, hg, h⟩
  rcases hw.stack with hgs | ⟨g, s1, hgs, hw1, hg1, hat, hsy, hex, hph⟩
  · rw [hgs] at hg0; cases hg0
  have hgm : g ∈ s.ctx.guards := by rw [hgs]; exact List.mem_singleton_self _
  have hlt : t < g.level := by rw [hgs, List.mem_singleton] at hg0; subst hg0; exact hlt0
  have hf : s.ctx.guards.zipIdx.filter (fun x => decide (x.1.level > t)) = [(g, 0)] := by
    rw [hgs]; simp [hlt]
  have hcut : cutSt s g (s.ctx.guards.drop (0 + 1)) (guardIn s.ctx g s.flow) =
      cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow) := by rw [hgs, hg1]; rfl
  have hwc : WInv p (cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)) :=
    winv_cutSt ⟨hw1, .inl hg1⟩ hw hat hph
  have hgsc : GSyn (cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)) g.body :=
    ⟨hsy, .inl (by simp [cutSt, hg1])⟩
  have hb := hB g.body _ (w2T hex) hwc hgsc
  rw [← hcut] at hb
  refine qs_mono (qs_unwind_one (fr_chkBlock n) hw.mute hf fun _ => hb) fun r s' ⟨herr, hok⟩ => ?_
  refine ⟨?_, fun st e hr => ?_⟩
  · rcases r with e | ⟨st, e⟩
    · rw [herr e rfl]
    · obtain ⟨_, s2, ⟨hc2, _, _, _⟩, _, hs', _⟩ := hok st e rfl
      by_cases hrec : t ∈ s.ctx.withs
      · rw [ite_eq_left hrec] at hs'; subst hs'; exact (ctl_restSt hc2).keeps.mute
      · rw [ite_eq_right hrec] at hs'; subst hs'; rfl
  obtain ⟨_, s2, ⟨hc2, hw2, hk2, hst2⟩, _, hs', hka, _, _⟩ := hok st e hr
  by_cases hrec : t ∈ s.ctx.withs
  rotate_left
  · rw [ite_eq_right hrec] at hs'; subst s'
    exact ⟨Ctl.refl p s, hw, rfl, rfl, fun h => absurd h hrec⟩
  rw [ite_eq_left hrec] at hs'; subst hs'
  -- the locals at or below `t` keep their level in the run's final state
  have lv2 : ∀ {id : Nat}, id < s.ctx.locals.size → lvlOf s id ≤ t →
      ∀ l, s2.ctx.locals[id]? = some l → l.level ≤ t := fun {id} hsz hlv l hl => by
    have h0 := Array.getElem?_eq_getElem hsz
    rw [hc2.locals.same id _ h0] at hl; cases hl
    exact lv hlv _ h0
  refine ⟨ctl_restSt hc2, winv_restSt hw hc2 hw2.ownW hw2.mutFree (fun f hf => (hw2.frame f hf).2.2.2)
    hw2.loanK hw2.varK,
    rfl, rfl, fun _ => ⟨fun j hj hk => Bool.eq_false_iff.mpr fun e' => (by
      have := hka.1 _ e'; rw [(hw2.genU j hj hk).2.1] at this; cases this), ?_, ?_, hka.2.2.2.1 hw2.flowSz,
    fun hq fr id hfr hid hs => hka.stale (hst2 (hq g hgm) (fun g' hg' => by simp [cutSt, hgs] at hg')
      fr id hfr hid (stale_cutSt hs)).1,
    fun fr id hfr hid hu h => by
      have h' : fr ∈ (guardIn s.ctx g s.flow).orig id := by rw [guardIn_orig]; exact h
      rw [hka.orig]
      exact (hc2.forig fr id hfr hid hu.cut h').1⟩⟩
  · intro id hid hlv hcr hown
    have hni : id ∉ innerIds s.ctx g := fun h => hcr ⟨g, hgm, hlt, .inr (.inl h)⟩
    have hsite : id ∈ locIds (siteBinds s.ctx g) := (locIds_inner_site hid).resolve_left hni
    have hun : Unnamed (cutSt s g (s.ctx.guards.drop (0 + 1)) (guardIn s.ctx g s.flow))
        (W2.fv g.body) id := fun x hx he => hcr ⟨g, hgm, hlt, .inr (.inr ⟨x, hx, he⟩)⟩
    have hnp : id ∉ innerPend s.ctx g := fun h => by
      obtain ⟨l, hl, hge⟩ := hph id h
      have := lv hlv l hl; omega
    have hin : (cutSt s g (s.ctx.guards.drop (0 + 1)) (guardIn s.ctx g s.flow)).flow.get id = true := by
      show (guardIn s.ctx g s.flow).get id = true
      rw [guardIn_get, ite_eq_right (by simp [hni, hnp, not_crossed (locIds_scopeIds hid)])]
      exact hown
    rw [hka.2.1 id (lv2 (hw.bindSz id hid) hlv)]
    exact hk2.flow id hsite hun hin
  · intro id hid hlv
    have hsplit : id ∈ s.ctx.pending.take (s.ctx.pending.length - g.pending) ++
        s.ctx.pending.drop (s.ctx.pending.length - g.pending) := by
      rw [List.take_append_drop]; exact hid
    rcases List.mem_append.mp hsplit with ht' | hd
    · obtain ⟨l, hl, hge⟩ := hph id ht'
      have := lv hlv l hl; omega
    · have hni : id ∉ innerIds s.ctx g := fun h => hw.pendFresh id hid (innerIds_locIds h)
      have hnp : id ∉ innerPend s.ctx g := fun h => by
        obtain ⟨l, hl, hge⟩ := hph id h
        have := lv hlv l hl; omega
      rw [hka.2.1 id (lv2 (hw.pendSz id hid) hlv), hc2.pend id hd]
      show (guardIn s.ctx g s.flow).get id = _
      rw [guardIn_get, ite_eq_right (by simp [hni, hnp, not_crossed (pend_scopeIds hid)])]

/-- `edgeCheck` sets `guardLands` around an abort's `unwind` (decision 3664): a context field no
invariant reads. -/
def landsSt (s : St) (b : Bool) : St := { s with ctx := { s.ctx with guardLands := b } }

theorem ctl_landsSt {p : Program} (s : St) (b : Bool) : Ctl p s (landsSt s b) :=
  ⟨keeps_triv rfl rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨Nat.le_refl _, fun _ _ h => h⟩, fun _ _ => rfl, AbExt.of_eq rfl, rfl, rfl,
    fun _ _ _ _ _ h => OrigOn.of_eq h rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem winv_landsSt {p : Program} {s : St} (b : Bool) (hw : WInv p s) : WInv p (landsSt s b) :=
  ⟨⟨hw.prog, hw.mute, hw.abKeys, hw.withsLt, hw.pendLe, hw.pendSz, hw.pendFresh, hw.pendNG,
    hw.abPend, hw.guardIds, hw.flowSz, hw.bindSz, hw.bindLe, hw.guardLe, hw.abSz, hw.outer,
    hw.capsLe, hw.frame, hw.selfIds, hw.ownW, MutFree.of_ctx hw.mutFree, hw.kb, hw.loanK, hw.varK,
    hw.genU⟩,
    hw.stack.lex rfl rfl rfl rfl (Int.le_refl _) ⟨Nat.le_refl _, fun _ _ h => h⟩ rfl rfl⟩

/-- `edgeCheck` records the paths an abort stops at the `with`s it crosses (`recordCrossing`,
decision 3751): a field no invariant reads. -/
theorem ctl_crossSt {p : Program} (s : St) (X : List (Int × Check.Flow × Nat)) : Ctl p s (crossSt s X) :=
  ⟨keeps_triv rfl rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨Nat.le_refl _, fun _ _ h => h⟩, fun _ _ => rfl, AbExt.of_eq rfl, rfl, rfl,
    fun _ _ _ _ _ h => OrigOn.of_eq h rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem winv_crossSt {p : Program} {s : St} (X : List (Int × Check.Flow × Nat)) (hw : WInv p s) :
    WInv p (crossSt s X) :=
  ⟨⟨hw.prog, hw.mute, hw.abKeys, hw.withsLt, hw.pendLe, hw.pendSz, hw.pendFresh, hw.pendNG,
    hw.abPend, hw.guardIds, hw.flowSz, hw.bindSz, hw.bindLe, hw.guardLe, hw.abSz, hw.outer,
    hw.capsLe, hw.frame, hw.selfIds, hw.ownW, MutFree.of_ctx hw.mutFree, hw.kb, hw.loanK, hw.varK,
    hw.genU⟩,
    hw.stack.lex rfl rfl rfl rfl (Int.le_refl _) ⟨Nat.le_refl _, fun _ _ h => h⟩ rfl rfl⟩

set_option maxHeartbeats 8000000 in
/-- A quiet `edgeCheck` from a `WInv` state whose guard in force's block checks under the frame
statement (`hB`): what checking keeps, ownership kept on the flow and on the new records as
`Keep` asks, and the dead frame node (`StaleK`: the guard's block assigns nothing, `GStack`). A
recorded abort across the guard runs its block (`qs_unwind_ctl`), so the state's locals grow and
only `Ctl` holds, not `s'.ctx = s.ctx` (`qs_edgeCheck_ctl`). Quiet, no path ends a local owed:
each one listed would be reported. -/
theorem qs_edgeCheck_ctlS {p : Program} {n : Nat} {here : Eff} {site : String} {line : Nat}
    {s : St} (hB : CtlB p n) (hw : WInv p s) :
    QS (Check.edgeCheck (Check.chkBlock n) here site line) s fun _ s' =>
      Ctl p s s' ∧ WInv p s' ∧ Keep [] s s' ∧ s'.flow = s.flow ∧ (GuardsQ s → StaleK s s') := by
  unfold Check.edgeCheck
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_mono (qs_forIn_steps2
    (R := fun _ a => Ctl p s a ∧ WInv p a ∧ Keep [] s a ∧ a.flow = s.flow ∧ (GuardsQ s → StaleK s a))
    (fun _ _ => by fr_tac) ?_ here.aborts [] s
      ⟨Ctl.refl p s, hw, Keep.refl [] s, rfl, fun _ => StaleK.refl s⟩)
    fun _ a h _ _ => qs_pure h
  intro ⟨t, w⟩ done a ⟨hca, hwa, hka, hfa, hsa⟩
  dsimp only
  have hm : a.mute = 0 := hwa.mute
  qs_bindc
  apply qs_getFlow
  intro _ _
  split
  · exact qs_pure ⟨rfl, hca, hwa, hka, hfa, hsa⟩
  -- the guards the abort runs judge the `&mut` parameters' referents where it lands in this unit
  -- (`guardLands`, decision 3664): a context field no invariant reads
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_modifyCtx; intro _ _
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_mono (qs_unwind_ctl hB (winv_landsSt (a.ctx.withs.contains t) hwa))
    fun r a1 ⟨hm2, hok⟩ _ _ => ?_
  refine qs_xd (fr_recordCrossing _ (fr_chkBlock n) _ _) (xd_recordCrossing _ _ _) (fun _ => by fr_tac)
    fun X => ?_
  qs_bindc; apply qs_modifyCtx; intro _ _
  show QS _ (landsSt (crossSt a1 X) a.ctx.guardLands) _
  have eb : Ctl p a1 (landsSt (crossSt a1 X) a.ctx.guardLands) :=
    (ctl_crossSt a1 X).trans (ctl_landsSt _ _)
  have ewb : WInv p a1 → WInv p (landsSt (crossSt a1 X) a.ctx.guardLands) :=
    fun h => winv_landsSt _ (winv_crossSt X h)
  have efl : (landsSt (crossSt a1 X) a.ctx.guardLands).flow = a1.flow := rfl
  have eab : (landsSt (crossSt a1 X) a.ctx.guardLands).aborted = a1.aborted := rfl
  have elo : (landsSt (crossSt a1 X) a.ctx.guardLands).ctx.locals = a1.ctx.locals := rfl
  generalize landsSt (crossSt a1 X) a.ctx.guardLands = a2 at eb ewb efl eab elo ⊢
  replace hm2 : a2.mute = a.mute := eb.keeps.mute.trans hm2
  rcases r with e | ⟨st, ended⟩
  · cases e <;> exact qs_bind (fr_errBlamed _ _ _ _) (fun _ => fr_pure _) (qs_errBlamed (hm2.trans hm))
  obtain ⟨hc2, hw2, hf2, ha2, hfacts⟩ := hok st ended rfl
  replace hc2 : Ctl p a a2 := (ctl_landsSt a _).trans (hc2.trans eb)
  replace hw2 : WInv p a2 := ewb hw2
  replace hf2 : a2.flow = a.flow := efl.trans hf2
  replace ha2 : a2.aborted = a.aborted := eab.trans ha2
  try dsimp only
  -- releasing the unwound owners is S6 R5 only (`unwindRelease_free`)
  have hprog : Check.usesMut a2.prog = false := hw2.prog ▸ hw2.mutFree.prog
  qs_bindc; apply qs_prog; intro _ _
  simp only [Check.unwindRelease_free hprog, pure_bind]
  -- each local the path ends owed is reported: quiet, it ends none
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  rcases ended with _ | ⟨x, xs⟩
  rotate_left
  · rw [List.forIn_cons]
    qs_bind0
    · fr_tac
    · intro r; cases r <;> fr_tac
    qs_bindc; apply qs_local; intro _ _
    qs_bindc; apply qs_prog; intro _ _
    exact qs_bind (fr_errBlamed _ _ _ _) (fun _ => fr_pure _) (qs_errBlamed (hm2.trans hm))
  rw [List.forIn_nil]
  refine qs_pure fun _ _ => ?_
  qs_bindc
  apply qs_getCtx
  intro _ _
  split
  case isFalse =>
    have hk0 : Keep [] a a2 :=
      ⟨fun _ _ _ h => by rw [hf2]; exact h, fun u F hF hn => (by rw [ha2, hn] at hF; cases hF),
        fun u F F' hF hF' _ _ _ _ _ _ hFi => by rw [ha2, hF] at hF'; cases hF'; exact hFi⟩
    -- no `&mut` parameter keeps a path leaving the unit (decision 2460)
    qs_bindc; apply qs_getCtx; intro _ _
    simp only [hw2.mutFree.muts, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact qs_pure ⟨rfl, hca.trans hc2, hw2, hka.trans hk0 hca hw, hf2.trans hfa,
      fun hq => (hsa hq).trans hca fun _ _ _ _ h => StaleAll.of_eq hf2 ha2 h⟩
  rename_i hwt
  have ht : t ∈ a.ctx.withs := by rw [← hc2.withs]; simpa using hwt
  obtain ⟨hlg, hkp, hpd, hsz, hsta, hori⟩ := hfacts ht
  rw [← elo] at hlg
  rw [← elo] at hsz
  qs_bindc
  refine qs_noop (noop_unwoundHolders _ _ _) ?_
  intro _ _
  qs_bindc
  apply qs_get
  intro _ _
  try dsimp only
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_mono (qs_mergeAborted (hm2.trans hm)) fun out a3 ⟨ha3, hne, hat⟩ _ _ => ?_
  subst a3
  qs_bindc
  apply qs_modify
  intro _ _
  have hout := merge_out hne hat
  have hp2 : a2.prog = p := hw2.prog
  have hext : AbExt p a2 { a2 with aborted := out } := fun u F0 hF0 => by
    obtain ⟨F', h1', k⟩ := merge_ext hne hat u F0 hF0
    refine ⟨F', h1', fun hd0 => ?_⟩
    obtain ⟨hd', h2', h3', h4'⟩ := k hd0
    exact ⟨hd', h2', fun id l hl hmd => h3' id l hl (by rw [hp2]; exact hmd), h4'⟩
  have hor : ∀ fr id, a.ctx.frame = some fr → id < a.ctx.locals.size → Unbound a id →
      fr ∈ a.flow.orig id → OrigOn a { a2 with aborted := out } fr id := fun fr id hfr hid hu h =>
    ⟨by show fr ∈ a2.flow.orig id; rw [hf2]; exact h, fun u F hF hd hn => by
      rcases hout u F hF with ⟨_, h'⟩ | ⟨rfl, ⟨_, rfl⟩ | ⟨F0, hF0, hj⟩⟩
      · rw [ha2] at h'; exact absurd h' hd
      · exact hori fr id hfr hid hu h
      · rw [ha2] at hF0; rw [hj.eq_of_dead (hn F0 hF0)]; exact hori fr id hfr hid hu h⟩
  have hst : GuardsQ s → StaleK a { a2 with aborted := out } := fun hq fr id hfr hid hs => by
    have hsta := hsta (hq.ctl (hca.trans (ctl_landsSt a _)))
    refine ⟨by show StaleF a2.flow fr id; rw [hf2]; exact hs.1, fun u F hF => ?_⟩
    rcases hout u F hF with ⟨_, h⟩ | ⟨rfl, ⟨_, rfl⟩ | ⟨F0, hF0, hj⟩⟩
    · rw [ha2] at h; exact hs.2 u F h
    · exact hsta fr id hfr hid hs
    · rw [ha2] at hF0; exact hj.stale (hs.2 _ F0 hF0) (hsta fr id hfr hid hs)
  have hc24 : Ctl p a { a2 with aborted := out } :=
    ⟨hc2.keeps.trans (keeps_triv rfl rfl rfl rfl rfl rfl rfl), hc2.scopes, hc2.level, hc2.withs,
      hc2.guards, hc2.pending, hc2.clause, ⟨hc2.locals.1, hc2.locals.2⟩,
      fun id hid => hc2.pend id hid, hc2.ab.trans hext hc2.locals, hc2.frame, hc2.resumeTy, hor, hc2.hdr⟩
  have hw4 : WInv p { a2 with aborted := out } := by
    refine hw2.of_aborted (keeps_triv rfl rfl rfl rfl rfl rfl rfl) rfl rfl
      (fun u F hF => ?_) (fun u F hF id hid hlv => ?_) (fun u F hF => ?_) (fun u F hF j hj hk => ?_)
    · rcases hout u F hF with ⟨_, h⟩ | ⟨rfl, _⟩
      · exact hw2.abKeys u F h
      · rw [hc2.withs]; exact ht
    · rcases hout u F hF with ⟨_, h⟩ | ⟨rfl, h⟩
      · exact hw2.abPend u F h id hid hlv
      · have hid' : id ∈ a.ctx.pending := hc2.pending ▸ hid
        have hlv' : lvlOf a id ≤ u := by
          rw [← LocExt.lvl hc2.locals (hwa.pendSz id hid')]; exact hlv
        have hst : st.get id = a2.flow.get id := by rw [hpd id hid' hlv', hf2]
        rcases h with ⟨_, rfl⟩ | ⟨F0, hF0, hj⟩
        · exact hst
        · rw [hj.eq (by rw [hw2.abPend u F0 hF0 id hid hlv, hst]), hst]
    · rcases hout u F hF with ⟨_, h⟩ | ⟨rfl, ⟨_, rfl⟩ | ⟨F0, hF0, hj⟩⟩
      · exact hw2.abSz u F h
      · exact hsz
      · exact Nat.le_trans hj.size (Nat.max_le.mpr ⟨hw2.abSz _ F0 hF0, hsz⟩)
    · rcases hout u F hF with ⟨_, h⟩ | ⟨rfl, ⟨_, rfl⟩ | ⟨F0, hF0, hm'⟩⟩
      · exact (hw2.genU j hj hk).2.2 u F h
      · exact hlg j hj hk
      · exact hm'.unown ((hw2.genU j hj hk).2.2 _ F0 hF0) (hlg j hj hk)
  have hk24 : Keep [] a { a2 with aborted := out } := by
    refine ⟨fun id _ _ hown => by show a2.flow.get id = true; rw [hf2]; exact hown, ?_, ?_⟩
    · intro u F hF hnone id hid hlv _ hcr hown
      rcases hout u F hF with ⟨_, h⟩ | ⟨rfl, ⟨_, rfl⟩ | ⟨F0, hF0, _⟩⟩
      · rw [ha2, hnone] at h; cases h
      · exact hkp id hid hlv hcr hown
      · rw [ha2, hnone] at hF0; cases hF0
    · intro u F F' hF hF' id hid hlv _ hcr hown hFi
      rcases hout u F' hF' with ⟨_, h⟩ | ⟨rfl, ⟨hn, rfl⟩ | ⟨F0, hF0, hj⟩⟩
      · rw [ha2, hF] at h; cases h; exact hFi
      · rw [ha2, hF] at hn; cases hn
      · rw [ha2, hF] at hF0; cases hF0; exact hj.and hFi (hkp id hid hlv hcr hown)
  exact qs_pure ⟨rfl, hca.trans hc24, hw4, hka.trans hk24 hca hw, hf2.trans hfa,
    fun hq => (hsa hq).trans hca (hst hq)⟩

/-- `qs_edgeCheck_ctlS` without the dead frame node. -/
theorem qs_edgeCheck_ctl {p : Program} {n : Nat} {here : Eff} {site : String} {line : Nat}
    {s : St} (hB : CtlB p n) (hw : WInv p s) :
    QS (Check.edgeCheck (Check.chkBlock n) here site line) s fun _ s' =>
      Ctl p s s' ∧ WInv p s' ∧ Keep [] s s' ∧ s'.flow = s.flow :=
  qs_mono (qs_edgeCheck_ctlS hB hw) fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- A quiet `edgeCheck` keeps the dead frame node (`qs_edgeCheck_ctlS`). -/
theorem qs_edgeCheck_stk {p : Program} {n : Nat} {here : Eff} {site : String} {line : Nat}
    {s : St} (hB : CtlB p n) (hw : WInv p s) (hq : GuardsQ s) :
    QS (Check.edgeCheck (Check.chkBlock n) here site line) s fun _ s' => StaleK s s' :=
  qs_mono (qs_edgeCheck_ctlS hB hw) fun _ _ h => h.2.2.2.2 hq

/-- A quiet `pointCheck` from a `WInv` state: as `qs_edgeCheck_ctl`; the rest only reports. -/
theorem qs_pointCheck_ctl {p : Program} {n : Nat} {here : Eff} {site : String} {line : Nat}
    {s : St} (hB : CtlB p n) (hw : WInv p s) :
    QS (Check.pointCheck (Check.chkBlock n) here site line) s fun _ s' =>
      Ctl p s s' ∧ WInv p s' ∧ Keep [] s s' ∧ s'.flow = s.flow :=
  qs_pointCheck_of hw.ownW (fr_edgeCheck _ (fr_chkBlock n) _ _ _) (qs_edgeCheck_ctl hB hw)

/-- A quiet `pointCheck` keeps the dead frame node (`qs_edgeCheck_stk`). -/
theorem qs_pointCheck_stk {p : Program} {n : Nat} {here : Eff} {site : String} {line : Nat}
    {s : St} (hB : CtlB p n) (hw : WInv p s) (hq : GuardsQ s) :
    QS (Check.pointCheck (Check.chkBlock n) here site line) s fun _ s' => StaleK s s' :=
  qs_pointCheck_of hw.ownW (fr_edgeCheck _ (fr_chkBlock n) _ _ _) (qs_edgeCheck_stk hB hw hq)

/-- `qs_pointCheck_stk` with the guards' condition in the postcondition. -/
theorem qs_pointCheck_stkQ {p : Program} {n : Nat} {here : Check.Eff} {site : String} {line : Nat}
    {s : St} (hB : CtlB p n) (hw : WInv p s) :
    QS (Check.pointCheck (Check.chkBlock n) here site line) s fun _ s' => GuardsQ s → StaleK s s' :=
  fun hQ hq => qs_pointCheck_stk hB hw hq hQ

end KW.Refine
