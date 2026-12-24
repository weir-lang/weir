/-
The simulation's `edgeCheck` at an abort point inside `x on_abort { g }` (Kernel W step 8.4,
decision 817): an abort recorded to a `with` level below the guard runs its block there
(`runGuard`), and the record it leaves realizes check₂'s run of the block on the abort's record
(`CrossAb`), given what the simulation of that run gives (`CutB`).
-/
module

public import KW.Refine.RecDeadSpec
public import KW.Refine.FrLive

@[expose] public section

namespace KW.Refine
open KW.Check (St Flow CTy Eff GuardFrame Local)

/-! ## The relation of a record a crossed guard's run leaves -/

/-- `DeadH.keep` with its premises over every local. -/
theorem DeadH.keepAll {p : Program} {s : St} {f f' : Flow} {id : Nat} (h : DeadH p s f id)
    (ho : ∀ k, ∀ j ∈ f.orig k, j ∈ f'.orig k) (hown : ∀ j, f.get j = false → f'.get j = false) :
    DeadH p s f' id :=
  h.keep (fun k _ => ho k) fun j _ => hown j

/-- `KillAbove` keeps a dead holder dead: it keeps the origins and only unowns (G2 (c)). -/
theorem DeadH.killAbove {p : Program} {s : St} {ls : Array Check.Local} {t : Int} {f st : Flow}
    {id : Nat} (hk : KillAbove ls t f st) (h : DeadH p s f id) : DeadH p s st id :=
  h.keepAll (fun k j hj => by rw [hk.orig]; exact hj) fun j hj => by
    cases e : st.get j
    · rfl
    · rw [hk.1 j e] at hj; cases hj

/-- `CorrX` with no block exemption (`Ex []`) is `Corr`. -/
theorem CorrX.nil {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Check.Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrX p s f G (Ex [] s f) cm bs Γ mk) : Corr p s f G cm bs Γ mk :=
  CorrN.X_mono (fun _ hi => hi.elim (fun e => e.elim) id) h

/-- Unwinding to `t` after a crossed guard ran keeps a relation of what the guard left with its
context, nothing held, where every local that context owns and must be destroyed sits at or below
`t` (`KillAbove` unowns only the locals above `t`). -/
theorem corr_kill_md {p : Program} {s : St} {f st : Flow} {t : Int}
    (hk : KillAbove s.ctx.locals t f st) :
    ∀ {cm : Int} {bs : List (String × Check.Binding)} {Γ : W2.Ctx} {mk : List Bool},
    Corr p s f (fun _ => False) cm bs Γ mk → NoHeld Γ →
    (∀ id ∈ mdOwnIds p bs Γ mk, lvlOf s id ≤ t) → Corr p s st (fun _ => False) cm bs Γ mk := by
  intro cm bs Γ mk h
  unfold Corr at h ⊢
  generalize nuOf bs Γ = ν at h ⊢
  induction h with
  | nil => intros; exact .nil _
  | @loc cm x id T o bs Γ mk hl hlv ho hg hcp hr ih =>
    intro hnh hlow
    have hlow' : ∀ j ∈ mdOwnIds p bs Γ mk, lvlOf s j ≤ t := fun j hj =>
      hlow j (by rw [mdOwnIds_cons_ne (by simp)]; exact List.mem_append_right _ hj)
    refine .loc hl hlv ⟨fun hw => ho.1 (hk.1 id hw), fun hmd ho' => ?_⟩ hg hcp (ih hnh.tail hlow')
    have hle : lvlOf s id ≤ t := hlow id (by
      rw [mdOwnIds_cons_ne (by simp)]
      refine List.mem_append_left _ ?_
      simp [mdHere, ho', hmd])
    rw [hk.2.1 id fun l hl' => by simpa [lvlOf, Array.getD_eq_getD_getElem?, hl'] using hle]
    exact ho.2 hmd ho'
  | @masked cm x id T bs Γ mk hl hlv hr ih =>
    intro hnh hlow
    exact .masked hl hlv (ih hnh.tail fun j hj => hlow j (by
      rw [mdOwnIds_cons_ne (by simp)]; exact List.mem_append_right _ hj))
  | held =>
    intro hnh _
    exact absurd List.mem_cons_self (hnh _ _)
  | @cap cm cm' x ci sg bs Γ mk h1 h2 h3 hr ih =>
    intro hnh hlow
    exact .cap h1 h2 h3 (ih hnh.tail fun j hj => hlow j (by
      rw [mdOwnIds_cons_ne (by simp)]; exact List.mem_append_right _ hj))
  | @inst cm cm' x ci i bs Γ mk h1 h2 h3 h4 h5 h6 hr ih =>
    intro hnh hlow
    exact .inst h1 h2 h3 h4 h5 h6 (ih hnh.tail fun j hj => hlow j (by
      rw [mdOwnIds_cons_ne (by simp)]; exact List.mem_append_right _ hj))
  | @self cm cm' bs Γ mk h1 h2 hr ih =>
    intro hnh hlow
    exact .self h1 h2 (ih hnh.tail fun j hj => hlow j (by rw [mdOwnIds_other]; exact hj))
  | @selfS cm cm' hn own bs Γ mk h1 h2 h3 hr ih =>
    intro hnh hlow
    exact .selfS h1 h2 (h3.lose hk.1)
      (ih hnh.tail fun j hj => hlow j (by rw [mdOwnIds_selfS]; exact hj))
  | ref hl hlv hrr hφ hr ih =>
    intro hnh hlow
    exact .ref hl hlv hrr ⟨fun hm => by rw [hk.orig]; exact hφ.1 hm, hφ.2.1,
      fun n hn => by rw [hk.orig]; exact hφ.2.2.1 n hn,
      fun hb hs => (hφ.2.2.2.1 hb hs).killAbove hk, hφ.2.2.2.2⟩ (ih hnh.tail fun j hj => hlow j (by
      rw [mdOwnIds_cons_ne (by simp)]; exact List.mem_append_right _ hj))

/-- Inside guard `g` installed at `s1`, weir's bindings are the guarded code's own (the scopes
above the frame's) over the install's. -/
theorem GuardAt.binds_split {s1 s : St} {g : GuardFrame} (h : GuardAt s1 g s) :
    KW.Refine.binds s.ctx = (s.ctx.scopes.take (s.ctx.scopes.length - g.depth)).flatMap List.reverse ++
      KW.Refine.binds s1.ctx := by
  unfold KW.Refine.binds
  rw [← h.scopes, ← List.flatMap_append, List.take_append_drop]

/-- The path an abort to `t` records after crossing guard `g` (run from the cut state `cutSt` to
`s2` with W₂ outcome `og`, `KillAbove` of its flow) realizes `og`'s context: a local that context
owns and must be destroyed is owned where the run ends (`Post`'s relation), so, by R-Edge where
the path ends it (`hrep`), at or below `t`. Decision 816's escape levels need no position
premise. Dead holders are a record's (`DeadHR`): a witness the run's state leaves unbound is
unbound in the install's bindings, though the abort point binds the guarded code's locals again. -/
theorem cross_corr_md {p : Program} {C : W2.Cert} {g : GuardFrame} {a s0 s1 s2 : St}
    {Γ Γ0 A : W2.Ctx} {mk mk0 mkc : List Bool} {cm0 : Int} {H : List String} {og : W2.Out}
    {gi : Check.Info} {t : Int} {st : Flow} (hg : GInst p C g a Γ mk s0 s1 Γ0 cm0 mk0 H)
    (hic : Inv p C (cutSt a g [] (guardIn a.ctx g a.flow)) (W2.Ctx.restore A Γ0).prune cm0 mkc)
    (hog : W2.chk p C (W2.Ctx.restore A Γ0).prune g.body = some og)
    (hpo : Post p C (cutSt a g [] (guardIn a.ctx g a.flow)) (W2.Ctx.restore A Γ0).prune cm0 mkc og gi s2)
    (hn : og.ty ≠ .never) (hk : KillAbove s2.ctx.locals t s2.flow st)
    (hrep : ∀ id ∈ locIds (binds a.ctx), t < lvlOf a id → s2.flow.get id = true →
      Check.mustDestroy p (a.ctx.locals.getD id default).ty = false) :
    CorrN p (restSt a s2) st (fun _ => False) (DeadHR p (restSt a s2) st (binds s0.ctx))
      (nuOf (binds s0.ctx) og.ctx) cm0 (binds s0.ctx) og.ctx mkc := by
  have hb : binds (cutSt a g [] (guardIn a.ctx g a.flow)).ctx = binds s0.ctx := by
    rw [hg.at_.binds [] (guardIn a.ctx g a.flow)]; unfold KW.Refine.binds; rw [hg.ctl1.scopes]
  obtain ⟨hcorr, -, -, -⟩ := hpo.ok hn
  have hnh : NoHeld og.ctx := (hic.noHeld rfl).gle (KW.Soundness.chk_gle _ hog)
  have hb2 : binds s2.ctx = binds (cutSt a g [] (guardIn a.ctx g a.flow)).ctx := by
    unfold KW.Refine.binds; rw [hpo.ctl.scopes]
  rw [← hb]
  refine CorrN.X_mono (X := DeadH p s2 st)
    (fun _ h => let ⟨j, hj, hne, hlt, hub, hv, hd⟩ := h
      ⟨j, hj, hne, hlt, .inl (by rw [← hb2]; exact hub), hv, hd⟩) <|
    corr_ctx (s := s2) rfl rfl rfl
    (corr_kill_md hk (corr_G (fun _ h => h.elim) hcorr.nil) hnh
      fun id hid => Int.not_lt.mp fun hlt => ?_)
  obtain ⟨hown, T, hT, hmd⟩ := corr_mdOwn hcorr.nil hid
  have hidc : id ∈ locIds (binds (cutSt a g [] (guardIn a.ctx g a.flow)).ctx) := mdOwnIds_locIds hid
  have hida : id ∈ locIds (binds a.ctx) := by
    rw [GuardAt.binds_split hg.at_, locIds_append]
    rw [hg.at_.binds [] (guardIn a.ctx g a.flow)] at hidc
    exact List.mem_append_right _ hidc
  have hsz : id < a.ctx.locals.size := hic.winv.bindSz id hidc
  have hlv : lvlOf s2 id = lvlOf a id := LocExt.lvl hpo.ctl.locals hsz
  have hmdT : Check.mustDestroy p (a.ctx.locals.getD id default).ty = true := by
    obtain ⟨hty, _⟩ := LocOK.getD hT
    have e : s2.ctx.locals.getD id default = a.ctx.locals.getD id default :=
      LocExt.getD hpo.ctl.locals hsz
    rw [← e, hty, ← md_of p T hT.choose_spec.2.2.2]
    exact hmd
  have := hrep id hida (by rw [← hlv]; exact hlt) hown
  rw [hmdT] at this; cases this

/-! ## `unwind` and `edgeCheck` with the guard's run simulated -/

set_option maxHeartbeats 4000000 in
/-- A quiet `unwind` to `t`: with no guard in force above it, what `qs_unwind` gives; across the
guard in force, what `qs_unwind_one` gives, its run from the cut state satisfying `P` (`hP`). -/
theorem qs_unwind_sim {p : Program} {n : Nat} {t : Int} {s : St} {P : Check.Info → St → Prop}
    (hw : WInv p s)
    (hP : ∀ g, s.ctx.guards = [g] → TouchOK s g (guardIn s.ctx g s.flow) →
      QS (Check.chkBlock n g.body) (cutSt s g [] (guardIn s.ctx g s.flow)) P) :
    QS (Check.unwind (Check.chkBlock n) t) s fun r s' => ∀ st e, r = .ok (st, e) →
      (GuardsLe s t → s' = s ∧ UnwState s.ctx s.flow t st ∧
        (∀ id ∈ scopeIds s.ctx, t < lvlOf s id → s.flow.get id = true →
          Check.mustDestroy s.prog (s.ctx.locals.getD id default).ty = true → id ∈ e) ∧
        ∀ id, id < s.ctx.locals.size → t < (s.ctx.locals.getD id default).level → st.get id = false) ∧
      (¬ GuardsLe s t → ∃ g gi s2, s.ctx.guards = [g] ∧ P gi s2 ∧ GuardTy gi ∧
        s' = (if t ∈ s.ctx.withs then restSt s s2 else s) ∧ KillAbove s'.ctx.locals t s2.flow st ∧
        (∀ id ∈ innerIds s.ctx g ++ innerPend s.ctx g, s.flow.get id = true →
          Check.mustDestroy s.prog (s.ctx.locals.getD id default).ty = true → id ∈ e) ∧
        (∀ id ∈ scopeIds s.ctx, t < (s'.ctx.locals.getD id default).level → s2.flow.get id = true →
          Check.mustDestroy s.prog (s'.ctx.locals.getD id default).ty = true → id ∈ e) ∧
        ∀ id, id < s'.ctx.locals.size → t < (s'.ctx.locals.getD id default).level → st.get id = false) := by
  by_cases hx : GuardsLe s t
  · exact qs_mono (qs_and (qs_unwind (fr_chkBlock n) hx) (qs_unwind_hiLe (fr_chkBlock n) hx))
      fun r s' ⟨⟨hs', hst⟩, hhi⟩ st e hr =>
        ⟨fun _ => ⟨hs', (hst st e hr).1, (hst st e hr).2, hhi st e hr⟩, fun h => absurd hx h⟩
  obtain ⟨g0, hg0, hlt0⟩ : ∃ g ∈ s.ctx.guards, t < g.level :=
    Classical.byContradiction fun hn => hx fun g hg => Int.not_lt.mp fun h => hn ⟨g, hg, h⟩
  rcases hw.stack with hgs | ⟨g, s1, hgs, -, -, -⟩
  · rw [hgs] at hg0; cases hg0
  have hlt : t < g.level := by rw [hgs, List.mem_singleton] at hg0; subst hg0; exact hlt0
  have hf : s.ctx.guards.zipIdx.filter (fun x => decide (x.1.level > t)) = [(g, 0)] := by
    rw [hgs]; simp [hlt]
  have hb := hP g hgs
  have hcut : cutSt s g (s.ctx.guards.drop (0 + 1)) (guardIn s.ctx g s.flow) =
      cutSt s g [] (guardIn s.ctx g s.flow) := by rw [hgs]; rfl
  rw [← hcut] at hb
  refine qs_mono (qs_unwind_one (fr_chkBlock n) hw.mute hf hb) fun r s' ⟨_, hok⟩ st e hr =>
    ⟨fun h => absurd h hx, fun _ => ?_⟩
  obtain ⟨gi, s2, hP2, hty, hs', hk, hin, hsc, hhi⟩ := hok st e hr
  exact ⟨g, gi, s2, hgs, hP2, hty, hs', hk, hin, hsc, hhi⟩

/-- The record at `t` of a recorded abort across the guard in force, from `s`: the edge check's
state `a` where it ran (as checking keeps `s`), the guard's run there (`P a`, to `s2`), the path
`KillAbove` of its flow, the record what the path was joined into, holding the path's origins
(decision 2482), and R-Edge where the path ends what the run left (the locals above `t`). -/
def CrsRec (p : Program) (P : St → Check.Info → St → Prop) (s : St) (t : Int) (s' : St) : Prop :=
  ∃ F, s'.aborted.lookup t = some F ∧ ∃ a gi s2 st, Ctl p s a ∧ WInv p a ∧ a.flow = s.flow ∧
    P a gi s2 ∧ KillAbove s2.ctx.locals t s2.flow st ∧ LocExt s2 s' ∧
    (restSt a s2).ctx.clause = s.ctx.clause ∧
    (st.dead = false → F.dead = false ∧ (∀ id, F.get id = true → st.get id = true) ∧
      (∀ (id : Nat) (l : Local), s2.ctx.locals[id]? = some l → Check.mustDestroy p l.ty = true →
        F.get id = st.get id) ∧ ∀ id x, x ∈ st.orig id → x ∈ F.orig id) ∧
    (∀ id ∈ locIds (binds s.ctx), t < lvlOf s id → s2.flow.get id = true →
      Check.mustDestroy p (s.ctx.locals.getD id default).ty = false) ∧
    (st.dead = false → ∀ id ∈ locIds (binds s.ctx), lvlOf s2 id ≤ t → ∀ j ∈ locIds (binds s.ctx),
      j ∈ st.orig id → t < lvlOf s2 j → (s2.ctx.locals.getD j default).kind = .var →
        DeadF p s2 F j = true)

theorem CrsRec.ext {p : Program} {P : St → Check.Info → St → Prop} {s a b : St} {t : Int}
    (hab : AbExt p a b) (hl : LocExt a b) (h : CrsRec p P s t a) : CrsRec p P s t b := by
  obtain ⟨F, hF, c, gi, s2, st, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨F', hF', k⟩ := hab t F hF
  refine ⟨F', hF', c, gi, s2, st, h1, h2, h3, h4, h5, ⟨Nat.le_trans h6.1 hl.1,
    fun id l h => hl.2 id l (h6.2 id l h)⟩, h7, fun hd => ?_, h9, fun hd id hid hlv j hj ho hlt hk =>
      DeadF.mono (h10 hd id hid hlv j hj ho hlt hk) fun x hx => ((k (h8 hd).1).2.1 x hx)⟩
  obtain ⟨hdF, hF1, hF2, hF3⟩ := h8 hd
  obtain ⟨hd', k1, k2, k3⟩ := k hdF
  exact ⟨hd', fun id h => hF1 id (k1 id h), fun id l hl' hmd => by
    rw [k2 id l (h6.2 id l hl') hmd]; exact hF2 id l hl' hmd, fun id x hx => k3 id x (hF3 id x hx)⟩

/-- What a quiet `edgeCheck` from an abort point `s` gives the simulation: what checking keeps;
R-Edge at each target on what its path ends as the point has it (a pending operand, a local no
crossed guard names or consumes, a block local of the guarded code it leaves); the record of each
target no guard in force sits above (`UnwFlow`); for each the guard in force sits above, the
record its run left (`CrsRec`) and, recorded or not, the run, after which the path ends nothing
owed above the target (`run`). -/
structure EdgeSim (p : Program) (P : St → Check.Info → St → Prop) (s : St) (ts : List Int)
    (s' : St) : Prop where
  ctl : Ctl p s s'
  winv : WInv p s'
  keep : Keep [] s s'
  flow : s'.flow = s.flow
  rep : s.flow.dead = false → ∀ t ∈ ts, ∀ id, (id ∈ locIds (binds s.ctx) ∨ id ∈ s.ctx.pending) →
    t < lvlOf s id → s.flow.get id = true →
    (id ∈ s.ctx.pending ∨ ¬ Crossed s.ctx t id ∨ ∃ g ∈ s.ctx.guards, id ∈ innerIds s.ctx g) →
    Check.mustDestroy p (s.ctx.locals.getD id default).ty = false
  rcd : s.flow.dead = false → ∀ t ∈ ts, t ∈ s.ctx.withs → GuardsLe s t →
    ∃ F, s'.aborted.lookup t = some F ∧ F.dead = false ∧ UnwFlow p s.ctx s.flow t F ∧ UnwDead p s t F
  crs : s.flow.dead = false → ∀ t ∈ ts, t ∈ s.ctx.withs → ¬ GuardsLe s t → CrsRec p P s t s'
  run : s.flow.dead = false → ∀ t ∈ ts, ¬ GuardsLe s t → ∃ a gi s2, Ctl p s a ∧ WInv p a ∧
    a.flow = s.flow ∧ P a gi s2 ∧ GuardTy gi ∧ ∀ id ∈ locIds (binds s.ctx), t < lvlOf s id →
      s2.flow.get id = true → Check.mustDestroy p (s.ctx.locals.getD id default).ty = false
  /-- The frame node stays owned (`qs_edgeCheck_fr`, decision 2482). -/
  fr : FrLive s → FrLive s'

/-- `EdgeSim` reads no `guardLands` (`landsSt`, decision 3664). -/
theorem EdgeSim.lands {p : Program} {P : St → Check.Info → St → Prop} {s : St} {ts : List Int}
    {a : St} (h : EdgeSim p P s ts a) (b : Bool) : EdgeSim p P s ts (landsSt a b) :=
  ⟨h.ctl.trans (ctl_landsSt a b), winv_landsSt b h.winv, ⟨h.keep.flow, h.keep.paths, h.keep.old⟩,
    h.flow, h.rep, h.rcd,
    fun hd t ht htw hG => (h.crs hd t ht htw hG).ext (a := a) (AbExt.of_eq rfl)
      ⟨Nat.le_refl _, fun _ _ h => h⟩,
    h.run, fun hf => FrLive.ctx rfl rfl rfl (h.fr hf)⟩

set_option maxHeartbeats 16000000 in
/-- The simulation counterpart of `qs_edgeCheck_ctl`: a quiet `edgeCheck` from a `WInv` state,
the guard in force's block checked by `chkBlock n` (`hB` for the frames, `hP` for its run from
the cut state at each of the check's states). -/
theorem qs_edgeCheck_sim {p : Program} {n : Nat} {here : Eff} {site : String} {line : Nat}
    {s : St} {P : St → Check.Info → St → Prop} (hB : CtlB p n) (hF : FrB p n) (hw : WInv p s)
    (hP : ∀ a, Ctl p s a → WInv p a → a.flow = s.flow → (FrLive s → FrLive a) → ∀ g,
      a.ctx.guards = [g] → TouchOK a g (guardIn a.ctx g a.flow) →
      QS (Check.chkBlock n g.body) (cutSt a g [] (guardIn a.ctx g a.flow)) (P a)) :
    QS (Check.edgeCheck (Check.chkBlock n) here site line) s fun _ s' =>
      EdgeSim p P s (here.aborts.map (·.1)) s' := by
  unfold Check.edgeCheck
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_mono (qs_forIn_steps2
    (R := fun done a => EdgeSim p P s done a)
    (fun _ _ => by fr_tac) ?_ here.aborts [] s
    ⟨Ctl.refl p s, hw, Keep.refl [] s, rfl, (fun _ _ h => by simp at h),
      (fun _ _ h => by simp at h), (fun _ _ h => by simp at h), (fun _ _ h => by simp at h), id⟩)
    fun _ a h _ _ => qs_pure (by simpa using h)
  intro ⟨t, w⟩ done a ha
  dsimp only
  have hca := ha.ctl
  have hwa := ha.winv
  have hfa := ha.flow
  have hm : a.mute = 0 := hwa.mute
  have hpa : a.prog = p := hwa.prog
  have ext : ∀ {Q : Int → Prop}, (∀ t' ∈ done, Q t') → Q t → ∀ t' ∈ done ++ [t], Q t' :=
    fun h1 h2 t' ht' => by
      rcases List.mem_append.mp ht' with h | h
      · exact h1 t' h
      · rw [List.mem_singleton] at h; rw [h]; exact h2
  qs_bindc
  apply qs_getFlow
  intro _ _
  split
  · -- a dead flow takes no path
    rename_i hdead
    have hd' : s.flow.dead = true := by rw [← hfa]; exact hdead
    have nd : s.flow.dead = false → False := fun hd => by rw [hd] at hd'; cases hd'
    exact qs_pure ⟨rfl, hca, hwa, ha.keep, hfa, fun hd => ext (ha.rep hd) (nd hd).elim,
      fun hd => ext (ha.rcd hd) (nd hd).elim, fun hd => ext (ha.crs hd) (nd hd).elim,
      fun hd => ext (ha.run hd) (nd hd).elim, ha.fr⟩
  rename_i hlive0
  have hd : s.flow.dead = false := by rw [← hfa]; simpa using hlive0
  -- the guards the abort runs judge the `&mut` parameters' referents where it lands in this unit
  -- (`guardLands`, decision 3664): a context field no invariant reads, so the abort runs from
  -- `landsSt a _`, which keeps what `a` has (`EdgeSim.lands`), and leaves `landsSt a1 _`
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_modifyCtx; intro _ _
  generalize a.ctx.guardLands = b0
  show QS _ (landsSt a (a.ctx.withs.contains t)) _
  have ha' := ha.lands (a.ctx.withs.contains t)
  generalize landsSt a (a.ctx.withs.contains t) = a at ha' ⊢
  replace ha := ha'
  have hca := ha.ctl
  have hwa := ha.winv
  have hfa := ha.flow
  have hm : a.mute = 0 := hwa.mute
  have hpa : a.prog = p := hwa.prog
  -- the run of the guard in force from the cut state: the frame facts and `P a`
  have hP' : ∀ g, a.ctx.guards = [g] → TouchOK a g (guardIn a.ctx g a.flow) → QS (Check.chkBlock n g.body)
      (cutSt a g [] (guardIn a.ctx g a.flow)) fun gi s2 =>
        (∀ g', a.ctx.guards = [g'] → Ctl p (cutSt a g' [] (guardIn a.ctx g' a.flow)) s2 ∧
          WInv p s2 ∧ Keep (W2.fv g'.body) (cutSt a g' [] (guardIn a.ctx g' a.flow)) s2) ∧
        P a gi s2 := by
    intro g hgs htk
    rcases hwa.stack with h0 | ⟨g1, s1, hgs1, hw1, hg1, hat, hsy, hex, hph⟩
    · rw [h0] at hgs; cases hgs
    have e : g1 = g := by rw [hgs] at hgs1; exact (List.cons.inj hgs1).1.symm
    rw [e] at hat hsy hex hph
    have hwc : WInv p (cutSt a g s1.ctx.guards (guardIn a.ctx g a.flow)) :=
      winv_cutSt ⟨hw1, .inl hg1⟩ hwa hat hph
    rw [hg1] at hwc
    have hgsc : GSyn (cutSt a g [] (guardIn a.ctx g a.flow)) g.body := ⟨hsy, .inl rfl⟩
    refine qs_mono (qs_and (hB g.body _ (codeT_of_code _ hex) hwc hgsc)
      (hP a hca hwa hfa ha.fr g hgs htk))
      fun gi s2 ⟨hf, hp⟩ => ⟨fun g' hg' => ?_, hp⟩
    rw [hgs] at hg'
    rw [← (List.cons.inj hg').1]; exact ⟨hf.1, hf.2.1, hf.2.2.1⟩
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_mono (qs_and (qs_and (qs_unwind_ctl hB hwa) (qs_unwind_sim hwa hP'))
    (qs_unwind_fr hB hF hwa)) fun r a1 ⟨⟨⟨hm2, hok⟩, hsim⟩, hfu⟩ _ _ => ?_
  refine qs_xd (fr_recordCrossing _ (fr_chkBlock n) _ _) (xd_recordCrossing _ _ _) (fun _ => by fr_tac)
    fun X => ?_
  qs_bindc; apply qs_modifyCtx; intro _ _
  show QS _ (landsSt (crossSt a1 X) b0) _
  generalize ea2 : landsSt (crossSt a1 X) b0 = a2
  replace hm2 : a2.mute = a.mute := by rw [← ea2]; exact hm2
  rcases r with e | ⟨st, en⟩
  · cases e <;> exact qs_bind (fr_errBlamed _ _ _ _) (fun _ => fr_pure _) (qs_errBlamed (hm2.trans hm))
  obtain ⟨hc2, hw2, hf2, ha2, hfacts⟩ := hok st en rfl
  replace hc2 : Ctl p a a2 := by
    rw [← ea2]; exact hc2.trans ((ctl_crossSt a1 X).trans (ctl_landsSt _ b0))
  replace hw2 : WInv p a2 := by rw [← ea2]; exact winv_landsSt b0 (winv_crossSt X hw2)
  replace hf2 : a2.flow = a.flow := by rw [← ea2]; exact hf2
  replace ha2 : a2.aborted = a.aborted := by rw [← ea2]; exact ha2
  have hsim' := hsim st en rfl
  have el : a1.ctx.locals = a2.ctx.locals := by rw [← ea2]; rfl
  rw [el] at hsim' hfacts
  try dsimp only
  -- releasing the unwound owners is S6 R5 only (`unwindRelease_free`)
  have hprog : Check.usesMut a2.prog = false := hw2.prog ▸ hw2.mutFree.prog
  qs_bindc; apply qs_prog; intro _ _
  simp only [Check.unwindRelease_free hprog, pure_bind]
  -- what the path ends owed is reported: quiet, it ends nothing owed
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_mono (P := fun _ s' => en = [] ∧ s' = a2) ?_ fun _ a3 ⟨hen, ha3⟩ _ _ => ?_
  · rcases en with _ | ⟨x, en⟩
    · exact qs_pure ⟨rfl, rfl⟩
    · rw [List.forIn_cons]
      qs_bind0
      · fr_tac
      · intro r; cases r <;> fr_tac
      qs_bindc
      apply qs_local
      intro _ _
      qs_bindc
      apply qs_prog
      intro _ _
      exact qs_bind (fr_errBlamed _ _ _ _) (fun _ => fr_pure _) (qs_errBlamed (hm2.trans hm))
  subst a3 hen
  have hb : binds a.ctx = binds s.ctx := by unfold KW.Refine.binds; rw [hca.scopes]
  have hsz : ∀ id, (id ∈ locIds (binds s.ctx) ∨ id ∈ s.ctx.pending) → id < s.ctx.locals.size :=
    fun id hid => hid.elim (hw.bindSz id) (hw.pendSz id)
  have hsc : ∀ id, (id ∈ locIds (binds s.ctx) ∨ id ∈ s.ctx.pending) → id ∈ scopeIds a.ctx :=
    fun id hid => hid.elim (fun h => locIds_scopeIds (by rw [hb]; exact h))
      (fun h => pend_scopeIds (by rw [hca.pending]; exact h))
  have hla : ∀ id, (id ∈ locIds (binds s.ctx) ∨ id ∈ s.ctx.pending) →
      a.ctx.locals.getD id default = s.ctx.locals.getD id default :=
    fun id hid => LocExt.getD hca.locals (hsz id hid)
  have hla2 : ∀ id, (id ∈ locIds (binds s.ctx) ∨ id ∈ s.ctx.pending) →
      a2.ctx.locals.getD id default = s.ctx.locals.getD id default :=
    fun id hid => LocExt.getD (hca.trans hc2).locals (hsz id hid)
  -- R-Edge at the path's end, from what `unwind` lists there
  have hfin : ∀ s2 : St, (∀ id ∈ scopeIds a.ctx, t < (a2.ctx.locals.getD id default).level →
      s2.flow.get id = true → Check.mustDestroy a.prog (a2.ctx.locals.getD id default).ty = true →
        id ∈ ([] : List Nat)) →
      ∀ id, (id ∈ locIds (binds s.ctx) ∨ id ∈ s.ctx.pending) → t < lvlOf s id →
        s2.flow.get id = true → Check.mustDestroy p (s.ctx.locals.getD id default).ty = false := by
    intro s2 hsc2 id hid hlt h2
    cases emd : Check.mustDestroy p (s.ctx.locals.getD id default).ty
    · rfl
    · exact absurd (hsc2 id (hsc id hid) (by rw [hla2 id hid]; exact hlt) h2
        (by rw [hla2 id hid, hpa]; exact emd)) List.not_mem_nil
  -- R-Edge on the path as the abort point has it
  have hnew_rep : ∀ id, (id ∈ locIds (binds s.ctx) ∨ id ∈ s.ctx.pending) → t < lvlOf s id →
      s.flow.get id = true →
      (id ∈ s.ctx.pending ∨ ¬ Crossed s.ctx t id ∨ ∃ g ∈ s.ctx.guards, id ∈ innerIds s.ctx g) →
      Check.mustDestroy p (s.ctx.locals.getD id default).ty = false := by
    intro id hid hlt hown hprem
    by_cases hG : GuardsLe s t
    · obtain ⟨-, -, hsc0, -⟩ := hsim'.1 (GuardsLe.of hca.guards hG)
      cases emd : Check.mustDestroy p (s.ctx.locals.getD id default).ty
      · rfl
      · exact absurd (hsc0 id (hsc id hid) (by rw [LocExt.lvl hca.locals (hsz id hid)]; exact hlt)
          (by rw [hfa]; exact hown) (by rw [hla id hid, hpa]; exact emd)) List.not_mem_nil
    obtain ⟨g, gi, s2, hgs, ⟨hfr, -⟩, -, -, -, hinner, hsc2, -⟩ :=
      hsim'.2 fun h => hG (GuardsLe.of hca.guards.symm h)
    obtain ⟨hcut, -, hkeep⟩ := hfr g hgs
    have hgm : g ∈ a.ctx.guards := by rw [hgs]; exact List.mem_singleton_self _
    have hltg : t < g.level :=
      Int.not_le.mp fun h => hG fun g' hg' => by
        rw [← hca.guards, hgs, List.mem_singleton] at hg'; rw [hg']; exact h
    by_cases hin : id ∈ innerIds a.ctx g ++ innerPend a.ctx g
    · -- ended where the abort reaches the guard
      cases emd : Check.mustDestroy p (s.ctx.locals.getD id default).ty
      · rfl
      · exact absurd (hinner id hin (by rw [hfa]; exact hown) (by rw [hla id hid, hpa]; exact emd))
          List.not_mem_nil
    -- kept by the run, then ended at the path's end
    have hin3 : id ∉ innerIds a.ctx g ++ innerPend a.ctx g ++ crossedNodes a.ctx g := fun h =>
      (List.mem_append.mp h).elim hin (not_crossed (hsc id hid))
    refine hfin s2 hsc2 id hid hlt ?_
    have hpend : id ∈ s.ctx.pending → s2.flow.get id = true := fun hp => by
      have hp' : id ∈ a.ctx.pending := by rw [hca.pending]; exact hp
      have hsplit : id ∈ innerPend a.ctx g ++ a.ctx.pending.drop (a.ctx.pending.length - g.pending) := by
        unfold innerPend; rw [List.take_append_drop]; exact hp'
      rcases List.mem_append.mp hsplit with h1 | h1
      · exact absurd (List.mem_append_right _ h1) hin
      · rw [hcut.pend id h1]
        show (guardIn a.ctx g a.flow).get id = true
        rw [guardIn_get, ite_eq_right hin3, hfa]; exact hown
    rcases hprem with hp | hnc | ⟨g', hg', hi'⟩
    · exact hpend hp
    · rcases hid with hl | hp
      · have hnca : ¬ Crossed a.ctx t id := fun h => hnc ((Crossed.of_ctx hca.guards hca.scopes).1 h)
        have hni : id ∉ innerIds a.ctx g := fun h => hin (List.mem_append_left _ h)
        have hsite : id ∈ locIds (siteBinds a.ctx g) :=
          (locIds_inner_site (by rw [hb]; exact hl)).resolve_left hni
        have hun : Unnamed (cutSt a g [] (guardIn a.ctx g a.flow)) (W2.fv g.body) id :=
          fun x hx he => hnca ⟨g, hgm, hltg, .inr (.inr ⟨x, hx, he⟩)⟩
        have hin' : (cutSt a g [] (guardIn a.ctx g a.flow)).flow.get id = true := by
          show (guardIn a.ctx g a.flow).get id = true
          rw [guardIn_get, ite_eq_right hin3, hfa]; exact hown
        exact hkeep.flow id hsite hun hin'
      · exact hpend hp
    · rw [← hca.guards, hgs, List.mem_singleton] at hg'
      have e : innerIds a.ctx g = innerIds s.ctx g := by unfold innerIds; rw [hca.scopes]
      rw [hg', ← e] at hi'
      exact absurd (List.mem_append_left _ hi') hin
  -- the run across the guard in force, recorded or not
  have hnew_run : ¬ GuardsLe s t → ∃ a' gi s2, Ctl p s a' ∧ WInv p a' ∧ a'.flow = s.flow ∧
      P a' gi s2 ∧ GuardTy gi ∧ ∀ id ∈ locIds (binds s.ctx), t < lvlOf s id → s2.flow.get id = true →
        Check.mustDestroy p (s.ctx.locals.getD id default).ty = false := fun hG => by
    obtain ⟨g, gi, s2, -, ⟨-, hPa⟩, hty, -, -, -, hsc2, -⟩ :=
      hsim'.2 fun h => hG (GuardsLe.of hca.guards.symm h)
    exact ⟨a, gi, s2, hca, hwa, hfa, hPa, hty, fun id hid => hfin s2 hsc2 id (.inl hid)⟩
  have rep2 := fun hd => ext (ha.rep hd) hnew_rep
  have run2 := fun hd => ext (ha.run hd) hnew_run
  qs_bindc
  apply qs_getCtx
  intro _ _
  split
  case isFalse hwt =>
    have hk0 : Keep [] a a2 :=
      ⟨fun _ _ _ h => by rw [hf2]; exact h, fun u F hF hn => (by rw [ha2, hn] at hF; cases hF),
        fun u F F' hF hF' _ _ _ _ _ _ hFi => by rw [ha2, hF] at hF'; cases hF'; exact hFi⟩
    have hnw : t ∉ s.ctx.withs := fun htw => hwt (by rw [hc2.withs, hca.withs]; simpa using htw)
    -- no `&mut` parameter keeps a path leaving the unit (decision 2460)
    qs_bindc; apply qs_getCtx; intro _ _
    simp only [hw2.mutFree.muts, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact qs_pure ⟨rfl, hca.trans hc2, hw2, ha.keep.trans hk0 hca hw, hf2.trans hfa, rep2,
      fun hd => ext (fun t' ht' htw hG => by
        obtain ⟨F, hF, hdF, hU, hD⟩ := ha.rcd hd t' ht' htw hG
        exact ⟨F, by rw [ha2]; exact hF, hdF, hU, hD⟩) (fun htw => absurd htw hnw),
      fun hd => ext (fun t' ht' htw hG => by
        obtain ⟨F, hF, c, gi, s3, st', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ha.crs hd t' ht' htw hG
        exact ⟨F, by rw [ha2]; exact hF, c, gi, s3, st', h1, h2, h3, h4, h5,
          ⟨Nat.le_trans h6.1 hc2.locals.1, fun id l h => hc2.locals.2 id l (h6.2 id l h)⟩, h7, h8,
          h9⟩) (fun htw => absurd htw hnw), run2,
      fun h => FrLive.ctx hc2.frame hf2 ha2 (ha.fr h)⟩
  rename_i hwt
  have ht : t ∈ a.ctx.withs := by rw [← hc2.withs]; simpa using hwt
  obtain ⟨hlg, hkp, hpd, hsz2, -, hori⟩ := hfacts ht
  qs_bindc
  refine qs_mono (qs_unwoundHolders (hm2.trans hm) hw2.mutFree.muts)
    fun _ a3 ⟨ha3, hq⟩ _ _ => ?_
  subst a3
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
      · exact hsz2
      · exact Nat.le_trans hj.size (Nat.max_le.mpr ⟨hw2.abSz _ F0 hF0, hsz2⟩)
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
  have hab4 : AbExt p a { a2 with aborted := out } := hc24.ab
  have hl4 : LocExt a { a2 with aborted := out } := hc24.locals
  -- the record at `t`
  have hrecF : ∃ F, out.lookup t = some F := by
    rcases hat with ⟨_, h⟩ | ⟨_, F, _, h, _⟩
    · exact ⟨_, h⟩
    · exact ⟨F, h⟩
  obtain ⟨Ft, hFt⟩ := hrecF
  have hfl : FrLive s → FrLive { a2 with aborted := out } := fun h fr hfr => by
    have hla := ha.fr h
    change a2.ctx.frame = some fr at hfr
    rw [hc2.frame] at hfr
    refine ⟨by show a2.flow.get fr = true; rw [hf2]; exact (hla fr hfr).1, fun u F hF => ?_⟩
    rcases hout u F hF with ⟨_, h'⟩ | ⟨_, ⟨_, hFs⟩ | ⟨F0, hF0, hj⟩⟩
    · rw [ha2] at h'; exact (hla fr hfr).2 u F h'
    · rw [hFs]; exact hfu st [] rfl ht hla fr hfr
    · rw [ha2] at hF0; exact hj.and ((hla fr hfr).2 _ F0 hF0) (hfu st [] rfl ht hla fr hfr)
  refine qs_pure ⟨rfl, hca.trans hc24, hw4, ha.keep.trans hk24 hca hw, hf2.trans hfa, rep2,
    fun hd => ext (fun t' ht' htw hG => ?_) (fun _ hG => ?_),
    fun hd => ext (fun t' ht' htw hG => (ha.crs hd t' ht' htw hG).ext hab4 hl4) (fun _ hG => ?_),
    run2, hfl⟩
  · obtain ⟨F0, hF0, hd0, hU, hD⟩ := ha.rcd hd t' ht' htw hG
    obtain ⟨F', h1', k⟩ := hab4 t' F0 hF0
    obtain ⟨hd', h2', h3', h4'⟩ := k hd0
    exact ⟨F', h1', hd', hU.mono h2' ⟨fun id l hl hmd => h3' id l (hca.locals.2 id l hl) hmd, h4'⟩,
      hD.mono h2'⟩
  · obtain ⟨rfl, hu, -, hhi⟩ := hsim'.1 (GuardsLe.of hca.guards hG)
    obtain ⟨F, hF, hdF, hF1, hF2, hF3⟩ := merge_rec_live hu.2.2.1 hat
    refine ⟨F, hF, hdF, ⟨fun id h => by rw [← hfa]; exact hu.1 id (hF1 id h),
      fun id l hl hmd hown hlv hcr => ?_, fun id x hx => hF3 id x ?_⟩, ?_⟩
    · have hl' := hca.locals.2 id l hl
      have hl2 : a2.ctx.locals[id]? = some l := by rw [← el]; exact hl'
      rw [hF2 id l hl2 (by rw [hp2]; exact hmd),
        hu.2.1 id (fun h => hcr ((Crossed.of_ctx hca.guards hca.scopes).1 h))
          fun l' hl'' => by rw [hl'] at hl''; cases hl''; exact hlv]
      rw [hfa]; exact hown
    · show x ∈ st.origins.getD id []; rw [hu.2.2.2.2, hfa]; exact hx
    · -- the locals above `t` the path's holders link to are dead on it (`unwoundHolders`, quiet)
      intro id hid hlv j hj ho hlt hk'
      have hjs := hsz j (.inl hj)
      unfold DeadF
      have hFj : F.get j = false := by
        cases e : F.get j
        · rfl
        · have := hF1 j e
          rw [hhi j (Nat.lt_of_lt_of_le hjs hca.locals.1) (by rw [hla j (.inl hj)]; exact hlt)] at this
          cases this
      rw [hFj]
      cases hc : Check.isCopy p (s.ctx.locals.getD j default).ty
      · simp
      · exfalso
        have es : ∀ x, x ∈ scopeIds a1.ctx → x ∈ scopeIds a2.ctx := fun x h => by
          rw [← ea2]; exact h
        have eg : ∀ x, a1.ctx.locals.getD x default = a2.ctx.locals.getD x default := fun x => by
          rw [el]
        refine hq id (es _ (hsc id (.inl hid))) (by rw [← eg, hla id (.inl hid)]; exact hlv) j
          (es _ (hsc j (.inl hj)))
          (by rw [← eg, hla j (.inl hj)]; exact hlt) (by rw [← eg, hla j (.inl hj)]; exact hk')
          (by rw [← eg, hla j (.inl hj), hp2]; exact hc) ?_
        show j ∈ st.origins.getD id []
        rw [hu.2.2.2.2, hfa]; exact ho
  · obtain ⟨g, gi, s2, -, ⟨-, hP2⟩, -, hs', hk, -, hsc2, hhi⟩ :=
      hsim'.2 fun h => hG (GuardsLe.of hca.guards.symm h)
    rw [ite_eq_left ht] at hs'
    subst hs' ea2
    refine ⟨Ft, hFt, a, gi, s2, st, hca, hwa, hfa, hP2, hk, ⟨Nat.le_refl _, fun _ _ h => h⟩,
      hc2.clause.trans hca.clause, fun hst => ?_, fun id hid => hfin s2 hsc2 id (.inl hid),
      fun hst id hid hlv j hj ho hlt hk' => ?_⟩
    rotate_left
    · -- the locals above `t` the path's holders link to are dead on it (`unwoundHolders`, quiet)
      obtain ⟨F, hF, -, hF1, -, -⟩ := merge_rec_live hst hat
      have hFF : F = Ft := by
        have : out.lookup t = some F := hF
        rw [hFt] at this; exact (Option.some.inj this).symm
      subst hFF
      have hsc' : ∀ id ∈ locIds (binds s.ctx), id ∈ scopeIds (restSt a s2).ctx := fun id h =>
        locIds_scopeIds (c := (restSt a s2).ctx) (by show id ∈ locIds (binds a.ctx); rw [hb]; exact h)
      have hjs : j < s2.ctx.locals.size :=
        Nat.lt_of_lt_of_le (hsz j (.inl hj)) (hca.trans hc2).locals.1
      unfold DeadF
      have hFj : F.get j = false := by
        cases e : F.get j
        · rfl
        · have := hF1 j e; rw [hhi j hjs hlt] at this; cases this
      rw [hFj]
      cases hc : Check.isCopy p (s2.ctx.locals.getD j default).ty
      · simp
      · exact absurd ho (hq id (hsc' id hid) hlv j (hsc' j hj) hlt hk' (by rw [hp2]; exact hc))
    obtain ⟨F, hF, hdF, hF1, hF2, hF3⟩ := merge_rec_live hst hat
    have hFF : F = Ft := by
      have : out.lookup t = some F := hF
      rw [hFt] at this; exact (Option.some.inj this).symm
    subst hFF
    exact ⟨hdF, hF1, fun id l hl hmd => hF2 id l hl (by rw [hp2]; exact hmd), hF3⟩

/-- A quiet `pointCheck` as `qs_edgeCheck_sim`; the rest only reports. -/
theorem qs_pointCheck_sim {p : Program} {n : Nat} {here : Eff} {site : String} {line : Nat}
    {s : St} {P : St → Check.Info → St → Prop} (hB : CtlB p n) (hF : FrB p n) (hw : WInv p s)
    (hP : ∀ a, Ctl p s a → WInv p a → a.flow = s.flow → (FrLive s → FrLive a) → ∀ g,
      a.ctx.guards = [g] → TouchOK a g (guardIn a.ctx g a.flow) →
      QS (Check.chkBlock n g.body) (cutSt a g [] (guardIn a.ctx g a.flow)) (P a)) :
    QS (Check.pointCheck (Check.chkBlock n) here site line) s fun _ s' =>
      EdgeSim p P s (here.aborts.map (·.1)) s' :=
  qs_pointCheck_of hw.ownW (fr_edgeCheck _ (fr_chkBlock n) _ _ _) (qs_edgeCheck_sim hB hF hw hP)

/-! ## The simulation of the guard's run at the cut state, and the crossing record -/

/-- What the simulation of `g`'s run from the cut state of an edge check's state `a` (W₂ context
`Γ`, mask `mk` at the abort point) gives: for each entry of the guard (`GInst`) and the point's
context cut to the install's (`A`, bounded as `CutOK` says), check₂'s run `og` on `A` with the
guard's locals given back, its `Post` and the invariant at the cut state. -/
def CutP (p : Program) (C : W2.Cert) (Γ : W2.Ctx) (mk : List Bool) (a : St) (gi : Check.Info)
    (s2 : St) : Prop :=
  ∀ g, a.ctx.guards = [g] → ∀ s0 s1 Γ0 cm0 mk0 H, GInst p C g a Γ mk s0 s1 Γ0 cm0 mk0 H →
    ∀ Γ1 A, Γ = Γ1 ++ A → A.length = Γ0.length → CutOK A g.body →
      KW.Soundness.Ctx.GLe p A (Γ0.hold H) ∧
      ∃ og, W2.chk p C (W2.Ctx.restore A Γ0).prune g.body = some og ∧
        Post p C (cutSt a g [] (guardIn a.ctx g a.flow)) (W2.Ctx.restore A Γ0).prune cm0 mk0 og gi s2 ∧
        Inv p C (cutSt a g [] (guardIn a.ctx g a.flow)) (W2.Ctx.restore A Γ0).prune cm0 mk0

/-- The guard in force's block simulates from the cut state of every state an edge check at an
abort point reaches (the point's invariant `Inv`, its mask closure, `ImmCtx` in a clause body, the
guard's block below the fuel), proved from `SimB` in `Refine/GuardRun.lean` (`cutB_of`). -/
def CutB (p : Program) (C : W2.Cert) (n : Nat) : Prop :=
  ∀ s Γ cm mk, Inv p C s Γ cm mk → MaskCl Γ mk → (s.ctx.clause ≠ none → ImmCtx Γ) →
    (∀ g ∈ s.ctx.guards, 3 * wd g.body + 1 < n) →
    ∀ a, Ctl p s a → WInv p a → a.flow = s.flow → (FrLive s → FrLive a) → ∀ g, a.ctx.guards = [g] →
      TouchOK a g (guardIn a.ctx g a.flow) →
      QS (Check.chkBlock n g.body) (cutSt a g [] (guardIn a.ctx g a.flow)) (CutP p C Γ mk a)

/-- The guard in force at a state of the guarded code: the one `GStack` names. -/
theorem guards_one {p : Program} {s : St} {g : GuardFrame} (hw : WInv p s) (hg : g ∈ s.ctx.guards) :
    s.ctx.guards = [g] := by
  rcases hw.stack with h0 | ⟨g', _, h1, _⟩
  · rw [h0] at hg; cases hg
  · rw [h1, List.mem_singleton] at hg; subst hg; exact h1

/-- A guard block's value weir accepts (`GuardTy`) is `()` or `!` in check₂. -/
theorem guardTy_w2 {gi : Check.Info} {t : Ty} (hg : GuardTy gi) (ht : gi.ty = CTy.of t) :
    t = .unit ∨ t = .never := by
  have h := hg.1
  rw [ht] at h
  cases t <;> first | exact .inl rfl | exact .inr rfl | (simp [CTy.of] at h; done) | (revert h; decide)

/-- A guard block's run that weir accepts (`GuardTy`) has no abort point in check₂ (`Post.eff`). -/
theorem guardTy_arr {p : Program} {C : W2.Cert} {s s2 : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    {o : W2.Out} {gi : Check.Info} (hg : GuardTy gi) (hp : Post p C s Γ cm mk o gi s2) : o.arr = [] := by
  cases h : o.arr with
  | nil => rfl
  | cons r _ =>
    obtain ⟨t, _, ht⟩ := hp.eff r (by simp [h])
    have : gi.eff.aborts = [] := by simpa using hg.2
    rw [this] at ht; simp at ht

/-- A context with no owned must-destroy entry owes nothing down to any capability. -/
theorem abortFreeTo_of_free {p : Program} : ∀ {Γ : W2.Ctx} (n : String),
    W2.Ctx.abortFree p Γ = true → W2.Ctx.abortFreeTo p Γ n = true
  | [], _, _ => rfl
  | (y, e) :: Γ, n, h => by
    rw [W2.Ctx.abortFree_cons, Bool.and_eq_true] at h
    simp only [W2.Ctx.abortFreeTo]
    split
    · rfl
    · rw [h.1, abortFreeTo_of_free n h.2]; rfl

/-- The crossing record of an abort point's edge check: for each entry of the guard in force above
`t` at the point, `CrossRec` of the record at `t`, from the run's simulation (`CutP`), R-Edge at
`t` and `cross_corr_md`. -/
theorem crossAb_edge {p : Program} {C : W2.Cert} {s s' : St} {Γ : W2.Ctx} {mk : List Bool}
    {ts : List Int} {t : Int} {c : String} (hw : WInv p s) (hlive : s.flow.dead = false)
    (he : EdgeSim p (CutP p C Γ mk) s ts s') (ht : t ∈ ts) (htw : t ∈ s.ctx.withs) :
    CrossAb p C s Γ mk s' t c Γ := by
  intro g hg hlt s0 s1 Γ0 cm0 mk0 H hgi Γ1 A hL hA hcut
  have hnG : ¬ GuardsLe s t := fun h => by have := h g hg; omega
  obtain ⟨F, hF, a, gi, s2, st, hca, hwa, hfa, hPa, hk, hle, hcl, hliv, hrd, hdd⟩ :=
    he.crs hlive t ht htw hnG
  have hgs : s.ctx.guards = [g] := guards_one hw hg
  have hgsa : a.ctx.guards = [g] := hca.guards.trans hgs
  have hgia := hgi.ctl hca (KW.Soundness.Ctx.GLe.refl _)
  obtain ⟨-, og, hog, hpo, hic⟩ := hPa g hgsa s0 s1 Γ0 cm0 mk0 H hgia Γ1 A hL hA hcut
  refine ⟨F, hF, og, hog, fun hn => ?_⟩
  have hst : st.dead = false := by rw [hk.2.2.1]; exact (hpo.ok hn).2.1
  obtain ⟨hdF, hF1, hF2, hF3⟩ := hliv hst
  refine ⟨hdF, ?_⟩
  have hb : binds a.ctx = binds s.ctx := by unfold KW.Refine.binds; rw [hca.scopes]
  have hrep : ∀ id ∈ locIds (binds a.ctx), t < lvlOf a id → s2.flow.get id = true →
      Check.mustDestroy p (a.ctx.locals.getD id default).ty = false := by
    intro id hid h1 h2
    rw [hb] at hid
    have hsz := hw.bindSz id hid
    rw [LocExt.getD hca.locals hsz]
    exact hrd id hid (by rw [← LocExt.lvl hca.locals hsz]; exact h1) h2
  have hc := cross_corr_md hgia hic hog hpo hn hk hrep
  -- the record's holders link above `t` only to locals dead on it (`CrsRec`'s last clause)
  have hb0 : ∀ id ∈ locIds (binds s0.ctx), id ∈ locIds (binds s.ctx) := fun id h => by
    have e1 : binds s1.ctx = binds s0.ctx := by unfold KW.Refine.binds; rw [hgi.ctl1.scopes]
    rw [← hb, GuardAt.binds_split hgia.at_, locIds_append, e1]
    exact List.mem_append_right _ h
  have hsz0 : ∀ id ∈ locIds (binds s0.ctx), id < (restSt a s2).ctx.locals.size := fun id h =>
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (hw.bindSz id (hb0 id h)) hca.locals.1) hpo.ctl.locals.1
  have hdl : RecDeadL p (restSt a s2) F t (binds s0.ctx) og.ctx (nuOf (binds s0.ctx) og.ctx) :=
    recDeadL_edge hc hgia.inv0.noself fun id hid hlv j hj ho hlt hk' =>
      ⟨hsz0 j hj, hdd hst id (hb0 id hid) hlv j (hb0 j hj) ho hlt hk'⟩
  have hcF := (CorrN.abort_mono (s := restSt a s2) hF1 ⟨hF2, hF3⟩ hc).X_mono
    (X' := DeadHR p (restSt a s2) F (binds s0.ctx)) fun _ hd =>
      DeadHR.keep hd (fun k _ j hj => hF3 k j hj)
        fun j _ hj => Bool.eq_false_iff.mpr fun ht => (by rw [hF1 j ht] at hj; cases hj)
  have hh : HdrEq (restSt a s2).ctx s'.ctx :=
    HdrEq.trans (HdrEq.symm (HdrEq.trans hca.hdr (HdrEq.trans
      (⟨rfl, rfl, rfl, rfl⟩ : HdrEq a.ctx (cutSt a g [] (guardIn a.ctx g a.flow)).ctx) hpo.ctl.hdr)))
      he.ctl.hdr
  exact RecRel.of_corrR ((CorrN.ext (s := restSt a s2) ⟨hle.1, hle.2⟩ (he.ctl.clause.trans hcl.symm)
    (he.ctl.frame.trans (hca.frame.symm.trans hpo.ctl.frame.symm)) hcF hh).X_mono fun _ hd =>
      hd.of_get (LocExt.same ⟨hle.1, hle.2⟩) (fun j _ hj => by
        have e : binds s'.ctx = binds (restSt a s2).ctx := by
          unfold KW.Refine.binds; simp only [restSt]; rw [he.ctl.scopes, hca.scopes]
        rwa [e]))
    (hdl.ext ⟨hle.1, hle.2⟩ hsz0)

/-- R-Edge after the guard in force at an abort point's edge check: check₂'s run of the guard on
the point's context exists (`CutP`), has no abort point and a value `()` or `!` (weir's
`guardBlockCheck` on its run, `GuardTy`), and where it completes owns nothing that must be
destroyed above `t` (R-Edge where the path ends what the run left, `EdgeSim.run`), so it owes
nothing down to a capability at `t` (`corr_gle_abortFreeTo`; a clause's `self`, below every local,
through `capLow`). -/
theorem crossOk_edge {p : Program} {C : W2.Cert} {s s' : St} {Γ : W2.Ctx} {mk : List Bool}
    {ts : List Int} {t : Int} {c : String} (hw : WInv p s) (hlive : s.flow.dead = false)
    (he : EdgeSim p (CutP p C Γ mk) s ts s') (ht : t ∈ ts) :
    CrossOk p C s Γ mk t c Γ := by
  intro g hg hlt s0 s1 Γ0 cm0 mk0 H hgi Γ1 A hL hA hcut
  have hnG : ¬ GuardsLe s t := fun h => by have := h g hg; omega
  obtain ⟨a, gi, s2, hca, -, -, hPa, hty, hrun⟩ := he.run hlive t ht hnG
  have hgs : s.ctx.guards = [g] := guards_one hw hg
  have hgsa : a.ctx.guards = [g] := hca.guards.trans hgs
  have hgia := hgi.ctl hca (KW.Soundness.Ctx.GLe.refl _)
  obtain ⟨-, og, hog, hpo, hic⟩ := hPa g hgsa s0 s1 Γ0 cm0 mk0 H hgia Γ1 A hL hA hcut
  have hb1 : binds s1.ctx = binds s0.ctx := by unfold KW.Refine.binds; rw [hgi.ctl1.scopes]
  have hb : binds (cutSt a g [] (guardIn a.ctx g a.flow)).ctx = binds s0.ctx := by
    rw [hgia.at_.binds [] (guardIn a.ctx g a.flow), hb1]
  have hcl0 : (cutSt a g [] (guardIn a.ctx g a.flow)).ctx.clause = s0.ctx.clause :=
    hgia.at_.clause.trans hgi.ctl1.clause
  -- the levels of the install's locals, from the install to the run's end
  have hlv2 : ∀ id ∈ locIds (binds s0.ctx), lvlOf s2 id = lvlOf s0 id := fun id hid => by
    have hsz0 : id < s0.ctx.locals.size := hgi.inv0.winv.bindSz id hid
    exact LocExt.lvl ((hgi.ctl1.locals.trans hgi.at_.locals).trans
      (hca.locals.trans ⟨hpo.ctl.locals.1, hpo.ctl.locals.2⟩)) hsz0
  have hmd : og.ty ≠ .never → ∀ id ∈ mdOwnIds p (binds s0.ctx) og.ctx mk0, lvlOf s0 id ≤ t := by
    intro hn id hid
    obtain ⟨hcorr, -⟩ := hpo.ok hn
    rw [← hb] at hid
    obtain ⟨hown, T, hT, hmd⟩ := corr_mdOwn hcorr.nil hid
    rw [hb] at hid
    have hid0 : id ∈ locIds (binds s0.ctx) := mdOwnIds_locIds hid
    have hsz0 : id < s0.ctx.locals.size := hgi.inv0.winv.bindSz id hid0
    have hlv : lvlOf s id = lvlOf s0 id := LocExt.lvl (hgi.ctl1.locals.trans hgi.at_.locals) hsz0
    have hids : id ∈ locIds (binds s.ctx) := by
      rw [GuardAt.binds_split hgi.at_, locIds_append, hb1]
      exact List.mem_append_right _ hid0
    refine Int.not_lt.mp fun hlt' => ?_
    have hsz : id < s.ctx.locals.size := hw.bindSz id hids
    have h1 := hrun id hids (by rw [hlv]; exact hlt') hown
    have e : s2.ctx.locals.getD id default = s.ctx.locals.getD id default :=
      LocExt.getD (hca.locals.trans ⟨hpo.ctl.locals.1, hpo.ctl.locals.2⟩) hsz
    have hmdT : Check.mustDestroy p (s.ctx.locals.getD id default).ty = true := by
      rw [← e, (LocOK.getD hT).1, ← md_of p T hT.choose_spec.2.2.2]; exact hmd
    rw [hmdT] at h1; cases h1
  refine ⟨og, hog, guardTy_arr hty hpo, ?_, fun hn => ⟨fun hname => ?_, hmd hn⟩⟩
  · by_cases hn : og.ty = .never
    · exact .inr hn
    · exact guardTy_w2 hty (hpo.ok hn).2.2.1
  obtain ⟨hcorr, -⟩ := hpo.ok hn
  have hcorr' : Corr p s2 s2.flow (Guarded s2) cm0 (binds s0.ctx) og.ctx mk0 := by
    rw [← hb]; exact hcorr.nil
  have hlow : ∀ id ∈ mdOwnIds p (binds s0.ctx) og.ctx mk0, lvlOf s2 id ≤ t := fun id hid => by
    rw [hlv2 id (mdOwnIds_locIds hid)]; exact hmd hn id hid
  rcases hname with ⟨ci, hci, hcl⟩ | ⟨rfl, cl, hcl, rfl⟩
  · exact (corr_gle_abortFreeTo hcorr' (.inl ⟨ci, hci, hcl⟩) hgi.inv0.decl.fieldsMd
      (KW.Soundness.Ctx.GLe.refl _) hlow).2
  -- an abort to `self`: its level is no `with` of this unit (`Inv.selfOut`), below every local
  refine abortFreeTo_of_free _ (corr_gle_abortFree hcorr' hgi.inv0.decl.fieldsMd (KW.Soundness.Ctx.GLe.refl _)
    fun id hid => ?_)
  have h1 := hmd hn id hid
  have h2 := hgi.inv0.capLow "self" _ (.inr ⟨rfl, cl, hcl, rfl⟩) (hgi.inv0.selfOut cl hcl) id
    (mdOwnIds_locIds hid)
  omega

/-- Two names binding the same local, in bindings whose locals are distinct, are one. -/
theorem loc_name_uniq {id : Nat} {x y : String} : ∀ {bs : List (String × Check.Binding)},
    (locIds bs).Nodup → (x, .loc id) ∈ bs → (y, .loc id) ∈ bs → x = y
  | [], _, hx, _ => nomatch hx
  | (z, b) :: bs, hnd, hx, hy => by
    rcases List.mem_cons.mp hx with ex | hx' <;> rcases List.mem_cons.mp hy with ey | hy'
    · cases ex; cases ey; rfl
    · cases ex; simp only [locIds, List.nodup_cons] at hnd; exact absurd (locIds_of_mem hy') hnd.1
    · cases ey; simp only [locIds, List.nodup_cons] at hnd; exact absurd (locIds_of_mem hx') hnd.1
    · have hnd' : (locIds bs).Nodup := by
        cases b with
        | loc j => simp only [locIds, List.nodup_cons] at hnd; exact hnd.2
        | cap _ => simpa only [locIds] using hnd
      exact loc_name_uniq hnd' hx' hy'

/-- A local the guarded code's own bindings bind is a block local of its guarded code. -/
theorem innerIds_of_locIds {c : Check.Ctx} {g : GuardFrame} {id : Nat}
    (h : id ∈ locIds ((c.scopes.take (c.scopes.length - g.depth)).flatMap List.reverse)) :
    id ∈ innerIds c g := by
  obtain ⟨x, hx⟩ := mem_locIds h
  simp only [List.mem_flatMap, List.mem_reverse] at hx
  obtain ⟨sc, hsc, hx⟩ := hx
  simp only [innerIds, List.mem_flatMap, List.mem_filterMap]
  exact ⟨sc, hsc, (x, .loc id), hx, rfl⟩

/-- `mdHere` lists only the local its binding binds. -/
theorem mdHere_mem {p : Program} {x : String} {b : Check.Binding} {e : W2.Entry} {m : Bool}
    {id : Nat} (h : id ∈ mdHere p (x, b) e m) : b = .loc id := by
  cases b with
  | cap _ => simp [mdHere] at h
  | loc j =>
    cases e with
    | loc T o =>
      simp only [mdHere] at h
      split at h
      · simp only [List.mem_singleton] at h; subst h; rfl
      · cases h
    | _ => simp [mdHere] at h

/-- A local an unmasked entry of `Γ1 ++ A` owns and must destroy, `Γ1` paired with `bs1` entry by
entry (no `self` in it), is one `bs1` binds or one an entry of `A` owns, related to `bs0`. -/
theorem mdOwn_split {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {bs0 : List (String × Check.Binding)} {A : W2.Ctx} {mkA : List Bool} {id : Nat}
    (bs1 : List (String × Check.Binding)) :
    ∀ {cm : Int} {Γ1 : W2.Ctx} {mk1 : List Bool},
      CorrN p s f G X ν cm (bs1 ++ bs0) (Γ1 ++ A) (mk1 ++ mkA) → Γ1.length = bs1.length →
      mk1.length = bs1.length → (∀ e ∈ Γ1, e.1 ≠ "self") →
      id ∈ mdOwnIds p (bs1 ++ bs0) (Γ1 ++ A) (mk1 ++ mkA) →
      id ∈ locIds bs1 ∨ ∃ cmb, CorrN p s f G X ν cmb bs0 A mkA ∧ id ∈ mdOwnIds p bs0 A mkA := by
  induction bs1 with
  | nil =>
    intro cm Γ1 mk1 h hl hm _ hid
    match Γ1, mk1, hl, hm with
    | [], [], _, _ => exact .inr ⟨cm, h, hid⟩
  | cons b bs1 ih =>
    intro cm Γ1 mk1 h hl hm hns hid
    cases Γ1 with
    | nil => simp at hl
    | cons e Γ1 =>
    cases mk1 with
    | nil => simp at hm
    | cons m mk1 =>
    have hl' : Γ1.length = bs1.length := by simpa using hl
    have hm' : mk1.length = bs1.length := by simpa using hm
    have hns' : ∀ e ∈ Γ1, e.1 ≠ "self" := fun e he => hns e (List.mem_cons_of_mem _ he)
    have tl : ∀ {cm'}, CorrN p s f G X ν cm' (bs1 ++ bs0) (Γ1 ++ A) (mk1 ++ mkA) →
        id ∈ mdOwnIds p (bs1 ++ bs0) (Γ1 ++ A) (mk1 ++ mkA) →
        id ∈ locIds (b :: bs1) ∨ ∃ cmb, CorrN p s f G X ν cmb bs0 A mkA ∧ id ∈ mdOwnIds p bs0 A mkA :=
      fun hr hi => (ih hr hl' hm' hns' hi).imp_left fun h' => by
        obtain ⟨y, bb⟩ := b
        cases bb with
        | loc j => exact List.mem_cons_of_mem _ h'
        | cap _ => simpa only [locIds] using h'
    simp only [List.cons_append] at h hid
    cases h with
    | loc _ _ _ _ _ hr | masked _ _ hr | held _ _ _ hr | ref _ _ _ _ hr | cap _ _ _ hr
    | inst _ _ _ _ _ _ hr =>
      rw [mdOwnIds_cons_ne (by simp)] at hid
      rcases List.mem_append.mp hid with hid | hid
      · cases mdHere_mem hid <;> exact .inl List.mem_cons_self
      · exact tl hr hid
    | self _ _ _ | selfS _ _ _ _ => exact absurd rfl (hns _ List.mem_cons_self)

/-- A local an unmasked entry of `A` owns and must destroy, `A` a refinement of a context the
guarded code started in (`Γ0.hold H`), is no guarded one, bound by a name `H` does not hold. -/
theorem corr_mdOwn_unheld {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {H : List String} :
    ∀ {cm : Int} {bs : List (String × Check.Binding)} {A : W2.Ctx} {mk : List Bool},
    CorrN p s f G X ν cm bs A mk → ∀ {Γ0 : W2.Ctx}, KW.Soundness.Ctx.GLe p A (Γ0.hold H) →
    ∀ {id : Nat}, id ∈ mdOwnIds p bs A mk → ¬ G id ∧ ∃ x, (x, .loc id) ∈ bs ∧ x ∉ H := by
  intro cm bs A mk h
  induction h with
  | nil => intro _ _ id hid; simp [mdOwnIds] at hid
  | @loc cm x j T o bs A mk hl hlv ho hg hcp hr ih =>
    intro Γ0 hA id hid
    cases Γ0 with
    | nil => exact absurd hA (by simp [W2.Ctx.hold, KW.Soundness.Ctx.GLe])
    | cons e0 Γ0 =>
    obtain ⟨y, e0⟩ := e0
    have hA : KW.Soundness.Ctx.GLe p ((x, .loc T o) :: A)
        ((y, if H.contains y then e0.hold else e0) :: W2.Ctx.hold Γ0 H) := hA
    obtain ⟨rfl, he, hA'⟩ := hA
    rw [mdOwnIds_cons_ne (by simp)] at hid
    rcases List.mem_append.mp hid with hid | hid
    · simp only [mdHere] at hid
      split at hid
      · rename_i hc
        simp only [List.mem_singleton] at hid; subst hid
        refine ⟨hg, x, List.mem_cons_self, fun hx => ?_⟩
        rw [ite_eq_left (List.contains_iff_mem.mpr hx)] at he
        cases e0 with
        | loc u o' =>
          cases o' with
          | true => simp [W2.Entry.hold, KW.Soundness.Entry.GLe] at he
          | false =>
            have := he.2 hc.2.2 hc.1
            cases this
        | _ => simp [W2.Entry.hold, KW.Soundness.Entry.GLe] at he
      · cases hid
    · obtain ⟨h1, z, hz, hzH⟩ := ih hA' hid
      exact ⟨h1, z, List.mem_cons_of_mem _ hz, hzH⟩
  | masked _ _ _ ih | held _ _ _ _ ih | ref _ _ _ _ _ ih | cap _ _ _ _ ih | inst _ _ _ _ _ _ _ ih =>
    intro Γ0 hA id hid
    cases Γ0 with
    | nil => exact absurd hA (by simp [W2.Ctx.hold, KW.Soundness.Ctx.GLe])
    | cons e0 Γ0 =>
    obtain ⟨y, e0⟩ := e0
    obtain ⟨-, -, hA'⟩ := hA
    rw [mdOwnIds_cons_ne (by simp)] at hid
    rcases List.mem_append.mp hid with hid | hid
    · first
        | (cases mdHere_mem hid; done)
        | (simp [mdHere] at hid)
    · obtain ⟨h1, z, hz, hzH⟩ := ih hA' hid
      exact ⟨h1, z, List.mem_cons_of_mem _ hz, hzH⟩
  | self _ _ _ ih | selfS _ _ _ _ ih =>
    intro Γ0 hA id hid
    cases Γ0 with
    | nil => exact absurd hA (by simp [W2.Ctx.hold, KW.Soundness.Ctx.GLe])
    | cons e0 Γ0 =>
    obtain ⟨y, e0⟩ := e0
    obtain ⟨-, -, hA'⟩ := hA
    first | rw [mdOwnIds_other] at hid | rw [mdOwnIds_selfS] at hid
    exact ih hA' hid

/-- Inside the guarded code of the guard in force `g`, every local the point's W₂ context owns
and must destroy, unmasked, is a block local of the guarded code or one `g` neither names nor
consumes: a local `g` names that the install's context owned is held (`GInst.names`), one it did
not own is owned by no refinement of it (`Entry.GLe`), and `Corr` relates no consumed local to an
owning entry. -/
theorem mdOwn_uncrossed {p : Program} {C : W2.Cert} {s : St} {f : Flow} {cm : Int} {Γ : W2.Ctx}
    {mk : List Bool} {g : GuardFrame} {s0 s1 : St} {Γ0 : W2.Ctx} {cm0 : Int} {mk0 : List Bool}
    {H : List String} (t : Int) (hc : Corr p s f (Guarded s) cm (binds s.ctx) Γ mk)
    (hnd : (locIds (binds s.ctx)).Nodup) (hgi : GInst p C g s Γ mk s0 s1 Γ0 cm0 mk0 H)
    (hgs : s.ctx.guards = [g]) :
    ∀ id ∈ mdOwnIds p (binds s.ctx) Γ mk, ¬ Crossed s.ctx t id ∨ id ∈ innerIds s.ctx g := by
  intro id hid
  by_cases hin : id ∈ innerIds s.ctx g
  · exact .inr hin
  refine .inl ?_
  obtain ⟨Γ1, A, mk1, rfl, rfl, hl1, hm1, hns, hA⟩ := hgi.split
  have hbs := GuardAt.binds_split hgi.at_
  rw [hbs] at hc hid hnd
  rcases mdOwn_split _ hc hl1 (hm1.trans hl1) hns hid with hi1 | ⟨_, hcA, hidA⟩
  · exact absurd (innerIds_of_locIds hi1) hin
  obtain ⟨hng, x, hx, hxH⟩ := corr_mdOwn_unheld hcA hA hidA
  rintro ⟨g', hg', -, hcr⟩
  have hgg : g' = g := by rw [hgs, List.mem_singleton] at hg'; exact hg'
  rw [hgg] at hcr
  rcases hcr with hcons | hinn | ⟨y, hy, hfy⟩
  · exact hng ⟨g, by rw [hgs]; exact List.mem_singleton_self _, hcons⟩
  · exact hin hinn
  · have hsb : siteBinds s.ctx g = binds s1.ctx := by
      unfold siteBinds KW.Refine.binds; rw [hgi.at_.scopes]
    rw [hsb] at hfy
    obtain ⟨⟨z, b⟩, hzm, hzeq⟩ := Option.map_eq_some_iff.mp hfy
    dsimp only at hzeq; subst hzeq
    have hzy : z = y := by simpa using List.find?_some hzm
    have hnd1 : (locIds (binds s1.ctx)).Nodup := by
      rw [locIds_append] at hnd; exact (List.nodup_append.mp hnd).2.1
    have hxz := loc_name_uniq hnd1 hx (List.mem_of_find?_eq_some hzm)
    exact hxH (hgi.names x (by rw [hxz, hzy]; exact hy))

/-- R-Edge at an abort point's edge check, as check₂'s context there reads it: every local an
unmasked entry of the point's context owns and must destroy sits at or below each level checked
(`EdgeSim.rep`, through `mdOwn_uncrossed` where the guard in force sits above the level). -/
theorem edgeSim_mdOwn {p : Program} {C : W2.Cert} {s s' : St} {Γ : W2.Ctx} {cm : Int}
    {mk : List Bool} {ts : List Int} {P : St → Check.Info → St → Prop} (hw : WInv p s)
    (hlive : s.flow.dead = false) (he : EdgeSim p P s ts s')
    (hc : Corr p s s.flow (Guarded s) cm (binds s.ctx) Γ mk) (hnd : (locIds (binds s.ctx)).Nodup)
    (hgi : ∀ g ∈ s.ctx.guards, ∃ s0 s1 Γ0 cm0 mk0 H, GInst p C g s Γ mk s0 s1 Γ0 cm0 mk0 H) :
    ∀ t ∈ ts, ∀ id ∈ mdOwnIds p (binds s.ctx) Γ mk, lvlOf s id ≤ t := by
  intro t ht id hid
  refine Int.not_lt.mp fun hlt => ?_
  obtain ⟨hown, T, hT, hmd⟩ := corr_mdOwn hc hid
  have hids : id ∈ locIds (binds s.ctx) := mdOwnIds_locIds hid
  have hprem : id ∈ s.ctx.pending ∨ ¬ Crossed s.ctx t id ∨
      ∃ g ∈ s.ctx.guards, id ∈ innerIds s.ctx g := by
    by_cases hG : GuardsLe s t
    · exact .inr (.inl fun ⟨g, hg, hlt', _⟩ => absurd (hG g hg) (Int.not_le.mpr hlt'))
    · rcases hw.stack with hgs | ⟨g, _, hgs, -⟩
      · exact absurd (show GuardsLe s t from fun g hg => by rw [hgs] at hg; cases hg) hG
      · have hgm : g ∈ s.ctx.guards := by rw [hgs]; exact List.mem_singleton_self _
        obtain ⟨s0, s1, Γ0, cm0, mk0, H, hgi⟩ := hgi g hgm
        rcases mdOwn_uncrossed t hc hnd hgi hgs id hid with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨g, hgm, h⟩)
  have h1 := he.rep hlive t ht id (.inl hids) hlt hown hprem
  have hmdT : Check.mustDestroy p (s.ctx.locals.getD id default).ty = true := by
    rw [(LocOK.getD hT).1, ← md_of p T hT.choose_spec.2.2.2]; exact hmd
  rw [hmdT] at h1; cases h1

end KW.Refine
