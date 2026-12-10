/-
The simulation statements of `abort(v)` and `x on_abort { g }` (`simK_abort`, `simK_onAbort`).
-/
module

public import KW.Refine.SimGuardCtl
public import KW.Refine.SimGuardW2
public import KW.Refine.SimCallRel
public import KW.Refine.Stale

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy Eff)

/-! ## An abort point's edge check across the guard in force -/

/-- `EdgeSim` with a run predicate that gives another gives `EdgeSim` with that one. -/
theorem EdgeSim.mono {p : Program} {P Q : St → Check.Info → St → Prop} {s s' : St} {ts : List Int}
    (he : EdgeSim p P s ts s') (hPQ : ∀ a gi s2, P a gi s2 → Q a gi s2) : EdgeSim p Q s ts s' :=
  ⟨he.ctl, he.winv, he.keep, he.flow, he.rep, he.rcd, fun hd t ht htw hG => by
    obtain ⟨F, hF, a, gi, s2, st, h1, h2, h3, h4, h5, h6, h7, h8⟩ := he.crs hd t ht htw hG
    exact ⟨F, hF, a, gi, s2, st, h1, h2, h3, hPQ a gi s2 h4, h5, h6, h7, h8⟩,
    fun hd t ht hG => by
    obtain ⟨a, gi, s2, h1, h2, h3, h4, h5⟩ := he.run hd t ht hG
    exact ⟨a, gi, s2, h1, h2, h3, hPQ a gi s2 h4, h5⟩, he.fr⟩

/-- `EdgeSim` whose run predicate holds under `L` gives the one `crossAb_edge` reads, where `L`
holds. -/
theorem EdgeSim.live {p : Program} {P : St → Check.Info → St → Prop} {s s' : St} {ts : List Int}
    {L : Prop} (he : EdgeSim p (fun a gi s2 => L → P a gi s2) s ts s') (hL : L) :
    EdgeSim p P s ts s' :=
  he.mono fun _ _ _ h => h hL

/-- The run hypothesis of `qs_pointCheck_sim` at an abort point `s2` reached from `s` with
pending operands pushed (`call_LR`, each new one a pending local): under `L` (the point's context
`Γ'` realised on a live flow), the guard in force's run from the cut state is simulated (`CutB` at
the point's `Inv`, `call_inv_step`; decision 817). -/
theorem pt_cut_lr {p : Program} {C : W2.Cert} {n : Nat} {s s2 : St} {Γ Γ' : W2.Ctx} {cm : Int}
    {mk : List Bool} {L : Prop} (hcB : CutB p C n) (hi : Inv p C s Γ cm mk) (hc : call_LR p s s2)
    (hpk : ∀ id ∈ s2.ctx.pending, id ∉ s.ctx.pending →
      ∃ l, s2.ctx.locals[id]? = some l ∧ l.kind = .pending)
    (hw : WInv p s2) (hgle : KW.Soundness.Ctx.GLe p Γ' Γ)
    (hf : ∀ g ∈ s.ctx.guards, 3 * wd g.body + 1 < n)
    (hcorr : L → Corr p s2 s2.flow (Guarded s2) cm (binds s.ctx) Γ' mk ∧ s2.flow.dead = false)
    (hfs : FrLive s → FrLive s2) (hmc : MaskCl Γ' mk)
    (himm : s.ctx.guards ≠ [] → s.ctx.clause ≠ none → ImmCtx Γ') :
    ∀ a, Ctl p s2 a → WInv p a → a.flow = s2.flow → (FrLive s2 → FrLive a) → ∀ g,
      a.ctx.guards = [g] → TouchOK a g (guardIn a.ctx g a.flow) →
      QS (Check.chkBlock n g.body) (cutSt a g [] (guardIn a.ctx g a.flow))
        (fun gi s' => L → CutP p C Γ' mk a gi s') := by
  intro a hca hwa hfa hfl g hg htk
  by_cases hL : L
  · have hpk' : ∀ id ∈ s2.ctx.pending, ∃ l, s2.ctx.locals[id]? = some l ∧ l.kind = .pending := by
      intro id hid
      by_cases h0 : id ∈ s.ctx.pending
      · obtain ⟨l, hl, hk⟩ := hi.pendK id h0
        exact ⟨l, hc.locals.same id l hl, hk⟩
      · exact hpk id hid h0
    have hi2 := call_inv_step hi hc hw (hcorr hL).1 (hcorr hL).2 hgle hpk' hfs
    -- a guard is in force at the point, so (`GImm`) in a clause body its context borrows no local
    have hgn : s.ctx.guards ≠ [] := fun h0 => by
      have : a.ctx.guards = s.ctx.guards := hca.guards.trans hc.guards
      rw [this, h0] at hg; cases hg
    exact qs_mono (hcB s2 Γ' cm mk hi2 hmc (fun hcl => himm hgn (by rwa [hc.clause] at hcl))
      (fun g' hg' => hf g' (by rw [← hc.guards]; exact hg'))
      a hca hwa hfa hfl g hg htk) fun _ _ h _ => h
  · exact fun _ h => absurd h hL

/-- `pt_cut_lr` at a point a checked part reached (`Ctl`: no pending operand pushed). -/
theorem pt_cut {p : Program} {C : W2.Cert} {n : Nat} {s s2 : St} {Γ Γ' : W2.Ctx} {cm : Int}
    {mk : List Bool} {L : Prop} (hcB : CutB p C n) (hi : Inv p C s Γ cm mk) (hc : Ctl p s s2)
    (hw : WInv p s2) (hgle : KW.Soundness.Ctx.GLe p Γ' Γ)
    (hf : ∀ g ∈ s.ctx.guards, 3 * wd g.body + 1 < n)
    (hcorr : L → Corr p s2 s2.flow (Guarded s2) cm (binds s.ctx) Γ' mk ∧ s2.flow.dead = false)
    (hfs : FrLive s → FrLive s2) (hmc : MaskCl Γ' mk)
    (himm : s.ctx.guards ≠ [] → s.ctx.clause ≠ none → ImmCtx Γ') :
    ∀ a, Ctl p s2 a → WInv p a → a.flow = s2.flow → (FrLive s2 → FrLive a) → ∀ g,
      a.ctx.guards = [g] → TouchOK a g (guardIn a.ctx g a.flow) →
      QS (Check.chkBlock n g.body) (cutSt a g [] (guardIn a.ctx g a.flow))
        (fun gi s' => L → CutP p C Γ' mk a gi s') :=
  pt_cut_lr hcB hi (call_LR.of_ctl hc) (fun _ h h0 => absurd (hc.pending ▸ h) h0) hw hgle hf hcorr hfs
    hmc himm

/-! ## Abort levels of a joined effect -/

theorem guard_addLevel_mem {xs : List (Int × Option Nat)} {l : Int} {o : Option Nat} {t : Int}
    (h : t ∈ xs.map (·.1)) : t ∈ (Check.addLevel xs l o).map (·.1) := by
  unfold Check.addLevel
  split
  · simp only [List.map_append, List.mem_append]; exact .inl h
  · rw [List.map_map]
    have : ((fun x : Int × Option Nat => x.1) ∘ fun x => if (x.1 == l) = true then (l, o) else x) =
        fun x => x.1 := by
      funext x; simp only [Function.comp]; split
      · rename_i hx; simp at hx; simp [hx]
      · rfl
    rw [this]; exact h
  · exact h

theorem guard_addLevel_self {xs : List (Int × Option Nat)} {l : Int} {o : Option Nat} :
    l ∈ (Check.addLevel xs l o).map (·.1) := by
  unfold Check.addLevel
  split
  · simp
  · rename_i a heq
    have hm := List.mem_of_find?_eq_some heq
    have hl := List.find?_some heq
    simp only [beq_iff_eq] at hl
    simp only [List.map_map, List.mem_map]
    exact ⟨(a, none), hm, by simp [hl]⟩
  · obtain ⟨x, heq⟩ : ∃ y, List.find? (fun x => x.fst == l) xs = some y := ⟨_, ‹List.find? _ xs = some _›⟩
    have hm := List.mem_of_find?_eq_some heq
    have hl := List.find?_some heq
    simp only [beq_iff_eq] at hl
    exact List.mem_map.2 ⟨x, hm, hl⟩

theorem guard_foldl_mem {ys : List (Int × Option Nat)} :
    ∀ {acc : List (Int × Option Nat)} {t : Int}, t ∈ acc.map (·.1) →
      t ∈ (ys.foldl (fun acc (x : Int × Option Nat) => Check.addLevel acc x.1 x.2) acc).map (·.1) := by
  induction ys with
  | nil => intro acc t h; exact h
  | cons y ys ih => intro acc t h; exact ih (guard_addLevel_mem h)

theorem guard_foldl_self :
    ∀ {ys acc : List (Int × Option Nat)} {t : Int}, t ∈ ys.map (·.1) →
      t ∈ (ys.foldl (fun acc (x : Int × Option Nat) => Check.addLevel acc x.1 x.2) acc).map (·.1)
  | [], _, _, h => by simp at h
  | y :: ys, acc, t, h => by
    simp only [List.map_cons, List.mem_cons] at h
    simp only [List.foldl_cons]
    rcases h with rfl | h
    · exact guard_foldl_mem guard_addLevel_self
    · exact guard_foldl_self h

theorem guard_join_left {e o : Eff} {t : Int} (h : t ∈ e.aborts.map (·.1)) :
    t ∈ (e.join o).aborts.map (·.1) := guard_foldl_mem h

theorem guard_join_right {e o : Eff} {t : Int} (h : t ∈ o.aborts.map (·.1)) :
    t ∈ (e.join o).aborts.map (·.1) := guard_foldl_self h

/-! ## Small facts -/

theorem guard_nameLv_self {s : St} {t : Int} (hns : ∀ b ∈ binds s.ctx, b.1 ≠ "self")
    (h : NameLv s "self" t) : ∃ cl, s.ctx.clause = some cl ∧ t = cl.base - 1 := by
  rcases h with ⟨ci, hci, _⟩ | ⟨_, h⟩
  · exfalso
    cases e : (binds s.ctx).find? (·.1 == "self") with
    | none => rw [e] at hci; cases hci
    | some b =>
      have hb := List.find?_some e
      exact hns b (List.mem_of_find?_eq_some e) (by simpa using hb)
  · exact h


/-- A held local is a bound one, owned if it must be destroyed. -/
theorem guard_held_own {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk)
    {id : Nat} (hid : id ∈ heldIds bs Γ mk) :
    id ∈ locIds bs ∧ ∃ t, LocOK s id t ∧ (W2.md p t = true → f.get id = true) := by
  induction h with
  | nil => simp [heldIds] at hid
  | loc _ _ _ _ _ _ ih | masked _ _ _ ih | ref _ _ _ _ _ ih =>
    simp only [heldIds] at hid
    obtain ⟨h1, h2⟩ := ih hid
    exact ⟨by simp [locIds, h1], h2⟩
  | @held _ y j t _ _ _ hl _ hf _ ih =>
    simp only [heldIds, List.mem_cons] at hid
    rcases hid with rfl | hid
    · exact ⟨by simp [locIds], t, hl, hf⟩
    · obtain ⟨h1, h2⟩ := ih hid
      exact ⟨by simp [locIds, h1], h2⟩
  | cap _ _ _ _ ih | inst _ _ _ _ _ _ _ ih =>
    simp only [heldIds] at hid
    obtain ⟨h1, h2⟩ := ih hid
    exact ⟨by simpa [locIds] using h1, h2⟩
  | self _ _ _ ih | selfS _ _ _ _ ih =>
    simp only [heldIds] at hid
    exact ih hid


/-! ## `abort(v)` -/

theorem guard_gen_same {α} {s1 s : St} {m : Check.M α} {P : α → St → Prop} (hs : Same s1 s)
    (h : ∀ sp, Same s1 sp → QS m sp P) : QS m s P := h s hs

/-- A `Post` of `v`, after steps that keep the context, for `!`. -/
theorem guard_post_after {p : Program} {s s1 sp s3 : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    {ov : W2.Out} {i i' : Check.Info} (hp : Post p C s Γ cm mk ov i s1) (hs : Same s1 sp)
    (hc : Ctl p sp s3) (hw : WInv p s3)
    (he : EffLe i.eff i'.eff) :
    Post p C s Γ cm mk ⟨.never, ov.ctx, ov.arr, []⟩ i' s3 := by
  have hc13 : Ctl p s1 s3 := (Ctl.of_same hs).trans hc
  refine ⟨hp.ctl.trans hc13, hw, fun h => absurd rfl h, fun r hr => ?_, fun r hr t ht hwt hG => ?_,
    hp.pend, hp.crossOk, hp.selfOk, fun r hr ci hci sg hsg => ?_, fun r hr t fs ht => ?_,
    hp.afT, fun r hr t ht hwt => (hp.abX r hr t ht hwt).ctl hc13⟩
  · obtain ⟨t, h1, h2⟩ := hp.eff r hr; exact ⟨t, h1, he.level h2⟩
  · obtain ⟨F, hF, hd, hcF⟩ := hp.ab r hr t ht hwt hG
    obtain ⟨F', hF', k⟩ := hc13.ab t F hF
    obtain ⟨hd', h1, h2⟩ := k hd
    exact ⟨F', hF', hd', (hcF.abort_mono h1 h2).ext hc13.locals hc13.clause hc13.frame
      (fun _ _ h => by unfold KW.Refine.binds at h ⊢; rwa [hc13.scopes]) hc13.hdr⟩
  · exact (hp.cause r hr ci hci sg hsg).mono (he _)
  · obtain ⟨h1, h2⟩ := hp.escEff r hr t fs ht; exact ⟨he.level h1, fun c hc => he t c (h2 c hc)⟩

/-- One more abort point. -/
theorem guard_post_snoc {p : Program} {s s3 : St} {Γ c : W2.Ctx} {cm : Int} {mk : List Bool}
    {arr : List W2.Arr} {i : Check.Info} (hp : Post p C s Γ cm mk ⟨.never, c, arr, []⟩ i s3) (r0 : W2.Arr)
    (h1 : ∃ t, NameLv s r0.cap t ∧ t ∈ i.eff.aborts.map (·.1))
    (h2 : ∀ t, ALv s r0.cap r0.ops t → t ∈ s.ctx.withs → GuardsLe s t → ∃ F, s3.aborted.lookup t = some F ∧
      F.dead = false ∧ RecRel p s3 F t cm (binds s.ctx) r0.ctx mk)
    (h3 : ∀ t, ALv s r0.cap r0.ops t → ∀ id ∈ s.ctx.pending, t < lvlOf s id →
      s.flow.get id = true → Check.mustDestroy p (s.ctx.locals.getD id default).ty = false)
    (h4 : ∀ t, ALv s r0.cap r0.ops t → CrossOk p C s Γ mk t r0.cap r0.ctx)
    (h5 : r0.cap = "self" → ∃ cl, s.ctx.clause = some cl ∧ cl.kind = .fallible ∧
      (r0.val = .never ∨ cl.withTy.hasErr = true ∨
        (cl.withTy.same (CTy.of r0.val) = true ∧ W4.tyW4 r0.val = true)))
    (h6 : ∀ ci, ((binds s.ctx).find? (·.1 == r0.cap)).map (·.2) = some (.cap ci) →
      ∀ sg, capSig (W2.Ctx.find Γ r0.cap) = some sg → CauseOps i.eff ci sg r0.ops)
    (h7 : ∀ t fs, EscLv s r0.cap r0.ops t fs →
      t ∈ i.eff.aborts.map (·.1) ∧ ∀ c ∈ fs, c ∈ i.eff.abortsWhy (· == t))
    (h8 : r0.cap ≠ "self" → ∀ t, ALv s r0.cap r0.ops t →
      ∀ id ∈ mdOwnIds p (binds s.ctx) r0.ctx mk, lvlOf s id ≤ t)
    (h9 : ∀ t, ALv s r0.cap r0.ops t → t ∈ s.ctx.withs → CrossAb p C s Γ mk s3 t r0.cap r0.ctx) :
    Post p C s Γ cm mk ⟨.never, c, arr ++ [r0], []⟩ i s3 := by
  refine ⟨hp.ctl, hp.winv, fun h => absurd rfl h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro r hr <;> simp only [List.mem_append, List.mem_singleton] at hr <;> rcases hr with hr | rfl
  · exact hp.eff r hr
  · exact h1
  · exact hp.ab r hr
  · exact h2
  · exact hp.pend r hr
  · exact h3
  · exact hp.crossOk r hr
  · exact h4
  · exact hp.selfOk r hr
  · exact h5
  · exact hp.cause r hr
  · exact h6
  · exact hp.escEff r hr
  · exact h7
  · exact hp.afT r hr
  · exact h8
  · exact hp.abX r hr
  · exact h9

theorem guard_cty_of_never {t : Ty} (h : CTy.of t = .never) : t = .never := by
  cases t <;> simp_all [CTy.of]

theorem guard_cty_of_w2 {t : Ty} (h : W4.tyW4 t = true) : CTy.of t ≠ .fresh ∧ (CTy.of t).hasErr = false :=
  ⟨by cases t <;> simp_all [W4.tyW4, W2.tyW2, CTy.of], CTy.of_hasErr t⟩

/-- `corr_ctx` for `Corr`: its dead-holder exemption reads only the locals (G2 (c)). -/
theorem Corr.ofCtx {p : Program} {s s' : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Check.Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (hl : s'.ctx.locals = s.ctx.locals) (hc : s'.ctx.clause = s.ctx.clause)
    (hf : s'.ctx.frame = s.ctx.frame) (h : Corr p s f G cm bs Γ mk)
    (hb : ∀ j < s.ctx.locals.size, j ∉ locIds (binds s.ctx) → j ∉ locIds (binds s'.ctx) := by
      first | exact fun _ _ h => h | simp_all)
    (hh : HdrEq s.ctx s'.ctx := by first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact HdrEq.refl _) :
    Corr p s' f G cm bs Γ mk :=
  CorrN.X_mono (X := DeadH p s f)
    (fun _ hd => DeadH.of_locals hd (fun j hj => ⟨by rw [hl]; exact hj, by rw [hl]⟩) hb)
    (corr_ctx hl hc hf h hh)

/-- `CorrX` with no block exemption (`Ex []`) is `Corr` (G2 (c)). -/
theorem Corr.ofExNil {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Check.Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrX p s f G (Ex [] s f) cm bs Γ mk) : Corr p s f G cm bs Γ mk :=
  CorrN.X_mono (fun _ hi => hi.elim (fun e => e.elim) id) h

set_option maxHeartbeats 16000000 in
theorem simK_abort {p : Program} {C : W2.Cert} {n : Nat} (hE : SimE p C n) (hcE : CtlE p n)
    (hcB : CtlB p n) (hcut : CutB p C n) (hFE : FrE p n) (hFB : FrB p n) :
    ∀ l v, 3 * wd (.abort l v) < n + 2 → SimAt p C (Check.chkKind (n + 1)) (.abort l v) (n + 1 + 1 - 3 * wd (.abort l v)) := by
  intro l v hd s Γ cm mk hw2 hsyn hai hvis hasg hgim hi hgh
  have hdv := guard_wd_abort hd
  have hm0 := hi.mute
  simp only [codeS1] at hw2
  simp only [synOK] at hsyn
  have hvis' : Vis Γ mk v := hvis.sub (fun x hx => by simpa [W2.fv] using hx)
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  split
  rotate_left
  · qs_bindc; exact qs_err hm0
  rename_i cl hcl
  split
  · qs_bindc; exact qs_err hm0
  rename_i hfk
  have hfall : cl.kind = .fallible := by simpa using hfk
  have hself := hi.self cl hcl hfall
  refine qs_bind' (fr_chkExpr' n v) (fun _ => by fr_tac)
    (qs_mono (qs_and (qs_and (hE v hdv s Γ cm mk hw2 hsyn (by simpa [W4.argsIn] using hai) hvis'
      (hasg.sub fun x hx => by simpa [asgs] using hx)
      (hgim.sub (fun h => by simpa [hasGuard] using h)
        (fun h => by simpa [bfree] using h)
        (fun h => by simpa [Check.takesPayload, Check.takesPayload.go] using h)) hi
      (hgh.mono (by gfuel)))
      (hcE v s (w2T hw2) hi.winv ⟨hsyn, hgh.nt⟩)) (hFE v s hw2 hi.winv ⟨hsyn, hgh.nt⟩))
      fun i s1 ⟨⟨⟨ov, hov, hpv, hav⟩, _, _, hk1, _⟩, hfr1⟩ hm1 hks => ?_)
  have hm1' : s1.mute = 0 := hm1.trans hm0
  -- the regions the abort's scopes own: S6 R5 only (`handedRegions_free`)
  have hprog : Check.usesMut s1.prog = false := by
    rw [hks.prog]; exact hi.winv.prog ▸ hi.winv.mutFree.prog
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; qs_noopc; intro _ _
  simp only [Check.handedRegions_free hprog, pure_bind, Bool.false_eq_true, ↓reduceIte]
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac) (qs_mono (qs_expectTy hm1')
    fun _ s2 ⟨hs2, hty⟩ _ _ => ?_)
  subst s2
  split
  rotate_left
  · exact absurd hfall (by simpa using ‹¬(cl.kind == Kind.fallible) = true›)
  qs_bindc; apply qs_modify; intro _ _
  -- R-HandOut with no allowance: a quiet `handedValue` changes nothing and lets the value reach
  -- only what `HandOK` names (decisions 2482, 3750)
  refine qs_bind' (fr_handedValue _ _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_handedValue_ok (s := { s1 with abortTys := s1.abortTys ++ [i.ty] }) hm1')
      fun _ s2 ⟨hs2, hho⟩ _ _ => ?_)
  subst hs2
  qs_bindc; qs_noopc; intro _ _
  qs_bindc; apply qs_modify; intro _ _
  refine guard_gen_same (s1 := s1) (same_triv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) fun sp hs => ?_
  have hc1 := hpv.ctl
  have hwp : WInv p sp := WInv.of_same hpv.winv hs
  have hcsp : Ctl p s sp := hc1.trans (Ctl.of_same hs)
  have hgleV := KW.Soundness.chk_gle v hov
  -- under a guard in force, a clause's code is `bfree` over an `ImmCtx` context (`GImm`'s clause
  -- conjunct): so is `v`'s outcome
  have hovI : s.ctx.guards ≠ [] → ImmCtxP ImmNode ov.ctx := fun hg =>
    have hgv := hgim.2.1 ⟨.inr hg, by rw [hcl]; simp⟩
    (hi.chkImm (P := ImmNode) hw2 (by simpa [bfree] using hgv.1) hgv.2 hi.corr.instIn hov).1
  have hovM := chk_maskCl hi.frag.frag v hw2 (CorrN.len hi.corr) hvis' hgim.1 hov
  have hfuel : ∀ g ∈ s.ctx.guards, 3 * wd g.body + 1 < n := fun g hg => by
    have := hgh.fuel g hg; simp only [wd] at this; omega
  -- the abort is to the clause's `self`, whose level is no `with` of this unit (`Inv.selfOut`):
  -- no record, but the guard in force's run is followed for R-Edge after it (`CrossOk`)
  refine qs_bind' (fr_pointCheck _ (fr_chkBlock n) _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_pointCheck_sim hcB hFB hwp
      (pt_cut (L := ov.ty ≠ .never) hcut hi hcsp hwp hgleV hfuel (fun h =>
        ⟨Corr.of_sameJ hs.sameJ (Corr.ofExNil (hpv.ok h).1), by rw [hs.flow]; exact (hpv.ok h).2.1⟩)
        (fun h => FrLive.same hs (hfr1 h)) hovM.1 fun hg _ => hovI hg))
      fun _ s3 he _ _ => ?_)
  have hc3 := he.ctl
  have hw3 := he.winv
  apply qs_pure
  -- facts about the abort point
  have hspc : sp.ctx = s1.ctx := hs.ctx
  have hlv : ∀ id, id < s.ctx.locals.size → lvlOf sp id = lvlOf s id := fun id h => by
    rw [lvlOf_of_ctx hspc]; exact LocExt.lvl hc1.locals h
  have hb1sp : binds sp.ctx = binds s.ctx := guard_binds_ctl hcsp
  have hjoin : EffLe i.eff (i.eff.join { aborts := [(cl.base - 1, none)] }) := effLe_join_left _ _
  have hpost := guard_post_after (i' := { ty := .never, eff := i.eff.join { aborts := [(cl.base - 1, none)] } })
    hpv hs hc3 hw3 hjoin
  by_cases hn : ov.ty = .never
  · exact ⟨⟨.never, ov.ctx, ov.arr, []⟩, by
      rcases hself.cases with hs' | ⟨_, hs'⟩ <;> simp [W2.chk, hs', hov, hn], hpost,
      fun hng => hav (by simpa [noGuard] using hng)⟩
  obtain ⟨hcorr, hlive, hity, htw, hφ⟩ := hpv.ok hn
  replace hcorr := Corr.ofExNil hcorr
  have he' := he.live hn
  have hcorrp : Corr p sp sp.flow (Guarded sp) cm (binds s.ctx) ov.ctx mk := Corr.of_sameJ hs.sameJ hcorr
  have hlivep : sp.flow.dead = false := by rw [hs.flow]; exact hlive
  have hgip : ∀ g ∈ sp.ctx.guards, ∃ s0 s1 Γ0 cm0 mk0 H, GInst p C g sp ov.ctx mk s0 s1 Γ0 cm0 mk0 H :=
    fun g hg => by
      rw [hcsp.guards] at hg
      obtain ⟨a0, a1, Γ0, cm0, mk0, H, h⟩ := hgh.stack g hg
      exact ⟨a0, a1, Γ0, cm0, mk0, H, h.ctl hcsp hgleV⟩
  have hmd2 := edgeSim_mdOwn hwp hlivep he' (by rw [hb1sp]; exact hcorrp) (by rw [hb1sp]; exact hi.nodup)
    hgip
  rw [hb1sp] at hmd2
  have hmd : ∀ id ∈ mdOwnIds p (binds s.ctx) ov.ctx mk, lvlOf s id ≤ cl.base - 1 := fun id hid => by
    rw [← hlv id (hi.winv.bindSz id (mdOwnIds_locIds hid))]; exact hmd2 _ (by simp) id hid
  -- the value borrows nothing: `.ext` only outside a clause (`PhiVal`), `.variantOut` only in a
  -- suspending one, and `.frame` and a local's level (`.loc`, `.variant`) map to weir's frame node
  -- or a local the clause binds, newer than the frame (`Inv.clFr`), which `handedValue` reports
  -- (`HandOK.not_frame`, decision 3750)
  have hos : W2.tyOs ov.ty ov.os = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun nd hnd => ?_
    have hl := htw.2 nd (tyOs_sub hnd)
    obtain ⟨f, hf, hflt⟩ := hi.clFr cl hcl hfall
    have hf1 : s1.ctx.frame = some f := by rw [hc1.frame]; exact hf
    have hFN := (hpv.winv.frame f hf1).2.2.2
    have hbad : ∀ x ∈ i.origins, (x = f ∨ (f < x ∧ (s1.ctx.locals.getD x default).kind = .var)) →
        False := fun x hx hk =>
      HandOK.not_frame (s := { s1 with abortTys := s1.abortTys ++ [i.ty] }) hFN hprog hk
        (hho x (KW.Refine.Flow.reach_start hx))
    have key : ∀ k, LvIn k (W2.tyOs ov.ty ov.os) → False := fun k hk => by
      obtain ⟨j, hj, hjo⟩ := hφ.2.2.1 k hk
      have hj' := nuOf_locIds_mem hj
      exact hbad j hjo (.inr ⟨hflt j hj', CorrN.rd_kindVar hcorr j hj'⟩)
    cases nd with
    | frame =>
      obtain ⟨fr, hfr, hfo⟩ := hφ.1 hnd
      rw [hf1] at hfr; cases hfr
      exact hbad _ hfo (.inl rfl)
    | ext => exact absurd (hφ.2.1 hnd) (by rw [hc1.clause, hcl]; simp)
    | loc k => exact key k (.inl hnd)
    | variant k v =>
      cases v with
      | none => exact key k (.inr hnd)
      | some _ => simp [ValNode] at hl
    | variantOut =>
      obtain ⟨cl', h1, h2⟩ := hφ.2.2.2 hnd
      rw [hc1.clause, hcl] at h1; cases h1
      exact absurd h2 (by rw [hfall]; decide)
    | _ => simp [ValNode] at hl
  have hselfo : SelfTgt (W2.Ctx.find ov.ctx "self") :=
    selfTgt_gle (KW.Soundness.chk_gle _ hov) hself
  have haft : W2.Ctx.abortFreeTo p ov.ctx "self" = true := by
    refine (corr_gle_abortFreeTo hcorr (.inr ⟨hselfo, cl, by rw [hc1.clause]; exact hcl, rfl⟩) hi.decl.fieldsMd
      (KW.Soundness.Ctx.GLe.refl _) fun id hid => ?_).2
    have := hmd2 (cl.base - 1) (by simp) id hid
    rwa [lvlOf_of_ctx hspc] at this
  have hself_t : ∀ t, ALv s "self" [] t → t = cl.base - 1 := fun t ht => by
    obtain ⟨cl', hcl', rfl⟩ := guard_nameLv_self hi.noself ht.of_nil
    rw [hcl] at hcl'; cases hcl'; rfl
  refine ⟨⟨.never, ov.ctx, ov.arr ++ [⟨"self", ov.ctx, ov.ty, []⟩], []⟩,
    by rcases hself.cases with hs' | ⟨_, hs'⟩ <;> simp [W2.chk, hs', hov, hn, haft, hos],
    guard_post_snoc hpost _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, fun hng r hr => ?_⟩
  · exact ⟨cl.base - 1, .inr ⟨rfl, cl, hcl, rfl⟩, guard_join_right (by simp)⟩
  · intro t ht htw _
    obtain rfl := hself_t t ht
    exact absurd htw (hi.selfOut cl hcl)
  · intro t ht id hid hlt ho
    obtain rfl := hself_t t ht
    have hid1 := hi.winv.pendSz id hid
    have hid2 : id ∈ sp.ctx.pending := by rw [hspc, hc1.pending]; exact hid
    have := he.rep hlivep (cl.base - 1) (by simp) id (.inr hid2)
      (by rw [lvlOf_of_ctx hspc, LocExt.lvl hc1.locals hid1]; exact hlt)
      (by rw [hs.flow, hc1.pend id hid]; exact ho) (.inl hid2)
    rwa [hspc, LocExt.getD hc1.locals hid1] at this
  · intro t ht
    obtain rfl := hself_t t ht
    exact (crossOk_edge hwp hlivep he' (by simp)).back_ctl hcsp hgleV
  · intro _
    refine ⟨cl, hcl, hfall, ?_⟩
    have hw2t := guard_cty_of_w2 htw.1
    rw [hity] at hty
    rcases hty with h | h | h | h | h
    · exact absurd (guard_cty_of_never h) hn
    · exact absurd h hw2t.1
    · exact .inr (.inl h)
    · rw [hw2t.2] at h; cases h
    · exact .inr (.inr ⟨h, htw.1⟩)
  · intro ci hci
    exfalso
    cases h : (binds s.ctx).find? (·.1 == "self") with
    | none => rw [h] at hci; cases hci
    | some b => exact hi.noself b (List.mem_of_find?_eq_some h) (by simpa using List.find?_some h)
  · intro t fs ht
    obtain ⟨_, _, o, ho, _⟩ := ht
    exact absurd ho List.not_mem_nil
  · exact fun h => absurd rfl h
  · intro t ht htw
    obtain rfl := hself_t t ht
    exact absurd htw (hi.selfOut cl hcl)
  simp only [List.mem_append, List.mem_singleton] at hr
  rcases hr with hr | rfl
  · exact hav (by simpa [noGuard] using hng) r hr
  · intro t ht htw
    obtain rfl := hself_t t ht
    refine corr_gle_abortFree hcorr hi.decl.fieldsMd (KW.Soundness.Ctx.GLe.refl _) fun id hid => ?_
    have h1 := hmd id hid
    have h2 := hi.capLow "self" _ ht.of_nil htw id (mdOwnIds_locIds hid)
    omega

end KW.Refine
