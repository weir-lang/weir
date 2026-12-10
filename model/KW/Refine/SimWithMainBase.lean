/-
The `with` case of the expression simulation (`simK_with`): the relation re-based at the `with`'s
level, the capability arguments' signatures, the join of the arrival contexts, an abort point
recorded by a later `pointCheck`, and what the site's clause and value checks give of the pair.
-/
module

public import KW.Refine.SimWithSim
public import KW.Refine.SimCallCase2
public import KW.Refine.SimSeqIf
public import KW.Refine.W2Tys

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

section
variable {p : Program}

/-- A relation of the same bindings to a context `Γ` that refines `Γ₀` (`Ctx.GLe`), re-based at
the `cm` and with the guards `G₀` of a relation to `Γ₀`: the levels of capabilities, locals and
`self` are the bindings', which both relations read off the same locals and clause. -/
theorem corr_recmN {s s0 : St} {f f0 : Flow} {G G0 X X0 : Nat → Prop} {ν ν0 : Nat → Option Nat}
    {cm cm1 : Int} {bs : List (String × Binding)} {Γ Γ0 : W2.Ctx} {mk : List Bool}
    (h0 : CorrN p s0 f0 G0 X0 ν0 cm bs Γ0 mk) (h : CorrN p s f G X ν cm1 bs Γ mk)
    (hg : Soundness.Ctx.GLe p Γ Γ0)
    (hlv : ∀ id ∈ locIds bs, lvlOf s id = lvlOf s0 id) (hcl : s.ctx.clause = s0.ctx.clause) :
    CorrN p s f G0 X ν cm bs Γ mk := by
  induction h0 generalizing Γ cm1 with
  | nil => cases h with
    | nil => exact .nil _
  | @loc cm x id t o bs' Γ0' mk' hl hlv0 ho hg0 hc hr ih =>
    have hid : id ∈ locIds ((x, Binding.loc id) :: bs') := by simp [locIds]
    have hrest : ∀ j ∈ locIds bs', lvlOf s j = lvlOf s0 j := fun j hj => hlv j (by simp [locIds, hj])
    cases h with
    | loc hl' _ ho' _ hc' hr' =>
      exact .loc hl' (by rw [hlv id hid]; exact hlv0) ho' hg0 hc' (ih hr' hg.2.2 hrest)
    | held => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | self => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | ref => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | selfS => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
  | @masked cm x id t bs' Γ0' mk' hl hlv0 hr ih =>
    have hid : id ∈ locIds ((x, Binding.loc id) :: bs') := by simp [locIds]
    have hrest : ∀ j ∈ locIds bs', lvlOf s j = lvlOf s0 j := fun j hj => hlv j (by simp [locIds, hj])
    cases h with
    | masked hl' _ hr' => exact .masked hl' (by rw [hlv id hid]; exact hlv0) (ih hr' hg.2.2 hrest)
    | ref => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
  | @held cm x id t bs' Γ0' mk' hl hlv0 hf hr ih =>
    have hid : id ∈ locIds ((x, Binding.loc id) :: bs') := by simp [locIds]
    have hrest : ∀ j ∈ locIds bs', lvlOf s j = lvlOf s0 j := fun j hj => hlv j (by simp [locIds, hj])
    cases h with
    | held hl' _ hf' hr' => exact .held hl' (by rw [hlv id hid]; exact hlv0) hf' (ih hr' hg.2.2 hrest)
    | loc => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | self => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | ref => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | selfS => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
  | @cap cmi cm' x ci _ bs' Γ0' mk' h1 h2 h3 hr ih =>
    cases h with
    | cap _ _ h3' hr' => exact .cap h1 h2 h3' (ih hr' hg.2.2 (by simpa [locIds] using hlv))
    | self => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | inst => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | selfS => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
  | @inst cmi cm' x ci i bs' Γ0' mk' h1 h2 _ _ _ _ hr ih =>
    cases h with
    | inst _ _ h3' h4' h5' h6' hr' =>
      exact .inst h1 h2 h3' h4' h5' h6' (ih hr' hg.2.2 (by simpa [locIds] using hlv))
    | cap => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | self => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | selfS => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
  | @self cmi cm' bs' Γ0' mk' h1 h2 hr ih =>
    cases h with
    | self _ _ hr' => exact .self h1 (by rw [hcl]; exact h2) (ih hr' hg.2.2 hlv)
    | loc => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | held => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | cap => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | inst => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | ref => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | selfS => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
  | @selfS cmi cm' hn own bs' Γ0' mk' h1 h2 _ hr ih =>
    cases h with
    | selfS _ _ h3' hr' => exact .selfS h1 (by rw [hcl]; exact h2) h3' (ih hr' hg.2.2 hlv)
    | loc => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | held => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | cap => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | inst => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | self => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | ref => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
  | @ref cm x id r b bs' Γ0' mk' hl hlv0 hr0 _ hr ih =>
    have hid : id ∈ locIds ((x, Binding.loc id) :: bs') := by simp [locIds]
    have hrest : ∀ j ∈ locIds bs', lvlOf s j = lvlOf s0 j := fun j hj => hlv j (by simp [locIds, hj])
    cases h with
    | ref hl' _ hr0' hφ' hr' => exact .ref hl' (by rw [hlv id hid]; exact hlv0) hr0' hφ' (ih hr' hg.2.2 hrest)
    | loc => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | masked => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | held => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | self => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg
    | selfS => simp [Soundness.Ctx.GLe, Soundness.Entry.GLe] at hg

theorem corr_recm {s s0 : St} {f f0 : Flow} {G G0 : Nat → Prop} {cm cm1 : Int}
    {bs : List (String × Binding)} {Γ Γ0 : W2.Ctx} {mk : List Bool}
    (h0 : Corr p s0 f0 G0 cm bs Γ0 mk) (h : Corr p s f G cm1 bs Γ mk)
    (hg : Soundness.Ctx.GLe p Γ Γ0)
    (hlv : ∀ id ∈ locIds bs, lvlOf s id = lvlOf s0 id) (hcl : s.ctx.clause = s0.ctx.clause) :
    Corr p s f G0 cm bs Γ mk :=
  corr_recmN h0 h hg hlv hcl

/-- The join of a context weir's flow `j` realises with contexts a record `F` realises, `j` owning
no more than `F` and as much of each must-destroy local, and holding `F`'s origins (decision 2482). -/
theorem corr_joinAll {s : St} {j F : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {mk : List Bool}
    (hag : ∀ (id : Nat) (l : Local), s.ctx.locals[id]? = some l → Check.mustDestroy p l.ty = true →
      j.get id = F.get id)
    (hjF : ∀ id, j.get id = true → F.get id = true)
    (hjo : ∀ id x, x ∈ F.orig id → x ∈ j.orig id) (hnm : NoMdFields p) :
    ∀ (Ls : List W2.Ctx) (J Γ0 : W2.Ctx), Corr p s j G cm bs J mk →
      (∀ L ∈ Ls, Corr p s F G cm bs L mk) → Soundness.Ctx.GLe p J Γ0 →
      (∀ L ∈ Ls, Soundness.Ctx.GLe p L Γ0) →
      ∃ Ja, W2.joinAll p J Ls = some Ja ∧ Corr p s j G cm bs Ja mk ∧ Soundness.Ctx.GLe p Ja Γ0
  | [], J, _, hJ, _, hg, _ => ⟨J, rfl, hJ, hg⟩
  | L :: Ls, J, Γ0, hJ, hL, hg, hgL => by
    have hjj : ∀ id, j.get id = (j.get id && F.get id) := by
      intro id
      cases hji : j.get id
      · rfl
      · rw [hjF id hji]; rfl
    obtain ⟨J1, hJ1, hc1⟩ := seq_corr_join (p := p) (s := s) (f1 := j) (f2 := F) (j := j) (G := G)
      hag hjj (fun i x h => h.elim (fun h' => h') (hjo i x)) hnm J L Γ0 bs mk cm cm hJ (hL L List.mem_cons_self) hg
      (hgL L List.mem_cons_self)
    rw [Int.max_self] at hc1
    have hg1 : Soundness.Ctx.GLe p J1 Γ0 := Soundness.Ctx.GLe.trans (Soundness.Ctx.GLe.join hJ1) hg
    obtain ⟨Ja, hJa, hca, hga⟩ := corr_joinAll hag hjF hjo hnm Ls J1 Γ0 hc1
      (fun L' h => hL L' (List.mem_cons_of_mem _ h)) hg1 (fun L' h => hgL L' (List.mem_cons_of_mem _ h))
    refine ⟨Ja, ?_, hca, hga⟩
    simp only [W2.joinAll, hJ1, hJa]

/-- What an abort point with context `L` owes at one level `t` it reaches, from `s` to `s'`: the
record of a `with` level of this unit no guard in force sits above realises `L`; no pending
operand above `t` owes a destruction; the guard in force's run on `L` owes nothing above `t`
(`CrossOk`); and, where `ns` (the abort is not to `self`), every local `L` owns unmasked that
must be destroyed sits at or below `t` (`Post.afT`, decision 819). -/
def WLv (p : Program) (C : W2.Cert) (s s' : St) (Γ : W2.Ctx) (cm : Int) (mk : List Bool) (ns : Prop)
    (c : String) (L : W2.Ctx) (t : Int) : Prop :=
  (t ∈ s.ctx.withs → GuardsLe s t → ∃ F, s'.aborted.lookup t = some F ∧ F.dead = false ∧
    RecRel p s' F t cm (binds s.ctx) L mk) ∧
  (∀ id ∈ s.ctx.pending, t < lvlOf s id →
    s.flow.get id = true → Check.mustDestroy p (s.ctx.locals.getD id default).ty = false) ∧
  CrossOk p C s Γ mk t c L ∧
  (ns → ∀ id ∈ mdOwnIds p (binds s.ctx) L mk, lvlOf s id ≤ t)

/-- `WLv` carried along a step that only joins records and adds locals. -/
theorem WLv.ext {C : W2.Cert} {s a b : St} {Γ L : W2.Ctx} {cm t : Int} {mk : List Bool} {ns : Prop}
    {c : String} (hab : AbExt p a b) (hl : LocExt a b) (hcl : b.ctx.clause = a.ctx.clause)
    (hfr : b.ctx.frame = a.ctx.frame)
    (h : WLv p C s a Γ cm mk ns c L t)
    (hb : ∀ j < a.ctx.locals.size, j ∉ locIds (binds a.ctx) → j ∉ locIds (binds b.ctx) := by
      first | exact fun _ _ h => h | simp_all)
    (hh : HdrEq a.ctx b.ctx := by first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact HdrEq.refl _) :
    WLv p C s b Γ cm mk ns c L t := by
  refine ⟨fun htw hG => ?_, h.2.1, h.2.2.1, h.2.2.2⟩
  obtain ⟨F, hF, hd, hc⟩ := h.1 htw hG
  obtain ⟨F', hF', k⟩ := hab t F hF
  obtain ⟨hd', h1, h2⟩ := k hd
  exact ⟨F', hF', hd', (hc.abort_mono h1 h2).ext hl hcl hfr hb hh⟩

/-- `WLv` for an abort known by more (`ns'` gives `ns`). -/
theorem WLv.ns {C : W2.Cert} {s s' : St} {Γ L : W2.Ctx} {cm t : Int} {mk : List Bool} {ns ns' : Prop}
    {c : String} (h : WLv p C s s' Γ cm mk ns c L t) (hn : ns' → ns) : WLv p C s s' Γ cm mk ns' c L t :=
  ⟨h.1, h.2.1, h.2.2.1, fun h' => h.2.2.2 (hn h')⟩

/-- `abortFreeTo` of an abort point to capability `c` at level `t`, its context a refinement of
the start's (`corr_gle_abortFreeTo`). -/
theorem WLv.abortFreeTo {C : W2.Cert} {s s' : St} {Γ L : W2.Ctx} {cm t : Int}
    {mk : List Bool} {ns : Prop} {c c' : String} {ci : CapInfo} (hi : Inv p C s Γ cm mk)
    (hL : Soundness.Ctx.GLe p L Γ) (h : WLv p C s s' Γ cm mk ns c' L t) (hns : ns)
    (hb : ((binds s.ctx).find? (·.1 == c)).map (·.2) = some (.cap ci)) (ht : ci.level = t) :
    W2.Ctx.abortFreeTo p L c = true :=
  (corr_gle_abortFreeTo hi.corr (.inl ⟨ci, hb, ht⟩) hi.decl.fieldsMd hL (h.2.2.2 hns)).2

/-- An abort point to a level below every local weir binds owes nothing (`abortFree`). -/
theorem WLv.abortFree {C : W2.Cert} {s s' : St} {Γ L : W2.Ctx} {cm t : Int}
    {mk : List Bool} {ns : Prop} {c : String} (hi : Inv p C s Γ cm mk)
    (hL : Soundness.Ctx.GLe p L Γ) (h : WLv p C s s' Γ cm mk ns c L t) (hns : ns)
    (hlow : ∀ id ∈ locIds (binds s.ctx), t < lvlOf s id) : W2.Ctx.abortFree p L = true :=
  corr_gle_abortFree hi.corr hi.decl.fieldsMd hL fun id hid => by
    have := h.2.2.2 hns id hid
    have := hlow id (mdOwnIds_locIds hid)
    omega

/-- An abort point through capability `c`, at one level `t` a `pointCheck` at `s2` checked, where
`s2`'s bindings, guards and `with`s are the start's, its locals extend the start's, and its
pending operands include the start's with their ownership (`call_arrow` per level): R-Edge as
check₂'s context reads it from the guard in force's entry at `s2` (`edgeSim_mdOwn`), and after
the guard as given (`hX`). -/
theorem wm_lv_check {C : W2.Cert} {s s2 s3 : St} {Γ Γ' : W2.Ctx} {cm : Int}
    {mk : List Bool} {ns : Prop} {ts : List Int} {t : Int} {P : St → Check.Info → St → Prop} {c : String}
    (hi : Inv p C s Γ cm mk)
    (hb1 : binds s2.ctx = binds s.ctx) (hg2 : s2.ctx.guards = s.ctx.guards)
    (hws : s2.ctx.withs = s.ctx.withs) (hl2 : LocExt s s2)
    (hpend : ∀ id ∈ s.ctx.pending, id ∈ s2.ctx.pending ∧ s2.flow.get id = s.flow.get id)
    (hw2 : WInv p s2)
    (hgi2 : ∀ g ∈ s2.ctx.guards, ∃ s0 s1 Γ0 cm0 mk0 H, GInst p C g s2 Γ' mk s0 s1 Γ0 cm0 mk0 H)
    (hcorr : Corr p s2 s2.flow (Guarded s2) cm (binds s.ctx) Γ' mk) (hlive : s2.flow.dead = false)
    (he : EdgeSim p P s2 ts s3) (ht : t ∈ ts) (hX : CrossOk p C s Γ mk t c Γ') :
    WLv p C s s3 Γ cm mk ns c Γ' t := by
  have hlv : ∀ id ∈ locIds (binds s.ctx), lvlOf s2 id = lvlOf s id := fun id hid =>
    LocExt.lvl hl2 (hi.winv.bindSz id hid)
  have hcorr' : Corr p s2 s2.flow (Guarded s2) cm (binds s2.ctx) Γ' mk := by rw [hb1]; exact hcorr
  have hmd2 := edgeSim_mdOwn hw2 hlive he hcorr' (by rw [hb1]; exact hi.nodup) hgi2 t ht
  rw [hb1] at hmd2
  refine ⟨fun htw hG => ?_, fun id hid hlt ho => ?_, hX, fun _ id hid => ?_⟩
  · have hnc : ∀ id, ¬ Crossed s2.ctx t id := by
      rintro id ⟨g', hg', hlt, _⟩
      rw [hg2] at hg'
      have := hG g' hg'
      omega
    obtain ⟨F, hF, hdF, hU, hUD⟩ := he.rcd hlive t ht (by rw [hws]; exact htw)
      fun g hg => hG g (by rw [← hg2]; exact hg)
    have hcu := corr_unw hcorr' hU
      (fun id hid h1 h2 _ => he.rep hlive t ht id (.inl hid) h1 h2 (.inr (.inl (hnc id))))
      (fun id hid => ⟨fun hg => by
        rw [hb1] at hid
        obtain ⟨g, hg1, hg2'⟩ := hg
        rw [hg2] at hg1
        have hl := hi.guardLv g hg1 id hg2' hid
        have := hG g hg1
        rw [hlv id hid]; omega, hnc id⟩)
    have hrd := recDeadL_of_unwDead hcorr' hw2 (by rw [hb1]; exact hi.noself) hUD
    rw [hb1] at hcu hrd
    exact ⟨F, hF, hdF, (RecRel.of_corr hcu hrd).ext he.ctl.locals he.ctl.clause he.ctl.frame
      (fun _ _ h => by rw [seq_ctl_binds he.ctl]; exact h) he.ctl.hdr⟩
  · have hid1 := hi.winv.pendSz id hid
    obtain ⟨hp2, hf2⟩ := hpend id hid
    have := he.rep hlive t ht id (.inr hp2) (by rw [LocExt.lvl hl2 hid1]; exact hlt)
      (by rw [hf2]; exact ho) (.inl hp2)
    rwa [LocExt.getD hl2 hid1] at this
  · rw [← hlv id (mdOwnIds_locIds hid)]; exact hmd2 id hid

/-! ## Effects -/

theorem wm_joinHere_l {e o : Check.Eff} {x : Int} (h : x ∈ e.aborts.map (·.1)) :
    x ∈ (e.joinHere o).aborts.map (·.1) := site_join_l h

theorem wm_withoutLevel {e : Check.Eff} {x t : Int} (h : x ∈ e.aborts.map (·.1)) (hx : x ≠ t) :
    x ∈ (e.withoutLevel t).aborts.map (·.1) := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, bne_iff_ne.mpr hx⟩, rfl⟩

end

end KW.Refine
