/-
The operand loop against `W2.chkArgs`, and `simA_succ`.
-/
module

public import KW.Refine.SimCallArgs
public import KW.Refine.SimCallRel
public import KW.Soundness.Bnd

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- What `SimA` asks of the abort points `arr`, from `s0` in `Γ0`, at state `s` with effect `e`. -/
structure call_ArrF (p : Program) (C : W2.Cert) (cm : Int) (mk : List Bool) (s0 : St) (Γ0 : W2.Ctx)
    (ng : Prop) (s : St) (e : Check.Eff) (arr : List W2.Arr) : Prop where
  eff : ∀ r ∈ arr, ∃ t, NameLv s0 r.cap t ∧ t ∈ e.aborts.map (·.1)
  ab : ∀ r ∈ arr, ∀ t, ALv s0 r.cap r.ops t → t ∈ s0.ctx.withs → GuardsLe s0 t →
    ∃ F, s.aborted.lookup t = some F ∧
    F.dead = false ∧ RecRel p s F t cm (binds s0.ctx) r.ctx mk
  pend : ∀ r ∈ arr, ∀ t, ALv s0 r.cap r.ops t → ∀ id ∈ s0.ctx.pending, t < lvlOf s0 id →
    s0.flow.get id = true → Check.mustDestroy p (s0.ctx.locals.getD id default).ty = false
  crossOk : ∀ r ∈ arr, ∀ t, ALv s0 r.cap r.ops t → CrossOk p C s0 Γ0 mk t r.cap r.ctx
  arrOk : ng → ∀ r ∈ arr, ∀ t, ALv s0 r.cap r.ops t → t ∉ s0.ctx.withs → r.ctx.abortFree p = true
  selfOk : ∀ r ∈ arr, r.cap = "self" → ∃ cl, s0.ctx.clause = some cl ∧ cl.kind = .fallible ∧
    (r.val = .never ∨ cl.withTy.hasErr = true ∨
      (cl.withTy.same (CTy.of r.val) = true ∧ W4.tyW4 r.val = true))
  cause : ∀ r ∈ arr, ∀ ci, ((binds s0.ctx).find? (·.1 == r.cap)).map (·.2) = some (.cap ci) →
    ∀ sg, capSig (W2.Ctx.find Γ0 r.cap) = some sg → CauseOps e ci sg r.ops
  escEff : ∀ r ∈ arr, ∀ t fs, EscLv s0 r.cap r.ops t fs →
    t ∈ e.aborts.map (·.1) ∧ ∀ c ∈ fs, c ∈ e.abortsWhy (· == t)
  afT : ∀ r ∈ arr, r.cap ≠ "self" → ∀ t, ALv s0 r.cap r.ops t →
    ∀ id ∈ mdOwnIds p (binds s0.ctx) r.ctx mk, lvlOf s0 id ≤ t
  abX : ∀ r ∈ arr, ∀ t, ALv s0 r.cap r.ops t → t ∈ s0.ctx.withs → CrossAb p C s0 Γ0 mk s t r.cap r.ctx

theorem call_ArrF.nil {p : Program} {cm : Int} {mk : List Bool} {s0 : St} {Γ0 : W2.Ctx} {ng : Prop}
    {s : St} {e : Check.Eff} : call_ArrF p C cm mk s0 Γ0 ng s e [] :=
  ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

theorem call_ArrF.append {p : Program} {cm : Int} {mk : List Bool} {s0 : St} {Γ0 : W2.Ctx} {ng : Prop}
    {s : St} {e : Check.Eff} {a b : List W2.Arr} (ha : call_ArrF p C cm mk s0 Γ0 ng s e a)
    (hb : call_ArrF p C cm mk s0 Γ0 ng s e b) : call_ArrF p C cm mk s0 Γ0 ng s e (a ++ b) := by
  refine ⟨?_, ?_, ?_, ?_, fun hg => ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro r hr <;>
    rcases List.mem_append.mp hr with hr | hr
  all_goals first
    | exact ha.eff r hr | exact hb.eff r hr | exact ha.ab r hr | exact hb.ab r hr
    | exact ha.pend r hr | exact hb.pend r hr | exact ha.crossOk r hr | exact hb.crossOk r hr
    | exact ha.arrOk hg r hr | exact hb.arrOk hg r hr | exact ha.selfOk r hr | exact hb.selfOk r hr
    | exact ha.cause r hr | exact hb.cause r hr | exact ha.escEff r hr | exact hb.escEff r hr
    | exact ha.afT r hr | exact hb.afT r hr | exact ha.abX r hr | exact hb.abX r hr

theorem call_ArrF.eff_mono {p : Program} {cm : Int} {mk : List Bool} {s0 : St} {Γ0 : W2.Ctx} {ng : Prop}
    {s : St} {e e' : Check.Eff} {a : List W2.Arr} (h : call_ArrF p C cm mk s0 Γ0 ng s e a)
    (he : EffLe e e') : call_ArrF p C cm mk s0 Γ0 ng s e' a :=
  { h with eff := fun r hr => let ⟨t, h1, h2⟩ := h.eff r hr; ⟨t, h1, he.level h2⟩
           cause := fun r hr ci hci sg hsg => (h.cause r hr ci hci sg hsg).mono (he _)
           escEff := fun r hr t fs hf =>
             let ⟨h1, h2⟩ := h.escEff r hr t fs hf; ⟨he.level h1, fun c hc => he _ c (h2 c hc)⟩ }

/-- Abort records carried along the loop: joined only with more (`AbExt`), locals only added, the
clause and the frame node kept, no further existing local bound (`hb`). -/
theorem call_ArrF.state {p : Program} {cm : Int} {mk : List Bool} {s0 : St} {Γ0 : W2.Ctx} {ng : Prop}
    {s s' : St} {e : Check.Eff} {a : List W2.Arr} (h : call_ArrF p C cm mk s0 Γ0 ng s e a)
    (hab : AbExt p s s') (hl : LocExt s s') (hc : s'.ctx.clause = s.ctx.clause)
    (hfr : s'.ctx.frame = s.ctx.frame)
    (hb : ∀ j < s.ctx.locals.size, j ∉ locIds (binds s.ctx) → j ∉ locIds (binds s'.ctx) := by
      first | exact fun _ _ h => h | simp_all) (hh : HdrEq s.ctx s'.ctx) : call_ArrF p C cm mk s0 Γ0 ng s' e a :=
  { h with
    ab := fun r hr t hn hw hg => by
      obtain ⟨F, hF, hd, hcF⟩ := h.ab r hr t hn hw hg
      obtain ⟨F', hF', k⟩ := hab t F hF
      obtain ⟨hd', h1, h2⟩ := k hd
      exact ⟨F', hF', hd', (hcF.abort_mono h1 h2).ext hl hc hfr hb hh⟩
    abX := fun r hr t hn hw => (h.abX r hr t hn hw).ext hab hl hc hfr hb hh }

/-- States with the same scopes bind the same locals. -/
theorem call_hb {s s' : St} (h : s'.ctx.scopes = s.ctx.scopes) :
    ∀ j < s.ctx.locals.size, j ∉ locIds (binds s.ctx) → j ∉ locIds (binds s'.ctx) :=
  fun _ _ hj => by rw [call_binds_eq h]; exact hj

/-- `call_ArrF.state` along the operand loop's relation. -/
theorem call_ArrF.lr {p : Program} {cm : Int} {mk : List Bool} {s0 : St} {Γ0 : W2.Ctx} {ng : Prop}
    {s s' : St} {e : Check.Eff} {a : List W2.Arr} (h : call_ArrF p C cm mk s0 Γ0 ng s e a)
    (hl : call_LR p s s') : call_ArrF p C cm mk s0 Γ0 ng s' e a :=
  h.state hl.ab hl.locals hl.clause hl.frame (call_hb hl.scopes) hl.hdr

/-- A guard's entry where the operand loop has run from `s0` (`call_LR`), the W₂ context refined
(`GH.lr`'s per-entry part). -/
theorem GInst.lr {p : Program} {C : W2.Cert} {g : Check.GuardFrame} {s0 s sa sb : St}
    {Γ0 Γ Γa : W2.Ctx} {mk mka : List Bool} {cma : Int} {H : List String}
    (h : GInst p C g s0 Γ0 mk sa sb Γa cma mka H) (hl : call_LR p s0 s) (hle : call_GLe p Γ Γ0) :
    GInst p C g s Γ mk sa sb Γa cma mka H := by
  obtain ⟨news, hpe, _⟩ := hl.pending
  have h1 : GInst p C g s ([] ++ Γ0) ([] ++ mk) sa sb Γa cma mka H :=
    h.extend (xs := []) (ws := []) (by rw [hl.scopes]; rfl) (by rw [hl.withs]; rfl)
      (fun _ h => nomatch h) hpe (by rw [hl.level]; exact Int.le_refl _) hl.locals hl.frame
      hl.clause hl.keeps.known rfl rfl (fun _ h => nomatch h)
  exact h1.ctl (Ctl.refl p s) hle

theorem call_guarded_eq {s s' : St} (h : s'.ctx.guards = s.ctx.guards) (id : Nat) :
    Guarded s' id ↔ Guarded s id := by unfold Guarded; rw [h]

/-- One operand's abort points, as `SimA` asks them of the whole call. -/
theorem call_ArrF.of_post {p : Program} {cm : Int} {mk : List Bool} {s0 s s2 : St} {Γ0 Γk : W2.Ctx}
    {ng : Prop} {o : W2.Out} {i : Check.Info} (hw0 : WInv p s0) (hl : call_LR p s0 s)
    (hg : call_GLe p Γk Γ0)
    (hp : Post p C s Γk cm mk o i s2)
    (hao : ng → ∀ r ∈ o.arr, ∀ t, ALv s r.cap r.ops t → t ∉ s.ctx.withs → r.ctx.abortFree p = true) :
    call_ArrF p C cm mk s0 Γ0 ng s2 i.eff o.arr := by
  have hb := call_binds_eq hl.scopes
  have hn : ∀ c O t, ALv s0 c O t → ALv s c O t := fun c O t h =>
    (call_aLv_eq hl.scopes hl.clause).mpr h
  refine ⟨fun r hr => ?_, fun r hr t ht hw hG => ?_, fun r hr t ht id hid hlt ho => ?_,
    fun r hr t ht => ?_, fun hng r hr t ht hw => ?_, fun r hr hs => ?_,
    fun r hr ci hci sg hsg => ?_, fun r hr t fs hf => hp.escEff r hr t fs ((call_escLv_eq hl.scopes).mpr hf),
    fun r hr hns t ht id hid => ?_, fun r hr t ht hw => ?_⟩
  · obtain ⟨t, h1, h2⟩ := hp.eff r hr
    exact ⟨t, (call_nameLv_eq hl.scopes hl.clause).mp h1, h2⟩
  · obtain ⟨F, hF, hd, hc⟩ := hp.ab r hr t (hn _ _ _ ht) (by rw [hl.withs]; exact hw) (hG.of hl.guards)
    exact ⟨F, hF, hd, by rw [← hb]; exact hc⟩
  · have hsz := hw0.pendSz id hid
    obtain ⟨news, hpn, _⟩ := hl.pending
    have := hp.pend r hr t (hn _ _ _ ht) id (by rw [hpn]; exact List.mem_append_right _ hid)
      (by rw [LocExt.lvl hl.locals hsz]; exact hlt) (by rw [hl.pend id hid]; exact ho)
    rwa [LocExt.getD hl.locals hsz] at this
  · exact (hp.crossOk r hr t (hn _ _ _ ht)).back hl.guards
      fun _ _ _ _ _ _ _ _ hi => hi.lr hl hg
  · exact hao hng r hr t (hn _ _ _ ht) (by rw [hl.withs]; exact hw)
  · obtain ⟨cl, h1, h2⟩ := hp.selfOk r hr hs
    exact ⟨cl, by rw [← hl.clause]; exact h1, h2⟩
  · exact hp.cause r hr ci (by rw [hb]; exact hci) sg (capSig_gle_rev hg hsg)
  · have hsz := hw0.bindSz id (mdOwnIds_locIds hid)
    have := hp.afT r hr hns t (hn _ _ _ ht) id (by rw [hb]; exact hid)
    rwa [LocExt.lvl hl.locals hsz] at this
  · exact (hp.abX r hr t (hn _ _ _ ht) (by rw [hl.withs]; exact hw)).back hl.guards
      fun _ _ _ _ _ _ _ _ hi => hi.lr hl hg

/-! ## Types -/

theorem call_same_of {t u : Ty} (ht : W2.tyW2 t = true) (hu : W2.tyW2 u = true)
    (h : (CTy.of t).same (CTy.of u) = true) : u = t := by
  cases t <;> cases u <;> simp_all [W2.tyW2, CTy.of, CTy.same]

theorem call_of_ne_never {u : Ty} (hu : W4.tyW4 u = true) : CTy.of u ≠ .never := by
  cases u <;> simp_all [W4.tyW4, W2.tyW2, CTy.of]

theorem call_md_plain {p : Program} {t : Ty} (ht : W2.tyW2 t = true) (hmd : W2.md p t = true) :
    (CTy.of t).plain = false := by
  cases t <;> simp_all [W2.tyW2, CTy.of, CTy.plain, W2.md]

/-- A W₂ operand matching its parameter, both W₄ types: `chk` typed it `u`, the parameter is `t`. -/
theorem call_match {t u : Ty} (ht : W4.tyW4 t = true) (hu : W4.tyW4 u = true)
    (h : CTy.of u = .never ∨ (CTy.of u).hasErr = true ∨ (CTy.of t).same (CTy.of u) = true) : u = t := by
  rcases h with h | h | h
  · exact absurd h (call_of_ne_never hu)
  · rw [CTy.of_hasErr] at h; cases h
  · exact (unit_same4 hu ht h).symm

/-- A must-destroy W₄ type is a W₂ type (a borrow is copy). -/
theorem call_tyW2_of_md {p : Program} {t : Ty} (ht : W4.tyW4 t = true) (hmd : W2.md p t = true) :
    W2.tyW2 t = true :=
  tyW2_of_tyW4 ht (by cases t <;> simp_all [W2.md, W2.isRefTy])

/-- An operand of borrow type, held pending while the operands after it, atomic (`W4.argsOkTs`),
are checked above it as below it (`chkArgs_pend`; they abort nowhere, `chkArgs_atoms`), then
released while what its origins reach is alive. -/
theorem call_chkArgs_ref {p : Program} {C : W2.Cert} {Γ : W2.Ctx} {done : List Ty} {t : Ty}
    {ts : List Ty} {a : Expr} {as : List Expr} {o : W2.Out} {Γ' : W2.Ctx} {arr : List W2.Arr}
    {dead : Bool} {aos : List W2.Node} (ho : W2.chk p C Γ a = some o)
    (hab : (o.ab && W2.anyMd p done) = false) (hn : o.ty ≠ .never) (hot : o.ty = t)
    (hr : W2.isRefTy t = true) (hat : W4.atomsTs ts as = true)
    (hb : KW.Soundness.Ctx.Bnd o.ctx)
    (hch : W2.chkArgs p C o.ctx (done ++ [t]) ts as = some (Γ', arr, dead, aos))
    (hal : dead = false → Γ'.alive p o.os = true) :
    arr = [] ∧ W2.chkArgs p C Γ done (t :: ts) (a :: as) = some (Γ', o.arr, dead, o.os ++ aos) := by
  have harr : arr = [] := (KW.Soundness.chkArgs_atoms as hat hb hch).1
  subst harr
  have hpend := KW.Soundness.chkArgs_pend (p := p) (C := C)
    [("", W2.Entry.ref ⟨t, o.os, false, true⟩)] (by simp) as (done := done ++ [t]) hat hb
  rw [hch] at hpend
  simp only [Option.map_some, List.singleton_append] at hpend
  have hn' : t ≠ .never := hot ▸ hn
  refine ⟨rfl, ?_⟩
  cases dead with
  | true => simp [W2.chkArgs, ho, hab, hot, hr, hn', hpend]
  | false => simp [W2.chkArgs, ho, hab, hot, hr, hn', hpend, hal rfl]

/-- ν maps only to bound locals. -/
theorem nuOf_locIds : ∀ {Γ : W2.Ctx} {bs : List (String × Binding)} {n j : Nat},
    nuOf bs Γ n = some j → j ∈ locIds bs
  | [], _, _, _, h => by simp [nuOf] at h
  | (y, _) :: Γ, bs, n, j, h => by
    by_cases hy : y = "self"
    · simp only [nuOf, hy, ↓reduceIte] at h
      split at h
      · cases h
      · exact nuOf_locIds h
    · rcases bs with _ | ⟨⟨_, _ | _⟩, bs⟩
      · simp [nuOf, hy] at h
      · simp only [nuOf, hy, ↓reduceIte] at h
        split at h
        · cases h; simp [locIds]
        · exact List.mem_cons_of_mem _ (nuOf_locIds h)
      · simp only [nuOf, hy, ↓reduceIte] at h
        split at h
        · cases h
        · simp only [locIds]; exact nuOf_locIds h

/-- `Ctx.GLe` keeps the names. -/
theorem call_gle_names {p : Program} : ∀ {Γ Δ : W2.Ctx}, call_GLe p Γ Δ → Γ.map (·.1) = Δ.map (·.1)
  | [], [], _ => rfl
  | (x, _) :: Γ, (y, _) :: Δ, h => by
    obtain ⟨rfl, -, h⟩ := h
    simp [call_gle_names h]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem call_ent_some {Γ : W2.Ctx} {n : Nat} (h : n < Γ.length) : ∃ e, Γ.ent n = some e := by
  unfold W2.Ctx.ent
  have : n < Γ.reverse.length := by simpa using h
  exact ⟨_, by rw [List.getElem?_eq_getElem this]; rfl⟩


theorem ValNode.locNode {n : W2.Node} (h : ValNode n) : LocNode n := by
  cases n with
  | variant _ o => cases o <;> simp_all [ValNode, LocNode]
  | _ => simp_all [ValNode, LocNode]

/-- Every borrow entry of a related context, masked or not, has φ through `ν` (slice G: a masked
borrow keeps its origins' level map; only its `.stale` clause is loose). -/
theorem CorrN.refPhi {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {n j : Nat}
    {r : W2.RefE} (h : CorrN p s f G X ν cm bs Γ mk) (hns : ∀ b ∈ bs, b.1 ≠ "self")
    (hn : Γ.ent n = some (.ref r)) (hj : nuOf bs Γ n = some j) : ∃ b, PhiRef s f X ν j b r.os := by
  induction h with
  | nil => simp [W2.Ctx.ent] at hn
  | @loc _ y id t o bs' Γ' mk' _ _ _ _ _ _ ih | @masked _ y id t bs' Γ' mk' _ _ _ ih
  | @held _ y id t bs' Γ' mk' _ _ _ _ ih =>
    have hy : y ≠ "self" := hns _ (List.mem_cons_self ..)
    have hns' : ∀ b ∈ bs', b.1 ≠ "self" := fun b hb => hns b (List.mem_cons_of_mem _ hb)
    rcases Nat.lt_or_ge n Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_cons_lt hy hlt] at hj
      exact ih hns' hn hj
    · have := ent_lt hn
      obtain rfl : n = Γ'.length := by simp at this; omega
      rw [ent_cons_top] at hn; cases hn
  | @cap _ _ y ci _ bs' Γ' mk' _ _ _ _ ih | @inst _ _ y ci _ bs' Γ' mk' _ _ _ _ _ _ _ ih =>
    have hy : y ≠ "self" := hns _ (List.mem_cons_self ..)
    have hns' : ∀ b ∈ bs', b.1 ≠ "self" := fun b hb => hns b (List.mem_cons_of_mem _ hb)
    rcases Nat.lt_or_ge n Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_cons_lt hy hlt] at hj
      exact ih hns' hn hj
    · have := ent_lt hn
      obtain rfl : n = Γ'.length := by simp at this; omega
      rw [ent_cons_top] at hn; cases hn
  | @self _ _ bs' Γ' mk' _ _ _ ih | @selfS _ _ _ _ bs' Γ' mk' _ _ _ _ ih =>
    rcases Nat.lt_or_ge n Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_self_lt hlt] at hj
      exact ih hns hn hj
    · have := ent_lt hn
      obtain rfl : n = Γ'.length := by simp at this; omega
      rw [ent_cons_top] at hn; cases hn
  | @ref _ y id r' b bs' Γ' mk' _ _ _ hφ _ ih =>
    have hy : y ≠ "self" := hns _ (List.mem_cons_self ..)
    have hns' : ∀ b ∈ bs', b.1 ≠ "self" := fun b hb => hns b (List.mem_cons_of_mem _ hb)
    rcases Nat.lt_or_ge n Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_cons_lt hy hlt] at hj
      exact ih hns' hn hj
    · have := ent_lt hn
      obtain rfl : n = Γ'.length := by simp at this; omega
      rw [ent_cons_top] at hn; rw [nuOf_top hy] at hj
      cases hn; cases hj
      exact ⟨b, hφ⟩

/-- `corr_reach_any` under any mask (slice G): a masked borrow entry's origins map through `nuOf` as an
unmasked one's. The path goes through bound locals only, so it is in the reach of any flow `f'`
that keeps their origins. -/
theorem corr_reach_any {p : Program} {s : St} {f f' : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {os : List W2.Node} {W : List Nat}
    (h : Corr p s f G cm bs Γ mk) (hns : ∀ b ∈ bs, b.1 ≠ "self")
    (hf' : ∀ j ∈ locIds bs, f'.orig j = f.orig j)
    (hos : ∀ n, W2.Node.loc n ∈ os → ∃ j, nuOf bs Γ n = some j ∧ j ∈ W) :
    ∀ n, W2.Node.loc n ∈ Γ.reach os → ∃ j, nuOf bs Γ n = some j ∧ j ∈ f'.reach W := by
  intro n hn
  refine KW.Soundness.Ctx.reachF_ind
    (fun o => ∀ n, o = .loc n → ∃ j, nuOf bs Γ n = some j ∧ j ∈ f'.reach W) ?_ _ _ ?_ _ hn n rfl
  · intro m r hm he o ho n' hn'
    subst hn'
    obtain ⟨j, hj, hjw⟩ := hm m rfl
    obtain ⟨_, hφ⟩ := CorrN.refPhi h hns he hj
    obtain ⟨j', hj', ho'⟩ := hφ.2.2.1 n' (.inl ho)
    exact ⟨j', hj', Flow.reach_closed hjw (by rw [hf' j (nuOf_locIds hj)]; exact ho')⟩
  · intro o ho n' hn'
    subst hn'
    obtain ⟨j, hj, hjw⟩ := hos n' ho
    exact ⟨j, hj, Flow.reach_start hjw⟩

/-- What alive value origins reach in a related context is a value node (slice G: under any mask,
check₂'s aliveness excludes a killed borrow's `.stale`). -/
theorem corr_reach_val_alive {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {os : List W2.Node}
    (h : Corr p s f G cm bs Γ mk) (hos : ∀ n ∈ os, ValNode n) (hal : Γ.alive p os = true) :
    ∀ n ∈ Γ.reach os, ValNode n := by
  have hloc := h.locCtx
  intro o ho
  have hl : LocNode o := by
    refine KW.Soundness.Ctx.reachF_ind (Γ := Γ) LocNode ?_ _ _
      (fun o ho => (hos o ho).locNode) o ho
    intro m r _ he o ho
    obtain ⟨y, hy⟩ := KW.Soundness.Ctx.ent_mem he
    rcases hloc _ hy with hold | ⟨r', he', hr'⟩ | ⟨i, he'⟩ | ⟨_, _, he'⟩
    · simp [W2.Entry.old] at hold
    · cases he'; exact hr' o ho
    · cases he'
    · cases he'
  have hs : o ≠ .stale := fun e => KW.Soundness.stale_not_alive hal (e ▸ ho)
  cases o with
  | stale => exact absurd rfl hs
  | variant _ v => cases v <;> simp_all [LocNode, ValNode]
  | _ => simp_all [LocNode, ValNode]

/-- `check₂`'s aliveness of a value's origins from weir's quiet `valueDeps` over what they map to
(S1b): every node the origins reach is a live local, a borrow or outside the unit. Every level
they reach is unmasked (slice G: so related as a local or a borrow whose `.stale` is exempt only
as a dead holder's, G2 (c), and the quiet reach holds no dead local). The reach may be on any flow
`f'` that keeps the bound locals' origins (`release` clears only its operands'). -/
theorem corr_alive_os {p : Program} {s : St} {f f' : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {os : List W2.Node} {W : List Nat}
    (h : Corr p s f G cm bs Γ mk) (hns : ∀ b ∈ bs, b.1 ≠ "self")
    (hM : ∀ m, W2.Node.loc m ∈ Γ.reach os → maskAt mk m = false)
    (hos : ∀ n ∈ os, ValNode n) (hφ : ∀ n, LvIn n os → ∃ j, nuOf bs Γ n = some j ∧ j ∈ W)
    (hf' : ∀ j ∈ locIds bs, f'.orig j = f.orig j)
    (hq : ∀ j ∈ f'.reach W, DeadF p s f j = false) : Γ.alive p os = true := by
  have hr := corr_reach_any h hns hf' fun n hn => hφ n (.inl hn)
  have hloc := h.locCtx
  have key : ∀ o ∈ Γ.reach os, o ∈ Γ.reach os ∧ LocNode o ∧ o ≠ .stale ∧
      ∀ m, o = .variant m none → ∃ j, nuOf bs Γ m = some j := by
    refine KW.Soundness.Ctx.reachF_ind (Γ := Γ)
      (fun o => o ∈ Γ.reach os ∧ LocNode o ∧ o ≠ .stale ∧
        ∀ m, o = .variant m none → ∃ j, nuOf bs Γ m = some j) ?_ _ _
      fun o ho => ⟨KW.Soundness.Ctx.reachF_self _ _ _ ho, by
        have := hos o ho
        cases o with
        | variant _ v => cases v <;> simp_all [ValNode, LocNode]
        | _ => simp_all [ValNode, LocNode], fun e => by
        subst e; exact absurd (hos _ ho) (by simp [ValNode]), fun m e => by
        subst e; obtain ⟨j, hj, -⟩ := hφ m (.inr ho); exact ⟨j, hj⟩⟩
    intro m r ⟨hm, _, _⟩ he o ho
    obtain ⟨j, hj, hjW⟩ := hr m hm
    have hφr : PhiRef s f (DeadH p s f) (nuOf bs Γ) j false r.os := by
      rcases CorrN.ent h hns he hj (hM m hm) with ⟨_, _, he', -⟩ | ⟨_, he', -⟩ |
        ⟨r', he', -, -, hφr⟩
      · cases he'
      · cases he'
      · cases he'; exact hφr
    refine ⟨KW.Soundness.Ctx.reach_closed hm he ho, ?_, ?_, ?_⟩
    · obtain ⟨y, hy⟩ := KW.Soundness.Ctx.ent_mem he
      rcases hloc _ hy with hold | ⟨r', he', hr'⟩ | ⟨i, he'⟩ | ⟨_, _, he'⟩
      · simp [W2.Entry.old] at hold
      · cases he'; exact hr' o ho
      · cases he'
      · cases he'
    · rintro rfl
      obtain ⟨k, hk, -, -, -, -, hd⟩ := hφr.2.2.2.1 rfl ho
      rw [hq k (Flow.reach_closed hjW (by rw [hf' j (nuOf_locIds hj)]; exact hk))] at hd
      cases hd
    · rintro m' rfl
      obtain ⟨k, hk, -⟩ := hφr.2.2.1 m' (.inr ho); exact ⟨k, hk⟩
  unfold W2.Ctx.alive
  rw [List.all_eq_true]
  intro o ho
  obtain ⟨-, hl, hs, hv⟩ := key o ho
  cases o with
  | ext | frame | variantOut => rfl
  | stale => exact absurd rfl hs
  | loc n =>
    obtain ⟨j, hj, hjr⟩ := hr n ho
    obtain ⟨e, he⟩ := call_ent_some (nuOf_lt hj)
    have hd := hq j hjr
    simp only [W2.Ctx.nodeOk, he]
    rcases corr_ent h hns he hj (hM n ho) with ⟨t, o, rfl, hlo, hown, hcp⟩ | ⟨t, rfl, -⟩ |
      ⟨r', rfl, -⟩
    · obtain ⟨hty, hk⟩ := LocOK.getD hlo
      simp only [DeadF, hty, hk, LKind.isNode, Bool.false_or, Bool.and_eq_false_iff,
        Bool.not_eq_eq_eq_not, Bool.not_false] at hd
      rcases hd with hg | hc
      · simp [hown.1 hg]
      · rw [← copy_of p t hlo.choose_spec.2.2.2] at hc; simp [hc]
    · rfl
    · rfl
  | variant n v =>
    cases v with
    | none =>
      obtain ⟨j, hj⟩ := hv n rfl
      simpa [W2.Ctx.nodeOk] using nuOf_lt hj
    | some _ => exact absurd hl (by simp [LocNode])
  | _ => first | exact absurd hl (by simp [LocNode]) | simp [W2.Ctx.nodeOk]

/-- `check₂`'s operand loop, completing, leaves every borrow operand's origins alive in its final
context (each one's `alive` check, the atomic operands after it checked past its pending entry as
below it, `chkArgs_pend`). -/
theorem call_chkArgs_alive {p : Program} {C : W2.Cert} (hf : KW.Soundness.Frag p) :
    ∀ (es : List Expr) {Γ : W2.Ctx} {done ts : List Ty} {Γ' : W2.Ctx} {arr : List W2.Arr}
      {aos : List W2.Node},
      W2.chkArgs p C Γ done ts es = some (Γ', arr, false, aos) →
      W4.argsOkTs ts es = true → W4.argsIns (W4.sigOf p) es = true → KW.Soundness.Ctx.Bnd Γ →
      Γ'.alive p aos = true
  | [], Γ, done, ts, Γ', arr, aos, h, _, _, _ => by
    cases ts with
    | nil =>
      simp only [W2.chkArgs, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -, rfl⟩ := h
      simp [W2.Ctx.alive, reach_nil]
    | cons => simp [W2.chkArgs] at h
  | e :: es, Γ, done, ts, Γ', arr, aos, h, hok, hA, hb => by
    cases ts with
    | nil => simp [W2.chkArgs] at h
    | cons t ts =>
      simp only [W4.argsIns, Bool.and_eq_true] at hA
      simp only [W2.chkArgs] at h
      split at h
      · contradiction
      rename_i o ho
      obtain ⟨b1, -⟩ := KW.Soundness.chk_bnd hf e ho hA.1 hb
      split at h
      · contradiction
      split at h
      · simp at h
      split at h
      · contradiction
      split at h
      · rename_i hr
        simp only [W4.argsOkTs, hr, ite_true] at hok
        rw [show ((("", W2.Entry.ref ⟨t, o.os, false, true⟩) :: o.ctx) : W2.Ctx) =
            [("", W2.Entry.ref ⟨t, o.os, false, true⟩)] ++ o.ctx from rfl,
          KW.Soundness.chkArgs_pend _ (by simp) es hok b1] at h
        cases hr' : W2.chkArgs p C o.ctx (done ++ [t]) ts es with
        | none => simp [hr'] at h
        | some r' =>
          obtain ⟨Γ2, arr2, dead2, os2⟩ := r'
          simp only [hr', Option.map_some, List.singleton_append] at h
          split at h
          · rename_i hal
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, rfl, rfl⟩ := h
            simp only [Bool.false_or] at hal
            exact KW.Soundness.Ctx.alive_append hal
              (call_chkArgs_alive hf es hr' (KW.Soundness.atomsTs_argsOkTs hok) hA.2 b1)
          · contradiction
      · rename_i hnref
        split at h
        · contradiction
        · rename_i Γ2 ab dead os hr
          simp only [W4.argsOkTs, ite_eq_right hnref] at hok
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl, rfl⟩ := h
          exact call_chkArgs_alive hf es hr hok hA.2 b1

/-! ## The loop invariant -/

structure call_SInv (p : Program) (C : W2.Cert) (cm : Int) (mk : List Bool) (s0 : St) (Γ0 : W2.Ctx)
    (ng : Prop) (s : St) (Γk : W2.Ctx) (done : List Ty) (e : Check.Eff) (arrPre : List W2.Arr) : Prop where
  lr : call_LR p s0 s
  inv : Inv p C s Γk cm mk
  gle : call_GLe p Γk Γ0
  md : W2.anyMd p done = true → ∃ id ∈ s.ctx.pending, s.flow.get id = true ∧
    Check.mustDestroy p (s.ctx.locals.getD id default).ty = true ∧ lvlOf s id = s.ctx.level
  arr : call_ArrF p C cm mk s0 Γ0 ng s e arrPre

/-- W₂ rejects an aborting operand after a must-destroy one; weir's R-Edge sees it pending. -/
theorem call_noMd {p : Program} {C : W2.Cert} {cm : Int} {mk : List Bool} {s0 s s2 : St} {Γ0 Γk : W2.Ctx}
    {ng : Prop} {done : List Ty} {e : Check.Eff} {arrPre : List W2.Arr} {o : W2.Out} {i : Check.Info}
    (hS : call_SInv p C cm mk s0 Γ0 ng s Γk done e arrPre) (hp : Post p C s Γk cm mk o i s2)
    (hab : o.ab = true) : W2.anyMd p done = false := by
  cases hmd : W2.anyMd p done
  · rfl
  obtain ⟨id, hid, ho, hmd', hlv⟩ := hS.md hmd
  obtain ⟨r, hr⟩ : ∃ r, r ∈ o.arr := by
    cases h : o.arr with
    | nil => simp [W2.Out.ab, h] at hab
    | cons r _ => exact ⟨r, by simp⟩
  obtain ⟨t, hn, _⟩ := hp.eff r hr
  have hle := call_nameLv_le hS.inv (fun hs => by
    obtain ⟨cl, h1, h2, _⟩ := hp.selfOk r hr hs; exact ⟨cl, h1, h2⟩) hn
  have := hp.pend r hr t (.inl hn) id hid (by rw [hlv]; have := hS.inv.lvl; omega) ho
  rw [hmd'] at this; cases this

theorem call_corr_LR {p : Program} {s s' : St} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx}
    {mk : List Bool} (h : Corr p s s.flow (Guarded s) cm bs Γ mk) (hl : call_LR p s s')
    (hbs : ∀ id ∈ locIds bs, id < s.ctx.locals.size)
    (hf : ∀ id < s.ctx.locals.size, s'.flow.get id = s.flow.get id) (hk : OKeep s s.flow s'.flow) :
    Corr p s' s'.flow (Guarded s') cm bs Γ mk :=
  corr_G (fun id h => (call_guarded_eq hl.guards id).mp h)
    (corr_ext hl.locals hl.clause hl.frame (hb := call_hb hl.scopes) (hh := hl.hdr)
      (CorrN.X_mono_loc (fun i hi hd => hd.keep
          (fun k hk' j hj => hk k j (hk'.elim (fun e => e ▸ hbs i hi) id) hj)
          (fun j hj h0 => by rw [hf j hj]; exact h0))
        (corr_flow_other h (fun id hid => hf id (hbs id hid)) hk
          fun _ _ h => h.flow (FieldOwnKeep.of_lt hf))))

set_option maxHeartbeats 4000000 in
/-- One operand `chk` types as its parameter: the invariant moves on. -/
theorem call_step {p : Program} {C : W2.Cert} {cm : Int} {mk : List Bool} {s0 s s2 s3 : St}
    {Γ0 Γk : W2.Ctx} {ng : Prop} {done : List Ty} {e : Check.Eff} {arrPre : List W2.Arr} {o : W2.Out}
    {i : Check.Info} {t : Ty} {line : Nat} (hw0 : WInv p s0)
    (hS : call_SInv p C cm mk s0 Γ0 ng s Γk done e arrPre) (hp : Post p C s Γk cm mk o i s2)
    (hao : ng → ∀ r ∈ o.arr, ∀ t, ALv s r.cap r.ops t → t ∉ s.ctx.withs → r.ctx.abortFree p = true)
    (hgo : call_GLe p o.ctx Γk)
    (ht : W4.tyW4 t = true) (hot : o.ty = t)
    (h3 : call_LR p s2 s3 ∧ WInv p s3 ∧ (∀ id, id < s2.ctx.locals.size → s3.flow.get id = s2.flow.get id) ∧
      s3.flow.dead = s2.flow.dead ∧ s3.aborted = s2.aborted ∧
      (i.ty.plain = false → s3 = call_holdSt s2 i.ty i.origins line) ∧ (i.ty.plain = true → s3 = s2))
    (hf2 : FrLive s → FrLive s2) :
    call_SInv p C cm mk s0 Γ0 ng s3 o.ctx (done ++ [t]) (e.join i.eff) (arrPre ++ o.arr) := by
  obtain ⟨hl3, hw3, hf3, hd3, ha3, hpl, hpl'⟩ := h3
  have hne : o.ty ≠ .never := by rw [hot]; intro h; subst h; simp [W4.tyW4, W2.tyW2] at ht
  obtain ⟨hc2, hd2, hty, hw2t⟩ := hp.ok hne
  have hc := hp.ctl
  have hl2 : call_LR p s s2 := call_LR.of_ctl hc
  have hl02 : call_LR p s0 s2 := hS.lr.trans hl2
  have hl03 : call_LR p s0 s3 := hl02.trans hl3
  have hbsz : ∀ id ∈ locIds (binds s.ctx), id < s2.ctx.locals.size := fun id hid =>
    Nat.lt_of_lt_of_le (hS.inv.winv.bindSz id hid) hc.locals.size
  -- the pending operands of `s` stay pending, owned, of the same type
  have hpend : ∀ id ∈ s.ctx.pending, id ∈ s3.ctx.pending ∧ s3.flow.get id = s.flow.get id ∧
      s3.ctx.locals.getD id default = s.ctx.locals.getD id default ∧ lvlOf s3 id = lvlOf s id := by
    intro id hid
    have hsz := hS.inv.winv.pendSz id hid
    obtain ⟨news, hpn, _⟩ := hl3.pending
    refine ⟨by rw [hpn, hc.pending]; exact List.mem_append_right _ hid, ?_, ?_, ?_⟩
    · rw [hf3 id (Nat.lt_of_lt_of_le hsz hc.locals.size), hc.pend id hid]
    · exact LocExt.getD (hc.locals.trans hl3.locals) hsz
    · exact LocExt.lvl (hc.locals.trans hl3.locals) hsz
  refine ⟨hl03, ?_, call_gle_trans hgo hS.gle, ?_, ?_⟩
  · refine call_inv_step hS.inv (hl2.trans hl3) hw3 ?_ (by rw [hd3]; exact hd2) hgo ?_
      fun h => FrLive.of_eq hl3.frame (fun fr hfr => hf3 fr (hp.winv.frame fr hfr).1) ha3 (hf2 h)
    · have hk3 : OKeep s2 s2.flow s3.flow := by
        cases hpt : i.ty.plain
        · rw [hpl hpt]; exact call_hold_oKeep s2 i.ty i.origins line
        · rw [hpl' hpt]; exact OKeep.refl s2 s2.flow
      exact call_corr_LR (call_corrX_nil hc2) hl3 hbsz hf3 hk3
    · intro id hid
      cases hpt : i.ty.plain
      · rw [hpl hpt] at hid ⊢
        rcases List.mem_cons.mp hid with rfl | hid
        · exact ⟨⟨"pending", .pending, i.ty, s2.ctx.level, line⟩, by simp [call_holdSt], rfl⟩
        · obtain ⟨l, hl, hk⟩ := hS.inv.pendK id (by rw [← hc.pending]; exact hid)
          exact ⟨l, by simp only [call_holdSt, Array.getElem?_push]; rw [ite_eq_right (by
            have := hw3; have := hS.inv.winv.pendSz id (by rw [← hc.pending]; exact hid)
            have := hc.locals.size; omega)]; exact hc.locals.same id l hl, hk⟩
      · rw [hpl' hpt] at hid ⊢
        obtain ⟨l, hl, hk⟩ := hS.inv.pendK id (by rw [← hc.pending]; exact hid)
        exact ⟨l, hc.locals.same id l hl, hk⟩
  · intro hmd
    simp only [W2.anyMd, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true] at hmd
    rcases hmd with hmd | hmd
    · obtain ⟨id, hid, ho, hm, hlv⟩ := hS.md hmd
      obtain ⟨h1, h2, h3', h4⟩ := hpend id hid
      refine ⟨id, h1, by rw [h2]; exact ho, by rw [h3']; exact hm, ?_⟩
      rw [h4, hlv, hl3.level, hc.level]
    · have ht2 := call_tyW2_of_md ht hmd
      have hpt : i.ty.plain = false := by rw [hty, hot]; exact call_md_plain ht2 hmd
      have e3 := hpl hpt
      subst e3
      refine ⟨s2.ctx.locals.size, List.mem_cons_self, by simp [call_hold_get], ?_, ?_⟩
      · simp only [call_holdSt, call_getD_push, ite_true]
        rw [hty, hot, ← md_of p t (.inl ht2)]; exact hmd
      · rw [call_hold_lvl, ite_eq_left rfl]; rfl
  · exact ((hS.arr.lr (call_LR.of_ctl hc)).lr hl3).eff_mono (effLe_join_left _ _) |>.append
      ((call_ArrF.of_post hw0 hS.lr hS.gle hp hao).lr hl3 |>.eff_mono (effLe_join_right _ _))

theorem call_arr_step {p : Program} {C : W2.Cert} {cm : Int} {mk : List Bool} {s0 s s2 s3 : St}
    {Γ0 Γk : W2.Ctx} {ng : Prop} {done : List Ty} {e : Check.Eff} {arrPre : List W2.Arr} {o : W2.Out}
    {i : Check.Info} (hw0 : WInv p s0) (hS : call_SInv p C cm mk s0 Γ0 ng s Γk done e arrPre)
    (hp : Post p C s Γk cm mk o i s2) (hl3 : call_LR p s2 s3)
    (hao : ng → ∀ r ∈ o.arr, ∀ t, ALv s r.cap r.ops t → t ∉ s.ctx.withs → r.ctx.abortFree p = true) :
    call_ArrF p C cm mk s0 Γ0 ng s3 (e.join i.eff) (arrPre ++ o.arr) :=
  ((hS.arr.lr (call_LR.of_ctl hp.ctl)).lr hl3).eff_mono (effLe_join_left _ _) |>.append
    ((call_ArrF.of_post hw0 hS.lr hS.gle hp hao).lr hl3 |>.eff_mono (effLe_join_right _ _))

/-- The static conditions an operand meets. -/
def call_ArgOK (_p : Program) (_C : W2.Cert) (n : Nat) (s0 : St) (Γ0 : W2.Ctx) (mk : List Bool)
    (a : Expr) : Prop :=
  3 * wd a < n ∧ codeS1 a = true ∧ synOK a = true ∧ Vis Γ0 mk a ∧
    (s0.ctx.guards = [] ∨ noGuard a = true)

theorem call_step_cg {p : Program} {C : W2.Cert} {n : Nat} {cm : Int} {mk : List Bool} {s0 : St}
    {Γ0 : W2.Ctx} (hGE : GoodE p C n) (hCE : CtlE p n) (hi0 : Inv p C s0 Γ0 cm mk) {a : Expr}
    (ha : call_ArgOK p C n s0 Γ0 mk a) :
    ∀ nm s1, call_LR p s0 s1 → WInv p s1 → QS (Check.withLater nm (Check.chkExpr n a)) s1 fun i s2 =>
      Ctl p s1 s2 ∧ WInv p s2 ∧ Keep (W2.fv a) s1 s2 ∧
        i.ty.hasErr = false :=
  fun _ _ hl hw1 =>
    have hgs : GSyn _ a := GSyn.mk' hl.guards ha.2.2.1 ha.2.2.2.2
    qs_mono (qs_and (call_later_ctl (fr_chkExpr' n a) (hCE a) ha.2.1 hw1 hgs)
    (call_later_good (fr_chkExpr' n a) (hGE a ha.1) ha.2.1 ha.2.2.1 hw1 hgs (call_glob_LR hi0.glob hl)
      (call_capScope_LR hi0.capScope hl) (call_bindTy_LR hi0.bindTy hi0.winv hl)))
    fun _ _ ⟨⟨a1, a2, a3, _⟩, a4⟩ => ⟨a1, a2, a3, a4⟩

/-- The operands after one `chk` stops at (frame only, and their pairs). -/
theorem call_rest {p : Program} {C : W2.Cert} {n : Nat} {extra : List String} {cm : Int}
    {mk : List Bool} {s0 s3 : St} {Γ0 : W2.Ctx} (hGE : GoodE p C n) (hCE : CtlE p n)
    (hi0 : Inv p C s0 Γ0 cm mk) {xs : List Expr}
    {acc : Check.Eff × List CTy × List (List Nat) × List Check.Owner × List Expr}
    (hacc : acc.2.2.2.2 = xs) (hA : ∀ a ∈ xs, call_ArgOK p C n s0 Γ0 mk a) (hl : call_LR p s0 s3)
    (hw : WInv p s3) :
    QS (forIn xs acc (call_body n extra)) s3 fun r s' => call_LR p s3 s' ∧ WInv p s' ∧
      Keep (W2.fvs xs) s3 s' ∧ ∃ is : List Check.Info, is.length = xs.length ∧
        (∀ q ∈ xs.zip is, q.2.ty.hasErr = false) ∧
        r.2.1 = acc.2.1 ++ is.map (·.ty) ∧ EffLe acc.1 r.1 :=
  call_loop_ctl hw xs acc s3 hacc
    (fun a ha nm s1 hl1 hw1 => call_step_cg hGE hCE hi0 (hA a ha) nm s1 (hl.trans hl1) hw1)
    (fun _ ha => call_mem_fv ha) (call_LR.refl p s3) hw (Keep.refl _ s3)

/-- An operand typed `!` ends `W2.chkArgs` dead, whatever its parameter's type. -/
theorem call_chkArgs_never {p : Program} {C : W2.Cert} {Γ : W2.Ctx} {done : List Ty} {t : Ty}
    {ts : List Ty} {a : Expr} {as : List Expr} {o : W2.Out} (ho : W2.chk p C Γ a = some o)
    (hab : (o.ab && W2.anyMd p done) = false) (hn : o.ty = .never) :
    W2.chkArgs p C Γ done (t :: ts) (a :: as) = some (o.ctx, o.arr, true, []) := by
  simp [W2.chkArgs, ho, hab, hn]

theorem call_chkArgs_cons {p : Program} {C : W2.Cert} {Γ : W2.Ctx} {done : List Ty} {t : Ty}
    {ts : List Ty} {a : Expr} {as : List Expr} {o : W2.Out} (ho : W2.chk p C Γ a = some o)
    (hab : (o.ab && W2.anyMd p done) = false) (hnr : W2.isRefTy t = false) :
    W2.chkArgs p C Γ done (t :: ts) (a :: as) =
      if o.ty = .never then some (o.ctx, o.arr, true, [])
      else if o.ty ≠ t then none
      else (W2.chkArgs p C o.ctx (done ++ [t]) ts as).map
        fun r => (r.1, o.arr ++ r.2.1, r.2.2.1, r.2.2.2) := by
  simp only [W2.chkArgs, ho, hab, hnr, Bool.false_eq_true, ite_false]
  split
  · rfl
  split
  · rfl
  cases W2.chkArgs p C o.ctx (done ++ [t]) ts as <;> rfl

/-- The stack where the operand loop has run from `s0` (`call_LR`: pending operands only grow),
the W₂ context refined. -/
theorem GH.lr {p : Program} {C : W2.Cert} {s0 s : St} {Γ0 Γ : W2.Ctx} {mk : List Bool}
    {ng ng' : Bool} {g g' : Nat} (h : GH p C s0 Γ0 mk ng g) (hl : call_LR p s0 s)
    (hle : call_GLe p Γ Γ0) (hf : g ≤ g')
    (hn : ng = true → ng' = true) : GH p C s Γ mk ng' g' := by
  obtain ⟨news, hpe, _⟩ := hl.pending
  have h1 : GH p C s ([] ++ Γ0) ([] ++ mk) ng g :=
    h.extend (xs := []) (ws := []) (by rw [hl.scopes]; rfl) (by rw [hl.withs]; rfl)
      (fun _ _ _ h => nomatch h) hpe (by rw [hl.level]; exact Int.le_refl _) hl.locals hl.frame
      hl.clause hl.keeps.known hl.guards rfl rfl (fun _ h => nomatch h) (Nat.le_refl _) id
  exact h1.ctl (Ctl.refl p s) hle hf hn

theorem call_argsOk_tail {t : Ty} {ts : List Ty} {a : Expr} {as : List Expr}
    (h : W4.argsOkTs (t :: ts) (a :: as) = true) : W4.argsOkTs ts as = true := by
  cases hr : W2.isRefTy t
  · simpa [W4.argsOkTs, hr] using h
  · exact KW.Soundness.atomsTs_argsOkTs (by simpa [W4.argsOkTs, hr] using h)

/-- What the operand loop gives `SimA`'s `PhiOs` (decision 2482, S1b): the held origins extend
`oss0`, every `.frame` among check₂'s pending origins, and the local `ν` maps every `.loc` (or
`.variant _ none`, S2) one to, is
in a held borrow operand's origins (`HeldWit`), and an `.ext` among them lies outside any clause. -/
def call_PhiW (p : Program) (s0 s : St) (oss0 : List (List Nat))
    (r : Check.Eff × List CTy × List (List Nat) × List Check.Owner × List Expr) (aos : List W2.Node)
    (ν : Nat → Option Nat) : Prop :=
  (∃ Y, r.2.2.1 = oss0 ++ Y) ∧
    (W2.Node.frame ∈ aos → ∃ fr, s.ctx.frame = some fr ∧ HeldWit p s0 s r.2.1 r.2.2.1 fr) ∧
    (W2.Node.ext ∈ aos → s.ctx.clause = none) ∧
    (∀ n, LvIn n aos → ∃ j, ν n = some j ∧ HeldWit p s0 s r.2.1 r.2.2.1 j) ∧
    (W2.Node.variantOut ∈ aos → OutK s)

/-- Weir's quiet held dependencies after the loop (`chkArgs`' `valueDeps` of the held origins,
S1b): no local they reach is dead, on the flow `release` leaves, which keeps the locals older than
the call's and clears the origins of its operands' pending locals. -/
def call_Deps (s0 s : St) (r : Check.Eff × List CTy × List (List Nat) × List Check.Owner × List Expr) :
    Prop :=
  ∃ f : Flow, (∀ id, id < s0.ctx.locals.size → f.orig id = s.flow.orig id) ∧
    ∀ o ∈ Check.heldOrigins s.prog s.flow r.2.1 r.2.2.1 (newPend s0 s), ∀ x ∈ f.reach o,
      DeadF s.prog s s.flow x = false

theorem call_hasGuardL_mem : ∀ {es : List Expr}, hasGuardL es = false → ∀ e ∈ es, hasGuard e = false
  | [], _, _, h => nomatch h
  | e :: es, h, x, hx => by
    simp only [hasGuardL, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact call_hasGuardL_mem h.2 x hx

theorem call_bfreeL_mem : ∀ {es : List Expr}, bfreeL es = true → ∀ e ∈ es, bfree e = true
  | [], _, _, h => nomatch h
  | e :: es, h, x, hx => by
    simp only [bfreeL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact call_bfreeL_mem h.2 x hx

theorem call_codesS1_of_mem : ∀ {es : List Expr}, (∀ e ∈ es, codeS1 e = true) → codesS1 es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [codesS1, Bool.and_eq_true]
    exact ⟨h e List.mem_cons_self, call_codesS1_of_mem fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- The operands pushed since `s0` after `hold` of one more (decision 2482). -/
theorem call_newPend_hold {s0 s s2 s3 : St} {t : CTy} {os : List Nat} {line : Nat}
    (h0 : ∃ ns, s.ctx.pending = ns ++ s0.ctx.pending) (h2 : s2.ctx.pending = s.ctx.pending)
    (hpl : t.plain = false → s3 = call_holdSt s2 t os line) (hpl' : t.plain = true → s3 = s2) :
    newPend s0 s3 = newPend s0 s ++ (if t.plain then [] else [s2.ctx.locals.size]) := by
  obtain ⟨ns, hns⟩ := h0
  rw [newPend_eq hns]
  cases hp : t.plain
  · rw [hpl hp, newPend_eq (ns := s2.ctx.locals.size :: ns)
      (by show s2.ctx.locals.size :: s2.ctx.pending = _; rw [h2, hns]; rfl)]
    simp
  · rw [hpl' hp, newPend_eq (ns := ns) (by rw [h2, hns])]
    simp

set_option maxHeartbeats 8000000 in
/-- The operand loop against `W2.chkArgs` from the operands checked so far; the borrow operands it
holds witness check₂'s pending `.frame` and `.loc` origins (`call_PhiW`, decision 2482, S1b), which
weir's quiet held dependencies (`call_Deps`) keep alive. -/
theorem call_loop_sim {p : Program} {C : W2.Cert} {n : Nat} {extra : List String} {cm : Int}
    {mk : List Bool} {s0 : St} {Γ0 : W2.Ctx} {ng : Prop} (hSE : SimE p C n) (hGE : GoodE p C n)
    (hCE : CtlE p n) (hFE : FrE p n) (hi0 : Inv p C s0 Γ0 cm mk) {g0 : Nat} {ng0 : Bool}
    (hg0 : GH p C s0 Γ0 mk ng0 g0) (hng0 : ng0 = true → ng) {gi : Prop}
    (hgi0 : s0.ctx.guards ≠ [] → s0.ctx.clause ≠ none → gi) {gn : Prop}
    (hgn0 : s0.ctx.guards ≠ [] → gn) (hgnN : gn → NoSelfFin Γ0) :
    ∀ (xs : List Expr) (acc : Check.Eff × List CTy × List (List Nat) × List Check.Owner × List Expr) (s : St)
      (Γk : W2.Ctx) (done tsr : List Ty) (arrPre : List W2.Arr),
      acc.2.2.2.2 = xs → tsr.length = xs.length → tsr.all W4.tyW4 = true →
      W4.argsOkTs tsr xs = true →
      (∀ a ∈ xs, call_ArgOK p C n s0 Γ0 mk a) → (∀ a ∈ xs, W4.argsIn (W4.sigOf p) a = true) →
      (∀ a ∈ xs, g0 ≤ n - 3 * wd a) →
      (ng → ∀ a ∈ xs, noGuard a = true) → (∀ a ∈ xs, asgs a = []) →
      (∀ a ∈ xs, hasGuard a = true → s0.ctx.clause ≠ none → gi) → (∀ a ∈ xs, hasGuard a = true → gn) →
      (gi → ∀ a ∈ xs, bfree a = true) → (gi → ImmCtx Γk) →
      (s0.ctx.guards ≠ [] → ∀ a ∈ xs, Check.takesPayload a = false) → MaskCl Γk mk →
      call_SInv p C cm mk s0 Γ0 ng s Γk done acc.1 arrPre →
      acc.2.1.length = acc.2.2.1.length →
      (newPend s0 s).length = (acc.2.1.filter fun t => !t.plain).length →
      QS (forIn xs acc (call_body n extra)) s fun r s' =>
        call_LR p s s' ∧ WInv p s' ∧
        ∃ is : List Check.Info, is.length = xs.length ∧ r.2.1 = acc.2.1 ++ is.map (·.ty) ∧
          ((∀ q ∈ (tsr.map CTy.of).zip (is.map (·.ty)),
              q.2 = .never ∨ q.2.hasErr = true ∨ q.1.same q.2 = true) →
            call_Deps s0 s' r →
            ∃ Γ' arr dead aos, W2.chkArgs p C Γk done tsr xs = some (Γ', arr, dead, aos) ∧
              (dead = false → Corr p s' s'.flow (Guarded s') cm (binds s0.ctx) Γ' mk ∧
                s'.flow.dead = false ∧ is.map (·.ty) = tsr.map CTy.of ∧ (∀ n ∈ aos, ValNode n) ∧
                call_PhiW p s0 s' acc.2.2.1 r aos (nuOf (binds s0.ctx) Γ') ∧
                (W4.atomsTs tsr xs = true → ORen s s')) ∧
              call_ArrF p C cm mk s0 Γ0 ng s' r.1 (arrPre ++ arr)) := by
  have hw0 := hi0.winv
  intro xs
  induction xs with
  | nil =>
    intro acc s Γk done tsr arrPre _ hlen _ _ _ _ _ _ _ _ _ _ _ _ _ hS _ _
    cases tsr with
    | cons _ _ => simp at hlen
    | nil =>
    refine qs_pure ⟨call_LR.refl p s, hS.inv.winv, [], rfl, by simp, fun _ _ =>
      ⟨Γk, [], false, [], by simp [W2.chkArgs], fun _ => ⟨?_, hS.inv.live, rfl, by simp,
        ⟨⟨[], by simp⟩, by simp, by simp, by simp [LvIn], by simp⟩, fun _ => ORen.refl s⟩, by simpa using hS.arr⟩⟩
    rw [← call_binds_eq hS.lr.scopes]; exact hS.inv.corr
  | cons a xs ih =>
    intro acc s Γk done tsr arrPre hacc hlen htw hbl hA hai hgf hng hag hhg hgn hbf hΓi htp hmc hS hlo hnp
    obtain ⟨t, tsr', rfl⟩ : ∃ t tsr', tsr = t :: tsr' := by
      cases tsr with
      | nil => simp at hlen
      | cons t tsr' => exact ⟨t, tsr', rfl⟩
    simp only [List.all_cons, Bool.and_eq_true] at htw
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hAa := hA a List.mem_cons_self
    have hA' : ∀ b ∈ xs, call_ArgOK p C n s0 Γ0 mk b := fun b hb => hA b (List.mem_cons_of_mem _ hb)
    have hvisa : Vis Γk mk a := call_gle_vis hS.gle hAa.2.2.2.1
    have hgi : GImm s Γk mk (hasGuard a) (bfree a) (Check.takesPayload a) := by
      refine ⟨hmc, fun ⟨hh, hc⟩ => ?_, fun hg => htp (by rw [← hS.lr.guards]; exact hg) a List.mem_cons_self,
        fun h => (hgnN (h.elim (hgn a List.mem_cons_self)
          fun hg => hgn0 (by rw [← hS.lr.guards]; exact hg))).gle hS.gle⟩
      have hc0 : s0.ctx.clause ≠ none := by rw [← hS.lr.clause]; exact hc
      have hg : gi := by
        rcases hh with h | h
        · exact hhg a List.mem_cons_self h hc0
        · exact hgi0 (by rw [← hS.lr.guards]; exact h) hc0
      exact ⟨hbf hg a List.mem_cons_self, hΓi hg⟩
    rw [List.forIn_cons]
    refine qs_bind' (fr_call_body n extra a acc) (fun r => ?_) ?_
    · cases r
      · exact fr_pure _
      · exact fr_forIn fun a b => fr_call_body n extra a b
    unfold call_body
    have hsim := call_later_sim (names := Check.exprNamesList (List.drop 1 acc.2.2.2.2) ++ extra)
      (fr_chkExpr' n a) (hSE a hAa.1) hAa.2.1 hAa.2.2.1 (hai a List.mem_cons_self)
      (call_gle_vis hS.gle hAa.2.2.2.1) (AsgOK.of_nil (hag a List.mem_cons_self)) hgi hS.inv
      (hg0.lr hS.lr hS.gle (hgf a List.mem_cons_self) fun h => hng (hng0 h) a List.mem_cons_self)
    have hofx : QS (Check.withLater (Check.exprNamesList (List.drop 1 acc.2.2.2.2) ++ extra)
        (Check.chkExpr n a)) s fun _ s2 => W4.atomic a = true → ORen s s2 := by
      by_cases hat : W4.atomic a = true
      · exact qs_mono (qs_ofx (ofx_withLater _ (ofx_chkExpr_atom n a hat))) fun _ _ h _ => h
      · exact fun _ ha => absurd ha hat
    refine qs_bind' (fr_withLater _ (fr_chkExpr' n a)) (fun _ => by fr_tac)
      (qs_mono (qs_and (qs_and (qs_and hsim (call_step_cg hGE hCE hi0 hAa _ s hS.lr hS.inv.winv))
        (fr_later (fr_chkExpr' n a) (hFE a) hAa.2.1 hS.inv.winv
          (GSyn.mk' hS.lr.guards hAa.2.2.1 hAa.2.2.2.2))) hofx)
        fun i s2 ⟨⟨⟨⟨o, ho, hp, hao'⟩, _, _, _, _⟩, hf2⟩, hof2⟩ _ _ => ?_)
    qs_bindc; qs_noopc; intro _ _
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_hold hp.winv)
      fun _ s3 h3 _ _ => ?_)
    refine qs_pure ?_
    intro _ _
    dsimp only
    obtain ⟨hl3, hw3, hf3, hd3, ha3, hpl, hpl'⟩ := h3
    have hof3 : W4.atomic a = true → ORen s s3 := fun hat => by
      refine (hof2 hat).trans ?_
      cases hpt : i.ty.plain
      · rw [hpl hpt]; exact call_hold_oren _ _ _ _
      · rw [hpl' hpt]; exact ORen.refl _
    have hls3 : call_LR p s s3 := (call_LR.of_ctl hp.ctl).trans hl3
    have hl03 : call_LR p s0 s3 := hS.lr.trans hls3
    have hacc' : (acc.1.join i.eff, acc.2.1 ++ [i.ty], acc.2.2.1 ++ [i.origins],
        acc.2.2.2.1 ++ [i.owner], List.drop 1 acc.2.2.2.2).2.2.2.2 = xs := by simp [hacc]
    have hlo' : (acc.2.1 ++ [i.ty]).length = (acc.2.2.1 ++ [i.origins]).length := by simp [hlo]
    have hnp3 : (newPend s0 s3).length = ((acc.2.1 ++ [i.ty]).filter fun t => !t.plain).length := by
      rw [call_newPend_hold (let ⟨ns, h, _⟩ := hS.lr.pending; ⟨ns, h⟩) hp.ctl.pending hpl hpl',
        List.filter_append, List.length_append, List.length_append, hnp]
      cases h : i.ty.plain <;> simp [h]
    have hnab : (o.ab && W2.anyMd p done) = false := by
      cases hab : o.ab
      · rfl
      · simp [call_noMd hS hp hab]
    have hao : ng → ∀ r ∈ o.arr, ∀ t, ALv s r.cap r.ops t → t ∉ s.ctx.withs → r.ctx.abortFree p = true :=
      fun hg => hao' (hng hg a List.mem_cons_self)
    have harr3 := call_arr_step (e := acc.1) hw0 hS hp hl3 hao
    -- after an operand `chk` does not take further: frame only
    have rest : ∀ (P : Prop), (P → o.ty = .never) → QS (forIn xs (acc.1.join i.eff, acc.2.1 ++ [i.ty],
        acc.2.2.1 ++ [i.origins], acc.2.2.2.1 ++ [i.owner], List.drop 1 acc.2.2.2.2)
        (call_body n extra)) s3 fun r s' =>
        call_LR p s s' ∧ WInv p s' ∧ ∃ is : List Check.Info, is.length = (a :: xs).length ∧
          r.2.1 = acc.2.1 ++ is.map (·.ty) ∧
          (is.head? = some i) ∧
          (P → ∃ Γ' arr dead aos, W2.chkArgs p C Γk done (t :: tsr') (a :: xs) = some (Γ', arr, dead, aos) ∧
              (dead = false → Corr p s' s'.flow (Guarded s') cm (binds s0.ctx) Γ' mk ∧
                s'.flow.dead = false ∧ is.map (·.ty) = (t :: tsr').map CTy.of ∧
                (∀ n ∈ aos, ValNode n) ∧ call_PhiW p s0 s' acc.2.2.1 r aos (nuOf (binds s0.ctx) Γ') ∧
                (W4.atomsTs (t :: tsr') (a :: xs) = true → ORen s s')) ∧
              call_ArrF p C cm mk s0 Γ0 ng s' r.1 (arrPre ++ arr)) := by
      intro P hP
      refine qs_mono (call_rest hGE hCE hi0 hacc' hA' hl03 hw3)
        fun r s' ⟨hl', hw', hk', is, hlen', _, hty, hab'⟩ => ⟨hls3.trans hl', hw', i :: is,
          by simp [hlen'], by rw [hty]; simp, rfl, fun hPP => ?_⟩
      · have hnev := hP hPP
        refine ⟨o.ctx, o.arr, true, [], ?_, by simp, ?_⟩
        · rw [call_chkArgs_never ho hnab hnev]
        · exact (harr3.lr hl').eff_mono hab'
    by_cases hnev : o.ty = .never
    · refine qs_mono (rest (o.ty = .never) id) fun r s' ⟨h1, h2, is, h4, h5, _, h8⟩ =>
        ⟨h1, h2, is, h4, h5, fun _ _ => ?_⟩
      obtain ⟨Γ', arr, dead, aos, hch, hd, harr⟩ := h8 hnev
      exact ⟨Γ', arr, dead, aos, hch, hd, harr⟩
    obtain ⟨hc2, hd2, hty, hw2t, hφ⟩ := hp.ok hnev
    by_cases hot : o.ty = t
    · have hgo := call_chk_gle ho
      have hΓo : gi → ImmCtx o.ctx := fun hg =>
        (chk_imm (P := ImmNode) hi0.decl.inert hi0.cert.borrows a hAa.2.1 (hbf hg a List.mem_cons_self)
          (hΓi hg) hS.inv.corr.instIn ho).1
      have hmo := chk_maskCl hi0.frag.frag a hAa.2.1 (CorrN.len hS.inv.corr) hvisa hmc ho
      have hS3 := call_step hw0 hS hp hao hgo htw.1 hot ⟨hl3, hw3, hf3, hd3, ha3, hpl, hpl'⟩ hf2
      refine qs_mono (ih _ s3 o.ctx (done ++ [t]) tsr' (arrPre ++ o.arr) hacc' hlen htw.2
        (call_argsOk_tail hbl) hA' (fun b hb => hai b (List.mem_cons_of_mem _ hb))
        (fun b hb => hgf b (List.mem_cons_of_mem _ hb))
        (fun hg b hb => hng hg b (List.mem_cons_of_mem _ hb)) (fun b hb => hag b (List.mem_cons_of_mem _ hb))
        (fun b hb => hhg b (List.mem_cons_of_mem _ hb))
        (fun b hb => hgn b (List.mem_cons_of_mem _ hb))
        (fun hg b hb => hbf hg b (List.mem_cons_of_mem _ hb))
        hΓo (fun hg b hb => htp hg b (List.mem_cons_of_mem _ hb)) hmo.1 hS3 hlo' hnp3)
        fun r s' ⟨hl', hw', is, hlen', hty', hW⟩ => ⟨hls3.trans hl', hw', i :: is, by simp [hlen'],
          by rw [hty']; simp, fun hm hdeps => ?_⟩
      have hm' : ∀ q ∈ (tsr'.map CTy.of).zip (is.map (·.ty)),
          q.2 = .never ∨ q.2.hasErr = true ∨ q.1.same q.2 = true := fun q hq =>
        hm q (by simp only [List.map_cons, List.zip_cons_cons, List.mem_cons]; exact .inr hq)
      obtain ⟨Γ', arr, dead, aos, hch, hd, harr⟩ := hW hm' hdeps
      have hνo : nuOf (binds s0.ctx) Γ' = nuOf (binds s.ctx) o.ctx := by
        rw [call_binds_eq hS.lr.scopes]
        exact nuOf_names _ (call_gle_names (KW.Soundness.chkArgs_gle _ hch))
      cases hr : W2.isRefTy t
      · refine ⟨Γ', o.arr ++ arr, dead, aos, ?_, fun hd' => ?_, by rwa [List.append_assoc] at harr⟩
        · rw [call_chkArgs_cons ho hnab hr, ite_eq_right hnev, ite_eq_right (by simpa using hot), hch]; rfl
        · obtain ⟨c1, c2, c3, c4, ⟨⟨Y, hY⟩, c6, c7, c8, c9⟩, cO⟩ := hd hd'
          refine ⟨c1, c2, by simp [hty, hot, c3], c4, ⟨⟨i.origins :: Y, by rw [hY]; simp⟩, c6, c7, c8, c9⟩,
            fun hat => ?_⟩
          simp only [W4.atomsTs, Bool.and_eq_true] at hat
          exact (hof3 hat.1).trans (cO hat.2)
      · -- a borrow operand: the operands after it are atomic, checked above its pending
        -- entry as below it, so they need no relation over it; its origins, which its pending
        -- local holds (`hold`, then atomic operands keep every origin but a loan, `ORen`: the
        -- frame node and bound locals are no loans), weir's held dependencies keep alive
        have hat : W4.atomsTs tsr' xs = true := by simpa [W4.argsOkTs, hr] using hbl
        obtain ⟨u, rfl⟩ : ∃ u, t = .ref u := by
          cases t <;> first | exact ⟨_, rfl⟩ | (simp [W2.isRefTy] at hr; done) |
            simp [W4.tyW4, W2.tyW2] at htw
        have hpl0 : i.ty.plain = false := by rw [hty, hot]; rfl
        have hcb : Check.carriesBorrow p i.ty = true := by rw [hty, hot]; rfl
        have e3 := hpl hpl0
        have hos : ∀ {x}, x ∈ o.os → x ∈ W2.tyOs o.ty o.os := fun hx => by
          simp only [W2.tyOs, hot, hr, ite_true]; exact hx
        obtain ⟨ns, hns, -⟩ := hS.lr.pending
        obtain ⟨ns', hns', -⟩ := hl'.pending
        have hp3 : s3.ctx.pending = s2.ctx.locals.size :: s.ctx.pending := by
          rw [e3]; show s2.ctx.locals.size :: s2.ctx.pending = _; rw [hp.ctl.pending]
        have hnew : newPend s0 s' = ns.reverse ++ s2.ctx.locals.size :: ns'.reverse := by
          rw [newPend_eq (ns := ns' ++ s2.ctx.locals.size :: ns) (by rw [hns', hp3, hns]; simp)]
          simp
        have hsz3 : s2.ctx.locals.size < s3.ctx.locals.size := by rw [e3]; simp [call_holdSt]
        -- the frame node and bound locals are no loans (`WInv.loanK`), so the operands after it
        -- keep them in its pending local's origins
        have hnl : ∀ j, j < s2.ctx.locals.size → (s2.ctx.locals.getD j default).kind ≠ .loan →
            j < s3.ctx.locals.size ∧ j ∉ s3.ctx.loans.map (·.1) := fun j hj hk => by
          refine ⟨Nat.lt_trans hj hsz3, fun hm => ?_⟩
          rw [e3] at hm
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
          exact hk (hp.winv.loanK q hq)
        have hpid : ∀ (hd' : dead = false), ∀ j ∈ i.origins, j < s2.ctx.locals.size →
            (s2.ctx.locals.getD j default).kind ≠ .loan → j ∈ s'.flow.orig s2.ctx.locals.size :=
          fun hd' j hj hjs hk => by
            obtain ⟨-, -, -, -, -, cO⟩ := hd hd'
            obtain ⟨h1, h2⟩ := hnl j hjs hk
            refine (cO hat).orig _ j hsz3 h1 ?_ h2
            rw [e3]
            show j ∈ ((s2.flow.set _ true).setOrig _ i.origins).orig _
            rw [Flow.orig_setOrig, ite_eq_left rfl]; exact hj
        have hwit : ∀ (hd' : dead = false), ∀ j ∈ i.origins, j < s2.ctx.locals.size →
            (s2.ctx.locals.getD j default).kind ≠ .loan → HeldWit p s0 s' r.2.1 r.2.2.1 j :=
          fun hd' j hj hjs hk => by
            obtain ⟨-, -, -, -, ⟨⟨Y, hY⟩, -⟩, -⟩ := hd hd'
            exact ⟨acc.2.1, i.ty, is.map (·.ty), acc.2.2.1, i.origins, Y, ns.reverse, s2.ctx.locals.size,
              ns'.reverse, by rw [hty']; simp, by rw [hY]; simp, hlo, hnew, by rw [← newPend_eq hns]; exact hnp,
              hpl0, hcb, hpid hd' j hj hjs hk⟩
        -- a bound local `ν` names is a `.var` local of `s2`
        have hνk : ∀ m j, nuOf (binds s.ctx) o.ctx m = some j →
            j < s2.ctx.locals.size ∧ (s2.ctx.locals.getD j default).kind ≠ .loan := fun m j hj => by
          have hb := nuOf_mem hj
          exact ⟨Nat.lt_of_lt_of_le (hS.inv.winv.bindSz j hb) hp.ctl.locals.size,
            by rw [CorrN.kindVar hc2 j hb]; exact nofun⟩
        -- the frame node is a `.frame` local of `s2`
        have hfk : ∀ fr, s2.ctx.frame = some fr →
            fr < s2.ctx.locals.size ∧ (s2.ctx.locals.getD fr default).kind ≠ .loan := fun fr hf => by
          obtain ⟨h1, -, -, h4⟩ := hp.winv.frame fr hf
          exact ⟨h1, by rw [h4.1]; exact nofun⟩
        have hal : dead = false → Γ'.alive p o.os = true := fun hd' => by
          obtain ⟨c1, -, -, -, ⟨⟨Y, hY⟩, -⟩, -⟩ := hd hd'
          -- every level the operand's origins reach in `Γ'` is unmasked: the mask closure of the
          -- operands' contexts (`chk_maskCl`, `chkArgs_maskCl`, `maskCl_reach`)
          have hM : ∀ m, W2.Node.loc m ∈ Γ'.reach o.os → maskAt mk m = false :=
            maskCl_reach (chkArgs_maskCl hi0.frag.frag xs (call_codesS1_of_mem fun b hb => (hA' b hb).2.1)
              (CorrN.len hS3.inv.corr) (fun b hb => call_gle_vis hS3.gle (hA' b hb).2.2.2.1) hmo.1 hch).1
              hmo.2.1
          obtain ⟨f', hf', hq⟩ := hdeps
          refine corr_alive_os c1 hi0.noself hM hw2t.2 (W := s'.flow.orig s2.ctx.locals.size)
            (fun m hm => ?_) (fun j hj => hf' j (hw0.bindSz j hj)) (fun x hx => ?_)
          · obtain ⟨j, hj, hji⟩ := hφ.2.2.1 m (hm.sub fun _ h => hos h)
            exact ⟨j, by rw [hνo]; exact hj, hpid hd' j hji (hνk m j hj).1 (hνk m j hj).2⟩
          · have hmem : s'.flow.orig s2.ctx.locals.size ∈
                Check.heldOrigins s'.prog s'.flow r.2.1 r.2.2.1 (newPend s0 s') := by
              rw [hnew, hty', hY, hw'.prog]
              simpa using heldOrigins_orig_mem p s'.flow (tys2 := is.map (·.ty)) (oss2 := Y)
                (pend2 := ns'.reverse) hlo (by rw [← newPend_eq hns]; exact hnp) hpl0 hcb
            have := hq _ hmem x hx
            rwa [hw'.prog] at this
        obtain ⟨rfl, hch'⟩ := call_chkArgs_ref ho hnab hnev hot hr hat (Corr.bnd (call_corrX_nil hc2))
          hch hal
        refine ⟨Γ', o.arr, dead, o.os ++ aos, hch', fun hd' => ?_, by simpa using harr⟩
        obtain ⟨c1, c2, c3, c4, ⟨⟨Y, hY⟩, c6, c7, c8, c9⟩, cO⟩ := hd hd'
        refine ⟨c1, c2, by simp [hty, hot, c3], fun n hn =>
          (List.mem_append.mp hn).elim (hw2t.2 n) (c4 n), ⟨⟨i.origins :: Y, by rw [hY]; simp⟩,
          fun hm => ?_, fun hm => ?_, fun m hm => ?_, fun hm => ?_⟩, fun hat' => ?_⟩
        · rcases List.mem_append.mp hm with hm | hm
          · -- the borrow operand itself, held as the pending local `hold` pushed
            obtain ⟨fr, hfr, hin⟩ := hφ.1 (hos hm)
            exact ⟨fr, by rw [hl'.frame, hl3.frame]; exact hfr, hwit hd' fr hin (hfk fr hfr).1 (hfk fr hfr).2⟩
          · exact c6 hm
        · rcases List.mem_append.mp hm with hm | hm
          · rw [hl'.clause, hl3.clause]; exact hφ.2.1 (hos hm)
          · exact c7 hm
        · rcases LvIn.append.mp hm with hm | hm
          · obtain ⟨j, hj, hji⟩ := hφ.2.2.1 m (hm.sub fun _ h => hos h)
            exact ⟨j, by rw [hνo]; exact hj, hwit hd' j hji (hνk m j hj).1 (hνk m j hj).2⟩
          · exact c8 m hm
        · rcases List.mem_append.mp hm with hm | hm
          · have h := hφ.2.2.2 (hos hm)
            unfold OutK at h ⊢; rw [hl'.clause, hl3.clause]; exact h
          · exact c9 hm
        · simp only [W4.atomsTs, Bool.and_eq_true] at hat'
          exact (hof3 hat'.1).trans (cO hat'.2)
    · refine qs_mono (rest False False.elim) fun r s' ⟨h1, h2, is, h4, h5, h7, _⟩ =>
        ⟨h1, h2, is, h4, h5, fun hm _ => ?_⟩
      exfalso
      cases is with
      | nil => simp at h7
      | cons j is =>
        simp only [Option.some.injEq, List.head?_cons] at h7
        have := hm (CTy.of t, j.ty) (by simp)
        rw [h7] at this
        rw [hty] at this
        exact hot (call_match htw.1 hw2t.1 this)

set_option maxHeartbeats 2000000 in
/-- `call_qs_tail_deps`, with what `release` owns: only what the loop's state owns (it unowns the
operands it pushed). -/
theorem call_qs_tail_own {p : Program} {n : Nat} {args : List Expr} {extra : List String} {line : Nat}
    {s : St} {P : Check.Eff × List CTy × List (List Nat) × List Check.Owner → St → Prop} (hw : WInv p s)
    (hloop : QS (forIn args (({} : Check.Eff), ([] : List CTy), ([] : List (List Nat)),
        ([] : List Check.Owner), args)
        (call_body n extra)) s fun r s1 => call_LR p s s1 ∧ WInv p s1 ∧
      ∀ s', Ctl p s s' → WInv p s' → (∀ id, id < s.ctx.locals.size → s'.flow.get id = s1.flow.get id) →
        s'.aborted = s1.aborted → s'.ctx = { s1.ctx with pending := s.ctx.pending } →
        s'.flow.dead = s1.flow.dead → (∀ id, id < s.ctx.locals.size → s'.flow.orig id = s1.flow.orig id) →
        (∀ id, s1.flow.get id = false → s'.flow.get id = false) →
        ∀ os, os = Check.heldOrigins s1.prog s1.flow r.2.1 r.2.2.1 (newPend s s1) →
          (∀ o ∈ os, ∀ x ∈ s'.flow.reach o, DeadF s1.prog s' s'.flow x = false) →
          P (r.1, r.2.1, os, r.2.2.2.1) s') :
    QS (call_tail n args extra line) s P := by
  unfold call_tail
  qs_bindc
  apply qs_getCtx
  intro _ _
  refine qs_bind' (fr_forIn fun a b => fr_call_body n extra a b) (fun _ => by fr_tac)
    (qs_mono hloop fun r s1 ⟨hl, hw1, hk⟩ _ _ => ?_)
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_getFlow; intro _ _
  dsimp only
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) ?_
  intro hq
  rw [call_run_release]
  intro _ _
  obtain ⟨hc, hw2, hf, hor⟩ := call_release hl hw hw1
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_mono (call_qs_forIn_st
    (fun o s2 => ∀ x ∈ s2.flow.reach o, DeadF s2.prog s2 s2.flow x = false)
    (fun _ _ => by fr_tac) _ _ hw2.mute fun o _ s2 hm => qs_bind' (by fr_tac) (fun _ => by fr_tac)
      (qs_mono (qs_valueDeps_ok hm) fun _ s3 ⟨hs3, hd3⟩ _ _ => by
        subst hs3; exact qs_pure ⟨rfl, rfl, fun x hx => hd3 x hx (by simp)⟩)) fun _ _ ⟨hs', hdeps⟩ => ?_
  subst hs'
  intro _ _
  refine qs_pure (hk _ hc hw2 hf rfl ?_ (call_unown_dead _ _) hor
    (fun j hj => by
      show (call_unown _ _).get j = false
      rw [call_unown_get]; split
      · rfl
      · exact hj) _ rfl
    fun o ho x hx => hdeps o ho x hx)
  obtain ⟨news, hpn, _⟩ := hl.pending
  have hd : s1.ctx.pending.drop (s1.ctx.pending.length - s.ctx.pending.length) = s.ctx.pending := by
    rw [hpn]; simp
  dsimp only
  rw [hd]

set_option maxHeartbeats 4000000 in
theorem simA_succ {p : Program} {C : W2.Cert} {n : Nat} (hSE : SimE p C n) (hGE : GoodE p C n)
    (hCE : CtlE p n) (hFE : FrE p n) : SimA p C (n + 1) := by
  intro ts args extra line s Γ cm mk hfuel hargs hasg hsyn hai hvis htw hbl hgi hi hgh
  refine qs_chkArgs hi.winv.mutFree.footing ?_
  split
  · exact qs_err_bind hi.mute fun _ => fr_call_tail n args extra line
  rename_i hlen
  have hlen : ts.length = args.length := by simpa using hlen
  have hA : ∀ a ∈ args, call_ArgOK p C n s Γ mk a := fun a ha =>
    ⟨by have := wd_le_wdL _ ha; omega, call_mem_inW2 hargs a ha,
      call_mem_synOK hsyn a ha, hvis a ha,
      hgh.nest.elim .inl fun h => .inr (call_mem_noGuard h a ha)⟩
  have hS0 : call_SInv p C cm mk s Γ (noGuardL args = true) s Γ [] {} [] :=
    ⟨call_LR.refl p s, hi, call_gle_refl Γ, by simp [W2.anyMd], call_ArrF.nil⟩
  let gi : Prop := (hasGuardL args = true ∨ s.ctx.guards ≠ []) ∧
    s.ctx.clause ≠ none
  refine call_qs_tail_own hi.winv (qs_mono (call_loop_sim (extra := extra) (gi := gi) hSE hGE hCE hFE
    hi hgh id (fun hg hc => ⟨.inr hg, hc⟩) (gn := hasGuardL args = true ∨ s.ctx.guards ≠ []) .inr hgi.2.2.2
    args _ s Γ [] ts []
    rfl hlen htw hbl hA (argsIns_mem hai) (fun a ha => by have := wd_le_wdL _ ha; omega)
    (fun h a ha => call_mem_noGuard h a ha) (asgsL_nil_mem hasg)
    (fun a ha hg hc => ⟨.inl (by
      cases h : hasGuardL args
      · rw [call_hasGuardL_mem h a ha] at hg; cases hg
      · rfl), hc⟩)
    (fun a ha hg => .inl (by
      cases h : hasGuardL args
      · rw [call_hasGuardL_mem h a ha] at hg; cases hg
      · rfl))
    (fun hg a ha => call_bfreeL_mem (hgi.2.1 hg).1 a ha) (fun hg => (hgi.2.1 hg).2)
    (fun hg a ha => by
      have h := hgi.2.2.1 hg
      simp only [List.any_eq_false, Bool.not_eq_true] at h
      exact h a ha)
    hgi.1 hS0 rfl (by simp [newPend]))
    fun r s1 ⟨hl, hw1, is, hlen', hty, hW⟩ =>
      ⟨hl, hw1, fun s' hc hw' hf ha hctx hd hor hown os hos hdep => ⟨?_, fun hm => ?_⟩⟩)
  · simp [hty, hlen']
  have hm' : ∀ q ∈ (ts.map CTy.of).zip (is.map (·.ty)),
      q.2 = .never ∨ q.2.hasErr = true ∨ q.1.same q.2 = true := by
    have : r.2.1 = is.map (·.ty) := by simpa using hty
    rw [← this]; exact hm
  have hloc : s'.ctx.locals = s1.ctx.locals := by rw [hctx]
  have hdeps : call_Deps s s1 r := ⟨s'.flow, hor, fun o ho x hx => by
    have := hdep o (by rw [hos]; exact ho) x hx
    simp only [DeadF, hloc] at this ⊢
    cases h1 : s1.flow.get x with
    | false => rw [hown x h1] at this; exact this
    | true => rfl⟩
  obtain ⟨Γ', arr, dead, aos, hch, hdead, harr⟩ := hW hm' hdeps
  have hcl : s'.ctx.clause = s1.ctx.clause := by rw [hctx]
  have hbd : ∀ j < s1.ctx.locals.size, j ∉ locIds (binds s1.ctx) → j ∉ locIds (binds s'.ctx) :=
    fun _ _ h => by rw [hctx]; exact h
  have hfrm : s'.ctx.frame = s1.ctx.frame := by rw [hctx]
  have hgd : s'.ctx.guards = s1.ctx.guards := by rw [hctx]
  have hfb : ∀ id ∈ locIds (binds s.ctx), s'.flow.get id = s1.flow.get id := fun id hid =>
    hf id (hi.winv.bindSz id hid)
  have hhd : HdrEq s1.ctx s'.ctx := by rw [hctx]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hsub : ∀ id, s'.flow.get id = true → s1.flow.get id = true := fun id h => by
    cases e : s1.flow.get id
    · rw [hown id e] at h; cases h
    · rfl
  refine ⟨Γ', arr, dead, aos, hch, hc, hw', fun hd' => ?_, harr.eff, fun r' hr t hn hw hG => ?_, harr.pend,
    harr.arrOk, harr.crossOk, harr.selfOk, harr.cause, harr.escEff,
    harr.afT,
    fun r' hr t hn hw => (harr.abX r' hr t hn hw).ext (AbExt.of_eq ha)
      ⟨by rw [hloc]; exact Nat.le_refl _, fun _ _ h => by rw [hloc]; exact h⟩ hcl hfrm hbd hhd⟩
  · obtain ⟨c1, c2, c3, c4, ⟨-, c6, c7, c8, c9⟩, -⟩ := hdead hd'
    have hos' : os = Check.heldOrigins p s1.flow r.2.1 r.2.2.1 (newPend s s1) := by
      rw [hos, hw1.prog]
    refine ⟨?_, by rw [hd]; exact c2, by simpa [hty] using c3, c4, fun hm => ?_,
      fun hm => by rw [hcl]; exact c7 hm, fun m hm => ?_,
      fun hm => by unfold OutK; rw [hcl]; exact c9 hm⟩
    · have c1' : CorrN p s' s1.flow (Guarded s1) (DeadH p s' s1.flow) (nuOf (binds s.ctx) Γ') cm
          (binds s.ctx) Γ' mk :=
        CorrN.X_mono (fun _ h => h.of_locals (fun j hj => ⟨by rw [hloc]; exact hj, by rw [hloc]⟩) hbd)
          (corr_ctx hloc hcl hfrm c1 hhd)
      exact corr_G (fun id h => (call_guarded_eq hgd id).mp h)
        (CorrN.X_mono_loc (fun k hk h => h.keepAt
            (fun j hj => by rw [hor k (hi.winv.bindSz k hk)]; exact hj) (fun j _ h0 => hown j h0))
          (corr_flow_bound c1' hfb (fun id hid j h => by rw [hor id (hi.winv.bindSz id hid)]; exact h)
            fun _ _ h => h.lose hsub))
    · obtain ⟨fr, hfr, hwit⟩ := c6 hm
      obtain ⟨os', hos', hin⟩ := hwit.mem
      refine ⟨fr, by rw [hfrm]; exact hfr, os', ?_, hin⟩
      show os' ∈ os
      rw [hos, hw1.prog]; exact hos'
    · obtain ⟨j, hj, hwit⟩ := c8 m hm
      obtain ⟨os', hos'', hin⟩ := hwit.mem
      refine ⟨j, hj, os', ?_, hin⟩
      show os' ∈ os
      rw [hos, hw1.prog]; exact hos''
  · obtain ⟨F, hF, hd, hcF⟩ := harr.ab r' hr t hn hw hG
    exact ⟨F, by rw [ha]; exact hF, hd, RecRel.of_ctx hloc hcl hfrm hcF hbd hhd⟩

end KW.Refine
