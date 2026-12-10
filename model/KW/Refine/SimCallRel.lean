/-
What the operand loop needs of contexts `chk` produces (`Ctx.GLe`: names, types, held locals and
capabilities kept) and of states it passes through.
-/
module

public import KW.Refine.SimCallBase
public import KW.Soundness.Static

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

variable {p : Program}

abbrev call_GLe (p : Program) (Γ' Γ : W2.Ctx) : Prop := KW.Soundness.Ctx.GLe p Γ' Γ

/-- A context below `Γ` in the abort order keeps `Γ`'s `self` of a handler with fields where `find`
sees it (`SelfGLe`: the same handler). -/
theorem selfS_find_gle : ∀ {Δ Γ : W2.Ctx} {x hn : String} {own : Option (List (String × Bool))},
    KW.Soundness.Ctx.GLe p Δ Γ → W2.Ctx.find Γ x = some (.selfS hn own) →
    ∃ own', W2.Ctx.find Δ x = some (.selfS hn own')
  | [], [], _, _, _, _, h => by simp [W2.Ctx.find] at h
  | (y, a) :: Δ, (z, b) :: Γ, x, hn, own, ⟨hyz, hab, hr⟩, h => by
    subst hyz
    simp only [W2.Ctx.find] at h ⊢
    split at h
    · rename_i hyx
      cases h
      cases a with
      | selfS g oa =>
        obtain ⟨rfl, -, -⟩ := hab
        exact ⟨oa, by rw [ite_eq_left hyx]⟩
      | _ => simp [Soundness.Entry.GLe] at hab
    · rename_i hyx
      rw [ite_eq_right hyx]; exact selfS_find_gle hr h
  | [], _ :: _, _, _, _, h, _ | _ :: _, [], _, _, _, h, _ => absurd h id

theorem call_chk_gle {p : Program} {C : W2.Cert} {Γ : W2.Ctx} {e : Expr} {o : W2.Out}
    (h : W2.chk p C Γ e = some o) : call_GLe p o.ctx Γ := KW.Soundness.chk_gle e h

theorem call_gle_refl (Γ : W2.Ctx) : call_GLe p Γ Γ := KW.Soundness.Ctx.GLe.refl Γ

theorem call_gle_trans {a b c : W2.Ctx} (h1 : call_GLe p a b) (h2 : call_GLe p b c) : call_GLe p a c :=
  KW.Soundness.Ctx.GLe.trans h1 h2

theorem call_gle_find_held : ∀ {Γ' Γ : W2.Ctx} {x : String} {t : Ty}, call_GLe p Γ' Γ →
    (Γ'.find x = some (.held t) ↔ Γ.find x = some (.held t))
  | [], [], _, _, _ => Iff.rfl
  | (y, a) :: Γ', (y', b) :: Γ, x, t, ⟨hy, hab, hg⟩ => by
    subst hy
    simp only [W2.Ctx.find]
    split
    · cases a <;> cases b <;> simp_all [KW.Soundness.Entry.GLe]
    · exact call_gle_find_held hg
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => absurd h id

theorem call_gle_maskOf : ∀ {Γ' Γ : W2.Ctx} {mk : List Bool} {x : String}, call_GLe p Γ' Γ →
    maskOf Γ' mk x = maskOf Γ mk x
  | [], [], _, _, _ => rfl
  | (y, a) :: Γ', (y', b) :: Γ, [], x, ⟨hy, _, _⟩ => by simp [maskOf]
  | (y, a) :: Γ', (y', b) :: Γ, m :: mk, x, ⟨hy, _, hg⟩ => by
    subst hy; simp only [maskOf]; rw [call_gle_maskOf hg]
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => absurd h id

theorem call_gle_vis {Γ' Γ : W2.Ctx} {mk : List Bool} {e : Expr} (h : call_GLe p Γ' Γ)
    (hv : Vis Γ mk e) : Vis Γ' mk e :=
  vis_gle h (fun _ => call_gle_maskOf h) (fun _ _ ht => (call_gle_find_held h).mp ht) hv
    (fun _ h => h) (fun _ h => h)

/-! ## Abort targets' levels -/

theorem call_nameLv_eq {s s' : St} (hs : s'.ctx.scopes = s.ctx.scopes) (hc : s'.ctx.clause = s.ctx.clause)
    {n : String} {t : Int} : NameLv s' n t ↔ NameLv s n t := by
  unfold NameLv; rw [call_binds_eq hs, hc]

theorem call_escLv_eq {s s' : St} (hs : s'.ctx.scopes = s.ctx.scopes)
    {n : String} {O : List String} {t : Int} {fs : Check.Fact} : EscLv s' n O t fs ↔ EscLv s n O t fs := by
  unfold EscLv; rw [call_binds_eq hs]

theorem call_aLv_eq {s s' : St} (hs : s'.ctx.scopes = s.ctx.scopes) (hc : s'.ctx.clause = s.ctx.clause)
    {n : String} {O : List String} {t : Int} : ALv s' n O t ↔ ALv s n O t :=
  ALv.of_eq (call_binds_eq hs) hc

theorem call_corr_cap_le {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {x : String} {ci : CapInfo}
    (h : Corr p s f G cm bs Γ mk) (hb : (bs.find? (·.1 == x)).map (·.2) = some (.cap ci)) :
    ci.level ≤ cm := by
  replace h : CorrN p s f G (DeadH p s f) (nuOf bs Γ) cm bs Γ mk := h
  generalize nuOf bs Γ = ν at h
  induction h with
  | nil => simp at hb
  | @loc _ y _ _ _ _ _ _ _ _ _ _ _ _ ih | @masked _ y _ _ _ _ _ _ _ _ ih
  | @held _ y _ _ _ _ _ _ _ _ _ ih | @ref _ y _ _ _ _ _ _ _ _ _ _ _ ih =>
    by_cases hy : (y == x) = true
    · simp [hy] at hb
    · simp only [List.find?_cons, Bool.not_eq_true] at hy hb; rw [hy] at hb; exact ih hb
  | @cap _ _ y ci' _ _ _ _ h1 h2 _ _ ih | @inst _ _ y ci' _ _ _ _ h1 h2 _ _ _ _ _ ih =>
    by_cases hy : (y == x) = true
    · simp only [List.find?_cons, hy, Option.map_some, Option.some.injEq, Binding.cap.injEq] at hb
      subst hb; exact h2
    · simp only [List.find?_cons, Bool.not_eq_true] at hy hb; rw [hy] at hb; exact Int.le_trans (ih hb) h1
  | self h1 _ _ ih | selfS h1 _ _ _ ih => exact Int.le_trans (ih hb) h1

theorem call_corr_self_le {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : Corr p s f G cm bs Γ mk) (hs : SelfTgt (Γ.find "self")) :
    ∀ cl, s.ctx.clause = some cl → cl.base - 1 ≤ cm := by
  replace h : CorrN p s f G (DeadH p s f) (nuOf bs Γ) cm bs Γ mk := h
  generalize nuOf bs Γ = ν at h
  induction h with
  | nil => simp [W2.Ctx.find, SelfTgt] at hs
  | @loc _ y _ _ _ _ _ _ _ _ _ _ _ _ ih | @masked _ y _ _ _ _ _ _ _ _ ih
  | @held _ y _ _ _ _ _ _ _ _ _ ih | @cap _ _ y _ _ _ _ _ _ _ _ _ ih
  | @inst _ _ y _ _ _ _ _ _ _ _ _ _ _ _ ih
  | @ref _ y _ _ _ _ _ _ _ _ _ _ _ ih =>
    by_cases hy : (y == "self") = true
    · simp [W2.Ctx.find, hy, SelfTgt] at hs
    · simp only [W2.Ctx.find, Bool.not_eq_true] at hy hs; rw [hy] at hs
      first
      | exact ih hs
      | exact fun cl hcl => Int.le_trans (ih hs cl hcl) ‹_›
  | self _ h2 _ _ | selfS _ h2 _ _ _ => exact h2

/-- A wider exemption on the bound locals: `CorrN` exempts only the locals its borrow entries bind. -/
theorem CorrN.X_mono_loc {p : Program} {s : St} {f : Flow} {G X X' : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (hx : ∀ i ∈ locIds bs, X i → X' i) (h : CorrN p s f G X ν cm bs Γ mk) :
    CorrN p s f G X' ν cm bs Γ mk := by
  revert hx
  induction h with
  | nil => exact fun _ => .nil _
  | loc h1 h2 h3 h4 h5 _ ih =>
    exact fun hx => .loc h1 h2 h3 h4 h5 (ih fun i hi => hx i (List.mem_cons_of_mem _ hi))
  | masked h1 h2 _ ih => exact fun hx => .masked h1 h2 (ih fun i hi => hx i (List.mem_cons_of_mem _ hi))
  | held h1 h2 h3 _ ih =>
    exact fun hx => .held h1 h2 h3 (ih fun i hi => hx i (List.mem_cons_of_mem _ hi))
  | cap h1 h2 h3 _ ih => exact fun hx => .cap h1 h2 h3 (ih hx)
  | inst h1 h2 h3 h4 h5 h6 _ ih => exact fun hx => .inst h1 h2 h3 h4 h5 h6 (ih hx)
  | self h1 h2 _ ih => exact fun hx => .self h1 h2 (ih hx)
  | selfS h1 h2 h3 _ ih => exact fun hx => .selfS h1 h2 h3 (ih hx)
  | ref h1 h2 h3 h4 _ ih =>
    exact fun hx => .ref h1 h2 h3
      ⟨h4.1, h4.2.1, h4.2.2.1, fun hb hs => hx _ List.mem_cons_self (h4.2.2.2.1 hb hs), h4.2.2.2.2⟩
      (ih fun i hi => hx i (List.mem_cons_of_mem _ hi))

/-- `Post`'s relation (no block exemption) is `Corr`. -/
theorem call_corrX_nil {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrX p s f G (Ex [] s f) cm bs Γ mk) : Corr p s f G cm bs Γ mk :=
  CorrN.X_mono (fun _ h => h.elim (fun e => by simp [Ex] at e) id) h

theorem call_nameLv_le {p : Program} {C : W2.Cert} {s : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    {n : String} {t : Int} (hi : Inv p C s Γ cm mk)
    (hself : n = "self" → ∃ cl, s.ctx.clause = some cl ∧ cl.kind = .fallible) (h : NameLv s n t) :
    t ≤ cm := by
  rcases h with ⟨ci, hb, rfl⟩ | ⟨rfl, cl, hcl, rfl⟩
  · exact call_corr_cap_le hi.corr hb
  · obtain ⟨cl', hcl', hk⟩ := hself rfl
    rw [hcl] at hcl'; cases hcl'
    exact call_corr_self_le hi.corr (hi.self cl hcl hk) cl hcl

/-! ## The invariant along the loop -/

theorem call_inv_step {p : Program} {C : W2.Cert} {s s' : St} {Γ Γ' : W2.Ctx} {cm : Int}
    {mk : List Bool} (hi : Inv p C s Γ cm mk) (hl : call_LR p s s') (hw : WInv p s')
    (hc : Corr p s' s'.flow (Guarded s') cm (binds s.ctx) Γ' mk) (hd : s'.flow.dead = false)
    (hg : call_GLe p Γ' Γ)
    (hpk : ∀ id ∈ s'.ctx.pending, ∃ l, s'.ctx.locals[id]? = some l ∧ l.kind = .pending)
    (hf : FrLive s → FrLive s') :
    Inv p C s' Γ' cm mk := by
  have hb := call_binds_eq hl.scopes
  have hk : s'.known = s.known := hl.keeps.known
  have hlv : ∀ id ∈ locIds (binds s.ctx), lvlOf s' id = lvlOf s id := fun id hid =>
    LocExt.lvl hl.locals (hi.winv.bindSz id hid)
  exact
  { prog := hw.prog, mute := hw.mute, corr := by rw [hb]; exact hc, live := hd,
    lvl := by rw [hl.level]; exact hi.lvl,
    noself := by rw [hb]; exact hi.noself, nodup := by rw [hb]; exact hi.nodup, pendK := hpk,
    self := fun cl hcl hk' => selfTgt_gle hg (hi.self cl (hl.clause ▸ hcl) hk'),
    selfF := fun cl hcl => by
      rw [hl.clause] at hcl
      obtain ⟨h1, h2⟩ := hi.selfF cl hcl
      refine ⟨by rw [hl.hdr.1]; exact h1, fun hne => ?_⟩
      obtain ⟨hn, own, hf⟩ := h2 hne
      obtain ⟨own', hf'⟩ := selfS_find_gle hg hf
      exact ⟨hn, own', hf'⟩,
    clFr := clFr_mono hi.clFr hl.clause hl.frame fun _ _ id hid => .inl (by rw [hb] at hid; exact hid),
    known := by rw [hk]; exact hi.known, winv := hw, frag := hi.frag, decl := hi.decl, cont := hi.cont,
    kinds := hi.kinds, selfOut := hi.selfOut.of_ctx hl.clause hl.withs,
    guardLv := fun g hg' id hid hb' => by
      rw [hl.guards] at hg'; rw [hb] at hb'; rw [hlv id hb']
      exact hi.guardLv g hg' id hid hb',
    effs := hi.effs,
    capLow := fun c t hn ht id hid => by
      rw [call_nameLv_eq hl.scopes hl.clause] at hn; rw [hl.withs] at ht; rw [hb] at hid
      rw [hlv id hid]; exact hi.capLow c t hn ht id hid,
    capLv := fun c t hn ht => by
      rw [call_nameLv_eq hl.scopes hl.clause] at hn; rw [hl.withs] at ht; rw [hl.level]
      exact hi.capLv c t hn ht,
    escLow := fun c O t fs hn ht id hid => by
      rw [call_escLv_eq hl.scopes] at hn; rw [hl.withs] at ht; rw [hb] at hid
      rw [hlv id hid]; exact hi.escLow c O t fs hn ht id hid,
    escLv := fun c O t fs hn ht => by
      rw [call_escLv_eq hl.scopes] at hn; rw [hl.withs] at ht; rw [hl.level]
      exact hi.escLv c O t fs hn ht,
    outLow := ⟨by rw [hl.level]; exact hi.outLow.1, fun id hid => by
      rw [hb] at hid; rw [hlv id hid]; exact hi.outLow.2 id hid⟩,
    answers := by rw [hk]; exact hi.answers, cert := by rw [hk]; exact hi.cert, hnames := hi.hnames,
    syn := hi.syn, ops := hi.ops,
    capsU := fun x sg hf => hi.capsU x sg (capSig_gle hg hf),
    withLow := hi.withLow.of_eq hb hl.withs hlv,
    noHeld := fun h0 => (hi.noHeld (by rw [← hl.guards]; exact h0)).gle hg,
    frLive := FrLive.clause hl.clause hf hi.frLive }

end KW.Refine
