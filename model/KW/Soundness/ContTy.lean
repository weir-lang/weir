/-
Typing of captured continuations: the stack typing survives a store that gains continuations
(`kty_lift`), and frames inserted below a continuation's frames (`kty_subst`).
-/
module

public import KW.Soundness.Code

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert}

/-! ## More continuations -/

/-- A store change that keeps the cells `S` and every cell's value or empties it, objects (flags
monotone) and instances, and only appends continuations. -/
structure StoreUp (S : Nat → Prop) (σ σ' : Store) : Prop where
  cells : ∀ c, S c → σ'.cells[c]? = σ.cells[c]?
  objs : ObjsLe σ σ'
  insts : InstsLe σ σ'
  vals : ∀ (c : Nat) (cell : Cell), σ.cells[c]? = some cell →
    ∃ cell' : Cell, σ'.cells[c]? = some cell' ∧ (cell'.val = cell.val ∨ cell'.val = none)
  flags : ∀ (o : Nat) (ob : Obj), σ.objs[o]? = some ob → ∃ ob' : Obj, σ'.objs[o]? = some ob' ∧
    (ob.destroyed = true → ob'.destroyed = true) ∧ (ob.leaked = true → ob'.leaked = true)
  conts : σ.conts <+: σ'.conts
  hops : ∀ x, (∀ c, c < x → S c) → (∀ c u, σ'.gh.hops x c u → σ.gh.hops x c u) ∧
    (x < σ.cells.length → ∀ c u, σ.gh.hops x c u → σ'.gh.hops x c u)
  /-- Frozen-referent (decision 6510): the writes it logs lie in no cell `S` keeps. -/
  writes : WritesOff S σ σ'

theorem StoreUp.weaken {S S' : Nat → Prop} {σ σ' : Store} (h : StoreUp S σ σ')
    (hs : ∀ c, S' c → S c) : StoreUp S' σ σ' :=
  ⟨fun c hc => h.cells c (hs c hc), h.objs, h.insts, h.vals, h.flags, h.conts,
    fun x hx => h.hops x fun c hc => hs c (hx c hc), h.writes.weaken hs⟩

/-- The cells only grow. -/
theorem StoreUp.length {S : Nat → Prop} {σ σ' : Store} (h : StoreUp S σ σ') :
    σ.cells.length ≤ σ'.cells.length := by
  cases hl : σ.cells.length with
  | zero => exact Nat.zero_le _
  | succ n =>
    obtain ⟨cell', h', -⟩ := h.vals n (σ.cells[n]'(by omega)) (List.getElem?_eq_getElem _)
    exact (List.getElem?_eq_some_iff.mp h').1

/-- A watermark's hops only grow as the store does (5c-res). -/
theorem StoreUp.hops_grow {S : Nat → Prop} {σ σ' : Store} (h : StoreUp S σ σ') {x : Nat}
    (hx : ∀ c, c < x → S c) : ∀ c u, σ.hops x c u → σ'.hops x c u := fun c u ⟨hl, hh⟩ =>
  ⟨Nat.lt_of_lt_of_le hl h.length, (h.hops x hx).2 hl c u hh⟩

/-- `PinBelow` over a store that only grows (`StoreUp`). -/
theorem PinBelow.up {S : Nat → Prop} {σ σ' : Store} {k : List Frame} {w : Nat}
    (hσ : StoreUp S σ σ') (h : PinBelow σ k w) : PinBelow σ' k w :=
  h.back hσ.insts hσ.length fun b c hb ⟨cell', h1', h2'⟩ => by
    obtain ⟨cell'', h1'', h2''⟩ := hσ.vals b (σ.cells[b]'hb) (List.getElem?_eq_getElem hb)
    rw [h1'] at h1''; cases h1''
    rcases h2'' with h2'' | h2''
    · exact ⟨_, List.getElem?_eq_getElem hb, h2'' ▸ h2'⟩
    · rw [h2''] at h2'; cases h2'

theorem StoreUp.trunc {S : Nat → Prop} {σ σ' : Store} (h : StoreUp S σ σ') (c : Nat) :
    StoreUp S (σ.trunc c) (σ'.trunc c) := by
  refine ⟨h.cells, ⟨h.objs.ty, h.objs.cells, h.objs.insts⟩, h.insts, h.vals, h.flags, ?_, h.hops,
    h.writes⟩
  obtain ⟨l, hl⟩ := h.conts
  simp only [Store.trunc, ← hl, List.take_append]
  exact List.prefix_append _ _

theorem StoreUp.conts_lt {S : Nat → Prop} {σ σ' : Store} (h : StoreUp S σ σ') {c : Nat}
    (hc : c < σ.conts.length) : c < σ'.conts.length :=
  Nat.lt_of_lt_of_le hc h.conts.length_le

theorem StoreUp.conts_get {S : Nat → Prop} {σ σ' : Store} (h : StoreUp S σ σ') {c : Nat}
    (hc : c < σ.conts.length) : σ'.conts[c]? = σ.conts[c]? := by
  obtain ⟨l, hl⟩ := h.conts
  rw [← hl, List.getElem?_append_left hc]

theorem dropOK_up {S : Nat → Prop} {σ σ' : Store} (hσ : StoreUp S σ σ') {v : Value}
    (h : DropOK p σ v) : DropOK p σ' v := by
  refine ⟨?_, h.2⟩
  replace h := h.1
  cases v with
  | obj o | fobj o _ =>
    obtain ⟨ob, h1, h2⟩ := h
    obtain ⟨ob', h1', hd, hl⟩ := hσ.flags o ob h1
    obtain ⟨ob'', h1'', ht⟩ := hσ.objs.ty o ob h1
    rw [h1'] at h1''; cases h1''
    refine ⟨ob', h1', ?_⟩
    rcases h2 with h2 | h2 | h2
    · exact .inl (hd h2)
    · exact .inr (.inl (hl h2))
    · exact .inr (.inr (ht ▸ h2))
  | _ => exact h

mutual
/-- Field data (`DataVTy`) over objects that keep their types. -/
private theorem dataVTy_up {σ σ' : Store} (hσ : ObjsLe σ σ') :
    ∀ (v : Value) (t : Ty), DataVTy p σ v t → DataVTy p σ' v t
  | .fobj o fs, t, h => by
    cases t <;> simp only [DataVTy] at h ⊢
    obtain ⟨ob, sd, h1, h2, h3, h4, h5⟩ := h
    obtain ⟨ob', h1', h2'⟩ := hσ.ty _ _ h1
    exact ⟨ob', sd, h1', h2'.trans h2, h3, h4, fieldsVTy_up hσ fs _ h5⟩
  | .obj o, t, h => by
    cases t <;> simp only [DataVTy] at h ⊢
    obtain ⟨ob, h1, h2⟩ := h
    obtain ⟨ob', h1', h2'⟩ := hσ.ty _ _ h1
    exact ⟨ob', h1', h2'.trans h2⟩
  | .unit, t, h | .int _, t, h | .bool _, t, h | .str _, t, h | .ref .., t, h | .cont _, t, h
  | .queue _, t, h | .enum .., t, h | .box _, t, h | .gen .., t, h => by
    cases t <;> simp only [DataVTy] at h ⊢ <;> exact h

private theorem fieldsVTy_up {σ σ' : Store} (hσ : ObjsLe σ σ') :
    ∀ (fs : List (Option Value)) (ts : List Ty), FieldsVTy p σ fs ts → FieldsVTy p σ' fs ts
  | [], [], _ => by simp only [FieldsVTy]
  | some v :: fs, t :: ts, h => by
    simp only [FieldsVTy] at h ⊢
    exact ⟨dataVTy_up hσ v t h.1, fieldsVTy_up hσ fs ts h.2⟩
  | [], _ :: _, h | none :: _, _, h | some _ :: _, [], h => by simp only [FieldsVTy] at h
end

theorem cellSafe_up {S : Nat → Prop} {σ σ' : Store} (hσ : StoreUp S σ σ') {c : Nat}
    (h : CellSafe p σ c) : CellSafe p σ' c := by
  obtain ⟨cell, h1, h2⟩ := h
  obtain ⟨cell', h1', hv⟩ := hσ.vals c cell h1
  refine ⟨cell', h1', fun v hv' => ?_⟩
  rcases hv with hv | hv
  · exact dropOK_up hσ (h2 v (hv ▸ hv'))
  · rw [hv] at hv'; cases hv'

theorem inertCells_up {S : Nat → Prop} {σ σ' : Store} (hσ : StoreUp S σ σ') {w : Nat}
    {env : Env} {cs : List Nat} (h : InertCells p σ w env cs) : InertCells p σ' w env cs :=
  fun c hc => ⟨cellSafe_up hσ (h c hc).1, (h c hc).2⟩

theorem real_up {σ σ' : Store} {Γ : Ctx} {env : Env} (hσ : StoreUp (· ∈ cellsOf env) σ σ')
    (hk : SelfKeep p env σ σ') (h : Real p C σ Γ env) : Real p C σ' Γ env :=
  real_mono' hσ.objs hσ.insts (fun c hc => hσ.cells c hc) hk h

/-- A realisation survives a store that gains continuations and keeps its clause `self`s'
entry counts. -/
theorem realW_up {σ σ' : Store} {Γ : Ctx} {env : Env} {w : Nat}
    (hσ : StoreUp (fun c => c ∈ cellsOf env ∨ c < w) σ σ') (hk : SelfKeep p env σ σ')
    (he : RefEnt Γ env σ σ') (h : RealW p C σ Γ env w) : RealW p C σ' Γ env w :=
  RealW.mono_cells hσ.objs hσ.insts (fun c hc => hσ.cells c (.inl hc))
    (fun c hc => hσ.cells c (.inr hc)) (hσ.hops_grow fun _ hc => .inr hc) hσ.writes he hk
    (real_up (hσ.weaken fun _ h => .inl h) hk h.real) rfl h

/-- `StoreUp S` within a footprint `E` (`InstsAgreeE`, w4-kernel.md §4 item 3). -/
structure StoreUpE (p : Program) (S : Nat → Prop) (E : Nat → Prop) (σ σ' : Store) : Prop
    extends StoreUp S σ σ' where
  inE : InstsAgreeE p E σ σ'

theorem StoreUpE.weaken {S S' E : Nat → Prop} {σ σ' : Store} (h : StoreUpE p S E σ σ')
    (hs : ∀ c, S' c → S c) : StoreUpE p S' E σ σ' :=
  ⟨h.toStoreUp.weaken hs, h.inE⟩

theorem StoreUpE.trunc {S E : Nat → Prop} {σ σ' : Store} (h : StoreUpE p S E σ σ') (c : Nat) :
    StoreUpE p S E (σ.trunc c) (σ'.trunc c) :=
  ⟨h.toStoreUp.trunc c, h.inE.trunc c⟩

set_option maxHeartbeats 800000 in
mutual

/-- An abort path survives a store that gains continuations, changes instance state only
within a footprint `E` (`StoreUpE`) within what the activation may enter or new (`hE`), and
keeps every instance below the bound (`PresKeep`). Each boundary frame's `Under` is carried over
and keeps the footprint off the exclusive state a live borrow below holds (`refEnt_foot`); see
`uty_monoW`. -/
theorem uty_liftW {E D : Nat → Prop} :
    ∀ {σ σ' : Store} {k : List Frame} {t : Nat} {Γ : Ctx} {env : Env} {w n : Nat},
      StoreUpE p (· < w) E σ σ' → PresKeep p D σ σ' → (∀ j, D j → n ≤ j) →
      (∀ j, E j → EntersEnv σ env j ∨ n ≤ j) → PendFz σ σ' k →
      UTy p C σ t Γ env w n k → UTy p C σ' t Γ env w n k
  | σ, σ', [], _, _, _, _, _, hσ, _, _, _, _, h => by
    simp only [UTy] at h ⊢
    obtain ⟨inst, e, h1, h2⟩ := h
    obtain ⟨inst', h1', e', -⟩ := hσ.insts _ _ h1
    exact ⟨inst', e, h1', e'.trans h2⟩
  | σ, σ', f :: k, t, Γ, env, w, n, hσ, hP, hD, hE, hpend, h => by
    have hpt := hpend.tail
    have below : ∀ {Γc : Ctx} {envc : Env} {wc nl : Nat}, wc ≤ w → (∀ c ∈ cellsOf envc, c < w) →
        SelfLt envc n → nl ≤ n → RealW p C σ Γc envc wc → Under σ Γc envc nl env →
        RealW p C σ' Γc envc wc ∧ Under σ' Γc envc nl env ∧ StoreUpE p (· < wc) E σ σ' ∧
          (∀ j, D j → nl ≤ j) ∧ (∀ j, E j → EntersEnv σ envc j ∨ nl ≤ j) :=
      fun h6 h5 hs hnl h3 hU =>
        ⟨realW_up (hσ.toStoreUp.weaken (cellsOr_lt h5 h6)) (SelfKeep.of_pres hP hs hD)
            (refEnt_foot hσ.inE hE hU.avoid h3 hs) h3,
          hU.mono hσ.insts (fun c hc => hσ.cells c (h5 c hc)),
          hσ.weaken fun c hc => Nat.lt_of_lt_of_le hc h6,
          fun j hj => Nat.le_trans hnl (hD j hj), foot_under hE hU hnl⟩
    cases f with
    | let_ | seq | if_ | binR | binL | event | abort | match_ | resume | resumeRet | assign =>
      simp only [UTy] at h ⊢; exact uty_liftW hσ hP hD hE hpt h
    | cells cs =>
      simp only [UTy] at h ⊢
      rcases h with ⟨env0, Γ0, h1, hk⟩ | ⟨hi, hk⟩
      · exact .inl ⟨env0, Γ0, h1, uty_liftW hσ hP hD (foot_cellsPre h1 hE) hpt hk⟩
      · exact .inr ⟨inertCells_up hσ.toStoreUp hi, uty_liftW hσ hP hD hE hpt hk⟩
    | args rest done env' th =>
      simp only [UTy] at h ⊢
      refine ⟨fun v hv => ?_, uty_liftW hσ hP hD hE hpt h.2⟩
      obtain ⟨t', h1, h2⟩ := h.1 v hv
      exact ⟨t', vty_mono hσ.objs h1, h2⟩
    | call cs =>
      simp only [UTy] at h ⊢
      obtain ⟨h1, h2, hp, Γc, envc, wc, nl, h3, hU, h4, h5, h6, hs, hnl, hfb, hk⟩ := h
      obtain ⟨hr, hU', hσ', hD', hE'⟩ := below h6 h5 hs hnl h3 hU
      exact ⟨h1, h2, hp, Γc, envc, wc, nl, hr, hU', h4, h5, h6, hs, hnl, hfb,
        uty_liftW hσ' hP hD' hE' hpt hk⟩
    | clause i op cs ex =>
      simp only [UTy] at h ⊢
      rcases h with ⟨hsa, hx0, hi, hk⟩ |
        ⟨hns, ⟨inst, hi0⟩, hx, h1, h2, hp, Γc, envc, wc, nl, h3, hU, h4, h5, h6, hs, hnl, hfb, hk⟩
      · exact .inl ⟨suspAt_mono hσ.insts hsa, hx0.mono hσ.insts, inertCells_up hσ.toStoreUp hi,
          uty_liftW hσ hP hD hE hpt hk⟩
      · obtain ⟨inst', hi0', -⟩ := hσ.insts _ _ hi0
        obtain ⟨hr, hU', hσ', hD', hE'⟩ := below h6 h5 hs hnl h3 hU
        exact .inr ⟨fun hs => hns (suspAt_back hσ.insts ⟨inst, hi0⟩ hs), ⟨inst', hi0'⟩,
          hx.mono hσ.insts, h1,
          h2, hp, Γc, envc, wc, nl, hr, hU', h4, h5, h6, hs, hnl, hfb,
          uty_liftW hσ' hP hD' hE' hpt hk⟩
    | guard g env' =>
      simp only [UTy] at h ⊢
      obtain ⟨h1, Γ0, A, og, h2, h3, h4, h5, h6, hw2, hsus, hk, hpb⟩ := h
      exact ⟨h1, Γ0, A, og, h2, h3, h4, h5, h6, hw2, susOK_mono hσ.insts hsus,
        fun hn => ⟨(hk hn).1, uty_liftW hσ hP hD hE hpt (hk hn).2⟩, hpb.up hσ.toStoreUp⟩
    | withBody i =>
      simp only [UTy] at h ⊢
      obtain ⟨⟨inst, hd, caps, h1, h2⟩, hb, x, e, env0, Γ0, h3, h4, hwn, hso, hne, heq⟩ := h
      subst h3
      have hE0 := foot_withBody hE hwn
      obtain ⟨inst', h1', e', -⟩ := hσ.insts _ _ h1
      refine ⟨⟨inst', hd, caps, h1', e'.trans h2⟩, inBodyH_mono hσ.insts hb, x, e, env0, Γ0, rfl, h4,
        hwn.mono hσ.insts ⟨_, h1⟩, hso,
        fun hn => uty_liftW hσ hP hD hE0 hpt (hne hn), fun hti => withInst_mono hσ.insts (fun _ _ hp =>
          ⟨hp.choose, hp.choose_spec.1, kty_liftW hσ hP hD hE0 hpt hp.choose_spec.2.1, fun t' ht' =>
            uty_liftW hσ hP hD hE0 hpt (hp.choose_spec.2.2 t' (escVia_back hσ.insts ⟨_, h1⟩ ht'))⟩)
          (heq hti)⟩
    | withOuter i =>
      simp only [UTy] at h ⊢
      obtain ⟨h1, h2, hni, hsi, hwn, hso, Γa, hle, hfc, hk⟩ := h
      have hx : ∃ inst, σ.insts[i]? = some inst := by
        obtain ⟨inst, _, _, _, h1', _⟩ := h1; exact ⟨inst, h1'⟩
      exact ⟨withInst_mono hσ.insts (fun _ _ x => x) h1, inBodyH_mono hσ.insts h2, hni, hsi,
        hwn.mono hσ.insts hx, hso, Γa, hle, hfc.mono hσ.insts, uty_liftW hσ hP hD hE hpt hk⟩
    | «finally» i v =>
      simp only [UTy] at h ⊢
      obtain ⟨hni, ⟨inst, hx⟩, hfd, Γc, envc, wc, nl, Tw, h1, hU, h2, h3, h4, hs, hnl, hfb, h5, h6,
        hk⟩ := h
      obtain ⟨inst', hx', -⟩ := hσ.insts _ _ hx
      obtain ⟨hr, hU', hσ', hD', hE'⟩ := below h4 h3 hs hnl h1 hU
      exact ⟨hni, ⟨inst', hx'⟩, FinDone.mono hσ.insts ⟨inst, hx⟩ hfd, Γc, envc, wc, nl, Tw, hr,
        hU', h2, h3, h4, hs, hnl, hfb, vty_mono hσ.objs h5, h6, uty_liftW hσ' hP hD' hE' hpt hk⟩
    | _ => simp only [UTy] at h
termination_by σ _ k => (σ.conts.length, k.length)

/-- The stack's typing survives a store that gains continuations, changes instance state only
within a footprint `E` (`StoreUpE`) within what the activation may enter or new (`hE`), and
keeps every instance below the bound (`PresKeep`); see `uty_liftW`. -/
theorem kty_liftW {E D : Nat → Prop} :
    ∀ {σ σ' : Store} {k : List Frame} {Γ : Ctx} {env : Env} {T : Ty} {os : List Node} {ab : Bool}
      {w n : Nat}, StoreUpE p (· < w) E σ σ' → PresKeep p D σ σ' → (∀ j, D j → n ≤ j) →
        (∀ j, E j → EntersEnv σ env j ∨ n ≤ j) → PendFz σ σ' k →
        KTy p C σ Γ env T os ab w n k → KTy p C σ' Γ env T os ab w n k
  | _, _, [], _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [KTy]
  | σ, σ', f :: k, Γ, env, T, os, ab, w, n, hσ, hP, hD, hE, hpend, h => by
    have hpt := hpend.tail
    have ab_ok : ∀ {A : List Arr} {Γ' : Ctx},
        AbOKw p C σ (fun t Γa => UTy p C σ t Γa env w n k) A Γ' env →
        AbOKw p C σ' (fun t Γa => UTy p C σ' t Γa env w n k) A Γ' env :=
      fun h => abOKw_mono hσ.insts (fun _ _ x => uty_liftW hσ hP hD hE hpt x) h
    have below : ∀ {Γc : Ctx} {envc : Env} {wc nl : Nat}, wc ≤ w → (∀ c ∈ cellsOf envc, c < w) →
        SelfLt envc n → nl ≤ n → RealW p C σ Γc envc wc → Under σ Γc envc nl env →
        RealW p C σ' Γc envc wc ∧ Under σ' Γc envc nl env ∧ StoreUpE p (· < wc) E σ σ' ∧
          (∀ j, D j → nl ≤ j) ∧ (∀ j, E j → EntersEnv σ envc j ∨ nl ≤ j) :=
      fun h6 h5 hs hnl h3 hU =>
        ⟨realW_up (hσ.toStoreUp.weaken (cellsOr_lt h5 h6)) (SelfKeep.of_pres hP hs hD)
            (refEnt_foot hσ.inE hE hU.avoid h3 hs) h3,
          hU.mono hσ.insts (fun c hc => hσ.cells c (h5 c hc)),
          hσ.weaken fun c hc => Nat.lt_of_lt_of_le hc h6,
          fun j hj => Nat.le_trans hnl (hD j hj), foot_under hE hU hnl⟩
    cases f with
    | project | glueFields | alloc | allocated | reclaim | release | trapped =>
      simp only [KTy] at h
    | destroyList =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, h2, h3, h4, Γk, hk, hle⟩ := h
      exact ⟨h1, h2, h3, fun v hv => (h4 v hv).imp fun t ht => ⟨dataVTy_up hσ.objs v t ht.1, ht.2⟩,
        Γk, kty_liftW hσ hP hD hE hpt hk, hle⟩
    | let_ =>
      simp only [KTy] at h ⊢
      obtain ⟨he, os', hos', hc, Γk, T2, os2, ab2, hk, hr⟩ := h
      refine ⟨he, os', hos', fun hT => ⟨codeLet_mono hσ.insts (hc hT).1,
        susOK_mono hσ.insts (hc hT).2.1, (hc hT).2.2⟩, Γk, T2, os2, ab2, kty_liftW hσ hP hD hE hpt hk,
        fun hT => ?_⟩
      obtain ⟨ob, h1, h2, h3, h4, h5⟩ := hr hT
      exact ⟨ob, h1, h2, h3, ab_ok h4, h5⟩
    | seq =>
      simp only [KTy] at h ⊢
      obtain ⟨he, hc, Γk, T2, os2, ab2, hk, hr⟩ := h
      refine ⟨he, fun hT => ⟨codeOK_mono hσ.insts (hc hT).1, susOK_mono hσ.insts (hc hT).2.1,
        (hc hT).2.2⟩,
        Γk, T2, os2, ab2, kty_liftW hσ hP hD hE hpt hk, fun hT => ?_⟩
      obtain ⟨h0, ob, h1, h2, h3, h4, h5⟩ := hr hT
      exact ⟨h0, ob, h1, h2, h3, ab_ok h4, h5⟩
    | if_ =>
      simp only [KTy] at h ⊢
      obtain ⟨he, hc, Γk, T2, os2, ab2, hk, hr⟩ := h
      refine ⟨he, fun hT => ⟨codeOK_mono hσ.insts (hc hT).1, codeOK_mono hσ.insts (hc hT).2.1,
        susOK_mono hσ.insts (hc hT).2.2.1, (hc hT).2.2.2⟩, Γk, T2, os2, ab2,
        kty_liftW hσ hP hD hE hpt hk, fun hT => ?_⟩
      obtain ⟨h0, ot, oe, h1, h2, h3, h4, h5, h6, h7⟩ := hr hT
      exact ⟨h0, ot, oe, h1, h2, h3, h4, ab_ok h5, h6, h7⟩
    | binR =>
      simp only [KTy] at h ⊢
      obtain ⟨he, hc, Γk, T2, ab2, hk, hr⟩ := h
      refine ⟨he, fun hT => ⟨(hc hT).1, susOK_mono hσ.insts (hc hT).2.1, (hc hT).2.2⟩, Γk, T2, ab2,
        kty_liftW hσ hP hD hE hpt hk, fun hT => ?_⟩
      obtain ⟨h0, ob, h1, h2, h3, h4⟩ := hr hT
      exact ⟨h0, ob, h1, h2, ab_ok h3, h4⟩
    | cells =>
      simp only [KTy] at h ⊢
      rcases h with ⟨env0, Γ0, he, h1, hk⟩ | ⟨hi, hk⟩
      · exact .inl ⟨env0, Γ0, he, h1, kty_liftW hσ hP hD (foot_envPre he hE) hpt hk⟩
      · exact .inr ⟨inertCells_up hσ.toStoreUp hi, kty_liftW hσ hP hD hE hpt hk⟩
    | binL | event =>
      simp only [KTy] at h ⊢
      obtain ⟨T2, hk, hr⟩ := h
      exact ⟨T2, kty_liftW hσ hP hD hE hpt hk, hr⟩
    | args rest done env' th =>
      simp only [KTy] at h ⊢
      obtain ⟨he, hc, hts, hte, ts, R, dos, Γk, T2, os2, ab2, h1, h2, h3, h4, hk, hr⟩ := h
      refine ⟨he, fun hT => ⟨(hc hT).1, susOK_mono hσ.insts (hc hT).2.1, (hc hT).2.2⟩,
        thenSus_mono hσ.insts hts, hte,
        ts, R, dos, Γk, T2, os2, ab2, thenTy_mono hσ.insts h1, h2, ?_, h4,
        kty_liftW hσ hP hD hE hpt hk, fun hT => ?_⟩
      · intro hT' j v hj
        obtain ⟨tj, osj, h5, h6, h7⟩ := h3 hT' j v hj
        exact ⟨tj, osj, h5, h6, h7.mono hσ.objs hσ.insts (fun c hc => hσ.cells c hc)
          (hσ.toStoreUp.hops_grow fun c hc => hc) hσ.writes
          (fun hnf => hpend v (Or.inl ⟨rest, done, env', th, List.mem_cons_self ..,
            List.mem_of_getElem? hj⟩) fun l ep wr hv => ⟨vty_rootIn (hv ▸ h7.vty), hnf l ep wr hv⟩)⟩
      · obtain ⟨h5, hok, pos, hA, hB, hC, Γf, arr, dead, aos, h6, h7, h8, h9⟩ := hr hT
        exact ⟨h5, hok, pos, hA, hB, hC, Γf, arr, dead, aos, h6, h7, ab_ok h8, fun hd =>
          ⟨(h9 hd).1, ThenK.mono hσ.insts (fun _ _ x => uty_liftW hσ hP hD hE hpt x) h1 (h9 hd).2⟩⟩
    | assign =>
      simp only [KTy] at h ⊢
      obtain ⟨he, Γk, T2, hk, hr⟩ := h
      exact ⟨he, Γk, T2, kty_liftW hσ hP hD hE hpt hk, hr⟩
    | call =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, hp, h2, Γc, envc, wc, nl, abc, osc, h3, hU, h4, h5, h6, hs, hnl, hfb, hch, hcr,
        hk⟩ := h
      obtain ⟨hr, hU', hσ', hD', hE'⟩ := below h6 h5 hs hnl h3 hU
      exact ⟨h1, hp, h2, Γc, envc, wc, nl, abc, osc, hr, hU', h4, h5, h6, hs, hnl, hfb,
        fun hT => CallHops.mono hσ.objs hσ.insts (fun c hc => hσ.cells c hc) (hσ.hops w fun c hc => hc).1
          (hσ.hops_grow fun c hc => Nat.lt_of_lt_of_le hc h6) hσ.writes h6 (hch hT),
        fun hT => (hcr hT).mono hσ.insts hU.old,
        kty_liftW hσ' hP hD' hE' hpt hk⟩
    | guard =>
      simp only [KTy] at h ⊢
      obtain ⟨Γ0, Γk, ab0, hk, hr⟩ := h
      exact ⟨Γ0, Γk, ab0, kty_liftW hσ hP hD hE hpt hk, hr⟩
    | cleanup =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, h2, h3, hpw⟩ := h
      exact ⟨h1, payOK_mono hσ.insts hσ.objs h2,
        fun hT => ⟨(h3 hT).1, uty_liftW hσ hP hD hE hpt (h3 hT).2⟩, hpw.up hσ.toStoreUp⟩
    | dropBody =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, h2, Γc, envc, wc, nl, h3, hU, h4, h5, h6, hs, hnl, hfb, hk⟩ := h
      obtain ⟨hr, hU', hσ', hD', hE'⟩ := below h6 h5 hs hnl h3 hU
      exact ⟨h1, h2, Γc, envc, wc, nl, hr, hU', h4, h5, h6, hs, hnl, hfb,
        kty_liftW hσ' hP hD' hE' hpt hk⟩
    | withBody =>
      simp only [KTy] at h ⊢
      obtain ⟨hb, x, env0, Γ0, h1, hwn, h2, hk⟩ := h
      subst h1
      exact ⟨inBodyH_mono hσ.insts hb, x, env0, Γ0, rfl, hwn.mono hσ.insts hb.inst, h2,
        kty_liftW hσ hP hD (foot_withBody hE hwn) hpt hk⟩
    | withOuter i =>
      simp only [KTy] at h ⊢
      obtain ⟨hw, hb, hni, hsi, hwn, hso⟩ := h
      have hx : ∃ inst, σ.insts[i]? = some inst := by
        obtain ⟨inst, _, _, _, h1, _⟩ := hw
        exact ⟨inst, h1⟩
      exact ⟨withInst_mono hσ.insts (fun _ _ ⟨Γa, h1, h2, Γk, abk, h3, hk⟩ =>
        ⟨Γa, fun hT => ⟨(h1 hT).1, (h1 hT).2.mono hσ.insts⟩, fun hf hT =>
          ⟨(h2 hf hT).1, fun t ht =>
            uty_liftW hσ hP hD hE hpt ((h2 hf hT).2 t (escVia_back hσ.insts hx ht))⟩,
          Γk, abk, h3, kty_liftW hσ hP hD hE hpt hk⟩) hw, inBodyH_mono hσ.insts hb, hni,
        hsi, hwn.mono hσ.insts hx, hso⟩
    | «finally» =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, ⟨inst, hi⟩, hni, hfd, Γc, envc, wc, nl, Tw, osw, abw, h3, hU, h4, h5, h6, hs, hnl,
        hfb, h7, hva, hk⟩ := h
      obtain ⟨inst', hi', -⟩ := hσ.insts _ _ hi
      obtain ⟨hr, hU', hσ', hD', hE'⟩ := below h6 h5 hs hnl h3 hU
      have hv' := h7.mono_cells hσ.objs hσ.insts (fun c hc => hσ.cells c (h5 c hc))
        (fun c hc => hσ.cells c (Nat.lt_of_lt_of_le hc h6))
        (hσ.hops_grow fun c hc => Nat.lt_of_lt_of_le hc h6) (hσ.writes.weaken (cellsOr_lt h5 h6))
        (SelfKeep.of_pres hP hs hD) h3.real (valEnt_foot hσ.inE hE hva h7 hs)
      exact ⟨h1, ⟨inst', hi'⟩, hni, fun hT => FinDone.mono hσ.insts ⟨inst, hi⟩ (hfd hT), Γc, envc,
        wc, nl, Tw, osw, abw, hr, hU', h4, h5, h6, hs, hnl, hfb, hv', hva.mono hσ.insts hU.old,
        kty_liftW hσ' hP hD' hE' hpt hk⟩
    | clause i op cs ex =>
      simp only [KTy] at h ⊢
      rcases h with ⟨hsa, hx0, hi, hk⟩ | ⟨hx, ⟨inst, hi0⟩, h1, hpin, hns, hs⟩
      · exact .inl ⟨suspAt_mono hσ.insts hsa, hx0.mono hσ.insts, inertCells_up hσ.toStoreUp hi,
          kty_liftW hσ hP hD hE hpt hk⟩
      obtain ⟨inst', hi0', -⟩ := hσ.insts _ _ hi0
      have hil : i < σ.insts.length := (List.getElem?_eq_some_iff.mp hi0).1
      refine .inr ⟨hx.mono hσ.insts, ⟨inst', hi0'⟩, h1, hpin, fun hn => ?_, fun hsp => ?_⟩
      · obtain ⟨h2, Γc, envc, wc, nl, abc, osc, h3, hU, h4, h5, h6, hsl, hnl, hfb, hch, hk⟩ :=
          hns (fun hs => hn (suspAt_mono hσ.insts hs))
        obtain ⟨hr, hU', hσ', hD', hE'⟩ := below h6 h5 hsl hnl h3 hU
        exact ⟨fun hT => ⟨(h2 hT).1, fun hR => ⟨((h2 hT).2 hR).1,
            ((h2 hT).2 hR).2.mono hσ.insts (OpS.mono hσ.insts ⟨inst, hi0⟩)
              (OpI.mono hσ.insts ⟨inst, hi0⟩)⟩⟩,
          Γc, envc, wc, nl, abc, osc, hr, hU', h4, h5, h6, hsl, hnl, hfb,
          fun hT => ⟨CallHops.mono hσ.objs hσ.insts (fun c hc => hσ.cells c hc)
            (hσ.hops w fun c hc => hc).1
            (hσ.hops_grow fun c hc => Nat.lt_of_lt_of_le hc h6) hσ.writes h6 (hch hT).1,
            (hch hT).2.mono hσ.insts hil fun j hj => hj.back hσ.insts ⟨inst, hi0⟩⟩,
          kty_liftW hσ' hP hD' hE' hpt hk⟩
      · obtain ⟨hT, b, hb, hwb, hbl, hc⟩ := hs (suspAt_back hσ.insts ⟨inst, hi0⟩ hsp)
        refine ⟨hT, b, hb, hwb, Nat.lt_of_lt_of_le hbl hσ.length, fun c hh => ?_⟩
        -- the binder held its continuation already
        have hh0 : HoldsCont σ.cells b c := by
          obtain ⟨cell', h1', h2'⟩ := hh
          obtain ⟨cell'', h1'', h2''⟩ := hσ.vals b (σ.cells[b]'hbl) (List.getElem?_eq_getElem hbl)
          rw [h1'] at h1''; cases h1''
          rcases h2'' with h2'' | h2''
          · exact ⟨_, List.getElem?_eq_getElem hbl, h2'' ▸ h2'⟩
          · rw [h2''] at h2'; cases h2'
        obtain ⟨hcl, F, hF, hF0, Tc, osc, Γt, envt, abt, wt, nl, hres, hr, hU, he, hlt, hwt, hsl,
          hnl, hfb, hk, hch, ho⟩ := hc c hh0
        have hD' : ∀ j, D j → nl ≤ j := fun j hj => Nat.le_trans hnl (hD j hj)
        have hE' := foot_trunc (foot_under hE hU hnl) c
        have hr' := realW_up (hσ.toStoreUp.weaken (cellsOr_lt hlt hwt)) (SelfKeep.of_pres hP hsl hD)
          (refEnt_foot hσ.inE hE hU.avoid hr hsl) hr
        refine ⟨hσ.conts_lt hcl, F, by rw [hσ.conts_get hcl]; exact hF, hF0, Tc, osc, Γt, envt,
          abt, wt, nl, resTy_mono hσ.insts hres, hr',
          hU.mono hσ.insts (fun x hx => hσ.cells x (hlt x hx)), he, hlt, hwt, hsl, hnl, hfb,
          kty_liftW ((hσ.trunc c).weaken fun x hx => Nat.lt_of_lt_of_le hx hwt) (hP.trunc c) hD'
            hE' (hpt.trunc hF) hk,
          fun hT => ⟨CallHops.mono hσ.objs hσ.insts (fun c hc => hσ.cells c hc)
            (hσ.hops w fun c hc => hc).1
            (hσ.hops_grow fun c hc => Nat.lt_of_lt_of_le hc hwt) hσ.writes hwt (hch hT).1,
            (hch hT).2.mono hσ.insts hil fun _ h => h⟩,
          fun hon => ?_⟩
        obtain ⟨Γu, hru, hau, hfu, hu⟩ := ho (onceAt_back hσ.insts ⟨inst, hi0⟩ hon)
        exact ⟨Γu, realW_up (hσ.toStoreUp.weaken (cellsOr_lt hlt hwt)) (SelfKeep.of_pres hP hsl hD)
          (refEnt_foot hσ.inE hE hau hru hsl) hru,
          hau.mono hσ.insts (fun x hx => hσ.cells x (hlt x hx)) hU.old, hfu,
          uty_liftW ((hσ.trunc c).weaken fun x hx => Nat.lt_of_lt_of_le hx hwt) (hP.trunc c) hD'
            hE' (hpt.trunc hF) hu⟩
    | terminal =>
      simp only [KTy] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.up hσ.toStoreUp⟩
    | abort =>
      simp only [KTy] at h ⊢
      exact ⟨fun hT => ⟨withInst_mono hσ.insts (fun _ _ x => x) (h.1 hT).1,
        uty_liftW hσ hP hD hE hpt (h.1 hT).2.1, (h.1 hT).2.2⟩, h.2.up hσ.toStoreUp⟩
    | match_ =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, hc, Γk, T2, os2, ab2, hk, hc2⟩ := h
      refine ⟨h1, fun hT => ⟨codeArms_mono hσ.insts (hc hT).1, susOK_mono hσ.insts (hc hT).2.1,
        (hc hT).2.2⟩,
        Γk, T2, os2, ab2, kty_liftW hσ hP hD hE hpt hk, fun hT => ?_⟩
      obtain ⟨en, n', obs, e1, e2, e3, e4, e5, e6⟩ := hc2 hT
      exact ⟨en, n', obs, e1, e2, e3, e4, e5, ab_ok e6⟩
    | resume =>
      simp only [KTy] at h ⊢
      obtain ⟨he, ⟨Γk, ab2, hk⟩, hr⟩ := h
      exact ⟨he, ⟨Γk, ab2, kty_liftW hσ hP hD hE hpt hk⟩,
        fun hT => ⟨(hr hT).1, (hr hT).2.1, tailK_mono hσ.insts (hr hT).2.2.1, (hr hT).2.2.2⟩⟩
    | resumeRet => simp only [KTy] at h ⊢; exact kty_liftW hσ hP hD hE hpt h
termination_by σ _ k => (σ.conts.length, k.length)

end

/-- `uty_liftW`, the footprint condition last: automatic for an empty footprint. -/
theorem uty_lift {E D : Nat → Prop} {σ σ' : Store} {k : List Frame} {t : Nat} {Γ : Ctx}
    {env : Env} {w n : Nat} (hσ : StoreUpE p (· < w) E σ σ') (hP : PresKeep p D σ σ')
    (hD : ∀ j, D j → n ≤ j) (hpend : PendFz σ σ' k) (h : UTy p C σ t Γ env w n k)
    (hE : ∀ j, E j → EntersEnv σ env j ∨ n ≤ j := by exact fun _ h => False.elim h) :
    UTy p C σ' t Γ env w n k :=
  uty_liftW hσ hP hD hE hpend h

/-- `kty_liftW`, the footprint condition last: automatic for an empty footprint. -/
theorem kty_lift {E D : Nat → Prop} {σ σ' : Store} {k : List Frame} {Γ : Ctx} {env : Env}
    {T : Ty} {os : List Node} {ab : Bool} {w n : Nat} (hσ : StoreUpE p (· < w) E σ σ')
    (hP : PresKeep p D σ σ') (hD : ∀ j, D j → n ≤ j) (hpend : PendFz σ σ' k)
    (h : KTy p C σ Γ env T os ab w n k)
    (hE : ∀ j, E j → EntersEnv σ env j ∨ n ≤ j := by exact fun _ h => False.elim h) :
    KTy p C σ' Γ env T os ab w n k :=
  kty_liftW hσ hP hD hE hpend h

/-! ## Rest substitution -/

/-- The environment's cells and the watermark lie below `N`. -/
def Below (N : Nat) (env : Env) (w : Nat) : Prop := (∀ c ∈ cellsOf env, c < N) ∧ w ≤ N

theorem Below.caller {N w wc : Nat} {env envc : Env} (hb : Below N env w)
    (h1 : ∀ c ∈ cellsOf envc, c < w) (h2 : wc ≤ w) : Below N envc wc :=
  ⟨fun c hc => Nat.lt_of_lt_of_le (h1 c hc) hb.2, Nat.le_trans h2 hb.2⟩

theorem Below.sub {N w : Nat} {env env0 : Env} (hb : Below N env w)
    (h : ∀ c ∈ cellsOf env0, c ∈ cellsOf env) : Below N env0 w :=
  ⟨fun c hc => hb.1 c (h c hc), hb.2⟩

theorem Below.cellsPre {N w : Nat} {P : Entry → Prop} {L : List Nat} {env env0 : Env}
    {Γ Γ0 : Ctx} (hb : Below N env w) (h : CellsPre P L env Γ env0 Γ0) : Below N env0 w :=
  hb.sub fun c hc => by rw [cellsPre_cellsOf h]; exact List.mem_append_right _ hc

theorem Below.cap {N w i : Nat} {x : String} {env0 : Env} (hb : Below N ((x, .cap i) :: env0) w) :
    Below N env0 w :=
  hb.sub fun c hc => by simp only [cellsOf]; exact hc

theorem envPre_cellsOf : ∀ {L : List Nat} {env env0 : Env}, EnvPre L env env0 →
    cellsOf env = L ++ cellsOf env0
  | [], _, _, h => by rw [h]; rfl
  | _ :: _, _, _, ⟨x, env', h1, h⟩ => by rw [h1, cellsOf, envPre_cellsOf h]; rfl

theorem Below.envPre {N w : Nat} {L : List Nat} {env env0 : Env} (hb : Below N env w)
    (h : EnvPre L env env0) : Below N env0 w :=
  hb.sub fun c hc => by rw [envPre_cellsOf h]; exact List.mem_append_right _ hc

section
variable {σ : Store} {Γ : Ctx} {env : Env} {kn : String} {canc : Bool}

/-- The clause a tail finds lies in `F` when `k` starts with no scope end or clause; what lies
below `F` may be replaced. -/
theorem tailK_repl {F k k' : List Frame}
    (hk : ∀ f, k.head? = some f → (∀ cs, f ≠ .cells cs) ∧ ∀ i op cs ex, f ≠ .clause i op cs ex)
    (h : TailK p C σ Γ env kn canc (F ++ k)) : TailK p C σ Γ env kn canc (F ++ k') := by
  obtain ⟨CP, i, op, cs, rest, b, inst, hd, caps, cl, od, hF, hCP, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, h11⟩ := h
  rcases List.append_eq_append_iff.mp hF with ⟨a', rfl, hka⟩ | ⟨c', rfl, hc'⟩
  · exfalso
    cases a' with
    | nil => exact (hk _ (by rw [hka]; rfl)).2 i op cs _ rfl
    | cons d a'' =>
      obtain ⟨cs', hd'⟩ := hCP d (by simp)
      exact (hk d (by rw [hka]; rfl)).1 cs' hd'
  · cases c' with
    | nil =>
      exfalso
      simp only [List.nil_append] at hc'
      exact (hk _ (by rw [← hc']; rfl)).2 i op cs _ rfl
    | cons d c'' =>
      simp only [List.cons_append, List.cons.injEq] at hc'
      obtain ⟨rfl, rfl⟩ := hc'
      exact ⟨CP, i, op, cs, c'' ++ k', b, inst, hd, caps, cl, od, by simp, hCP, h1, h2, h3, h4, h5,
        h6, h7, h8, h9, h10, h11⟩

variable {A X B : List Frame}
  (hhd : ∀ f, (A ++ B).head? = some f → (∀ cs, f ≠ .cells cs) ∧ ∀ i op cs ex, f ≠ .clause i op cs ex)
include hhd

theorem tailK_sub {F : List Frame} (h : TailK p C σ Γ env kn canc (F ++ A ++ B)) :
    TailK p C σ Γ env kn canc (F ++ A ++ X ++ B) := by
  have := tailK_repl (F := F) (k := A ++ B) (k' := A ++ X ++ B) hhd
    (by simpa only [List.append_assoc] using h)
  simpa only [List.append_assoc] using this

theorem codeOK_sub {F : List Frame} {e : Expr} (h : CodeOK p C σ Γ env (F ++ A ++ B) e) :
    CodeOK p C σ Γ env (F ++ A ++ X ++ B) e :=
  h.imp id fun ⟨kn, h1, hs, ha, h2⟩ => ⟨kn, h1, hs, ha, tailK_sub hhd h2⟩

theorem codeLet_sub {F : List Frame} {x : String} {e : Expr}
    (h : CodeLet p C σ Γ env (F ++ A ++ B) x e) : CodeLet p C σ Γ env (F ++ A ++ X ++ B) x e :=
  h.imp id fun ⟨kn, h1, hs, ha, h2, h3⟩ => ⟨kn, h1, hs, ha, h2, tailK_sub hhd h3⟩

theorem codeArms_sub {F : List Frame} {pats : List Pat} {bodies : List Expr}
    (h : CodeArms p C σ Γ env (F ++ A ++ B) pats bodies) :
    CodeArms p C σ Γ env (F ++ A ++ X ++ B) pats bodies :=
  fun j pat e h1 h2 => (h j pat e h1 h2).imp id fun ⟨kn, h3, hs, ha, h4, h5⟩ =>
    ⟨kn, h3, hs, ha, h4, tailK_sub hhd h5⟩

end

theorem susOK_sub {σ : Store} {X : List Frame} (hX : FreshWB σ X) {Γ : Ctx} {env : Env}
    {A B : List Frame} (h : SusOK σ Γ env (A ++ B)) : SusOK σ Γ env (A ++ X ++ B) :=
  fun x i s hl hf => ⟨inBodyS_ins hX (h x i s hl hf).1 A B rfl, inBodyH_ins hX (h x i s hl hf).2 A B rfl⟩

theorem FinOK.sub {Γ : Ctx} {env : Env} {n : Nat} {k k' : List Frame} (h : FinOK Γ env n k)
    (hk : ∀ j v, Frame.finally j v ∈ k → Frame.finally j v ∈ k') :
    FinOK Γ env n k' := ⟨h.1, h.2.sub hk⟩

theorem ins_subset {F A X B : List Frame} : ∀ f, f ∈ F ++ A ++ B → f ∈ F ++ A ++ X ++ B := by
  intro a ha
  simp only [List.mem_append] at ha ⊢
  rcases ha with (h | h) | h
  · exact .inl (.inl (.inl h))
  · exact .inl (.inl (.inr h))
  · exact .inr h

theorem ins_subset2 {F2 F A X B : List Frame} :
    ∀ f, f ∈ F2 ++ (F ++ A ++ B) → f ∈ F2 ++ (F ++ A ++ X ++ B) := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (ins_subset _ h)

/-- Frames inserted into the stack keep its `finally` frames. -/
theorem FinOK.ins {Γ : Ctx} {env : Env} {n : Nat} {F A X B : List Frame}
    (h : FinOK Γ env n (F ++ A ++ B)) : FinOK Γ env n (F ++ A ++ X ++ B) :=
  h.sub fun _ _ hv => ins_subset _ hv

mutual

/-- An abort path from above a continuation's frames `F` survives frames `X` inserted below
them, given that it survives them right above the insertion. -/
theorem uty_subst {N : Nat} {S : Store → Prop} {A X B : List Frame}
    (hS : ∀ σ c, S σ → S (σ.trunc c)) (hX : ∀ f ∈ X, (∀ j, f ≠ .withBody j) ∧ ∀ σ, S σ →
      ¬ PinQ σ f ∧ ∀ i op cs ex, f = .clause i op cs ex → ∀ c ∈ cs, c < σ.cells.length)
    (hhd : ∀ f, (A ++ B).head? = some f → (∀ cs, f ≠ .cells cs) ∧ ∀ i op cs ex, f ≠ .clause i op cs ex)
    (HK : ∀ σ Γ env T os ab w n, S σ → Below N env w → KTy p C σ Γ env T os ab w n (A ++ B) →
      KTy p C σ Γ env T os ab w n (A ++ X ++ B))
    (HU : ∀ σ t Γ env w n, S σ → Below N env w → UTy p C σ t Γ env w n (A ++ B) →
      UTy p C σ t Γ env w n (A ++ X ++ B)) :
    ∀ {σ : Store} {F : List Frame} {t : Nat} {Γ : Ctx} {env : Env} {w n : Nat}, S σ →
      Below N env w →
      UTy p C σ t Γ env w n (F ++ A ++ B) → UTy p C σ t Γ env w n (F ++ A ++ X ++ B)
  | σ, [], t, Γ, env, w, n, hσ, hb, h => by
    simpa only [List.nil_append] using
      HU σ t Γ env w n hσ hb (by simpa only [List.nil_append] using h)
  | σ, f :: F, t, Γ, env, w, n, hσ, hb, h => by
    have hXf : FreshWB σ X := freshWB_of fun f hf => (hX f hf).1
    simp only [List.cons_append] at h ⊢
    cases f with
    | let_ | seq | if_ | binR | binL | event | abort | match_ | resume | resumeRet | assign =>
      simp only [UTy] at h ⊢; exact uty_subst hS hX hhd HK HU hσ hb h
    | cells cs =>
      simp only [UTy] at h ⊢
      rcases h with ⟨env0, Γ0, h1, hk⟩ | ⟨hi, hk⟩
      · exact .inl ⟨env0, Γ0, h1, uty_subst hS hX hhd HK HU hσ (hb.cellsPre h1) hk⟩
      · exact .inr ⟨hi, uty_subst hS hX hhd HK HU hσ hb hk⟩
    | args rest done env' th =>
      simp only [UTy] at h ⊢
      exact ⟨h.1, uty_subst hS hX hhd HK HU hσ hb h.2⟩
    | call cs =>
      simp only [UTy] at h ⊢
      obtain ⟨h1, h2, hp, Γc, envc, wc, nl, h3, hav, h4, h5, h6, hs, hnl, hfb, hk⟩ := h
      exact ⟨h1, h2, hp, Γc, envc, wc, nl, h3, hav, h4, h5, h6, hs, hnl, hfb.ins,
        uty_subst hS hX hhd HK HU hσ (hb.caller h5 h6) hk⟩
    | clause i op cs ex =>
      simp only [UTy] at h ⊢
      rcases h with ⟨hsa, hx0, hi, hk⟩ |
        ⟨hns, hi0, hx, h1, h2, hp, Γc, envc, wc, nl, h3, hav, h4, h5, h6, hs, hnl, hfb, hk⟩
      · exact .inl ⟨hsa, hx0, hi, uty_subst hS hX hhd HK HU hσ hb hk⟩
      · exact .inr ⟨hns, hi0, hx, h1, h2, hp, Γc, envc, wc, nl, h3, hav, h4, h5, h6, hs, hnl,
          hfb.ins, uty_subst hS hX hhd HK HU hσ (hb.caller h5 h6) hk⟩
    | guard g env' =>
      simp only [UTy] at h ⊢
      obtain ⟨h1, Γ0, A0, og, h2, h3, h4, h5, h6, hw2, hsus, hk, hpb⟩ := h
      exact ⟨h1, Γ0, A0, og, h2, h3, h4, h5, h6, hw2, susOK_sub hXf hsus,
        fun hn => ⟨(hk hn).1, uty_subst hS hX hhd HK HU hσ hb (hk hn).2⟩,
        PinBelow.ins (P := F ++ A) (fun f hf => ((hX f hf).2 σ hσ).1)
          (fun i op cs ex hm => ((hX _ hm).2 σ hσ).2 i op cs ex rfl) hpb⟩
    | withBody i =>
      simp only [UTy] at h ⊢
      obtain ⟨hex, hbd, x, e, env0, Γ0, rfl, h4, hwn, hso, hne, heq⟩ := h
      exact ⟨hex, inBodyH_ins hXf hbd _ B rfl, x, e, env0, Γ0, rfl, h4, hwn, hso,
        fun hn => uty_subst hS hX hhd HK HU hσ hb.cap (hne hn),
        fun hti => withInst_mono (InstsLe.refl σ) (fun _ _ ⟨Γk, e1, e2, e3⟩ =>
          ⟨Γk, e1, kty_subst hS hX hhd HK HU hσ hb.cap e2,
            fun t' ht' => uty_subst hS hX hhd HK HU hσ hb.cap (e3 t' ht')⟩) (heq hti)⟩
    | withOuter i =>
      simp only [UTy] at h ⊢
      obtain ⟨h1, h2, hni, hsi, hwn, hso, Γa, hle, hfc, hk⟩ := h
      exact ⟨h1, inBodyH_ins hXf h2 _ B rfl, hni, hsi, hwn, hso, Γa, hle, hfc,
        uty_subst hS hX hhd HK HU hσ hb hk⟩
    | «finally» i v =>
      simp only [UTy] at h ⊢
      obtain ⟨hni, hx, hfd, Γc, envc, wc, nl, Tw, h1, hav, h2, h3, h4, hs, hnl, hfb, h5, h6, hk⟩ := h
      exact ⟨hni, hx, hfd, Γc, envc, wc, nl, Tw, h1, hav, h2, h3, h4, hs, hnl, hfb.ins, h5, h6,
        uty_subst hS hX hhd HK HU hσ (hb.caller h3 h4) hk⟩
    | _ => simp only [UTy] at h
termination_by σ F => (σ.conts.length, F.length)

/-- A stack typing with a continuation's frames `F` on top survives frames `X` inserted below
them, given that it survives them right above the insertion. -/
theorem kty_subst {N : Nat} {S : Store → Prop} {A X B : List Frame}
    (hS : ∀ σ c, S σ → S (σ.trunc c)) (hX : ∀ f ∈ X, (∀ j, f ≠ .withBody j) ∧ ∀ σ, S σ →
      ¬ PinQ σ f ∧ ∀ i op cs ex, f = .clause i op cs ex → ∀ c ∈ cs, c < σ.cells.length)
    (hhd : ∀ f, (A ++ B).head? = some f → (∀ cs, f ≠ .cells cs) ∧ ∀ i op cs ex, f ≠ .clause i op cs ex)
    (HK : ∀ σ Γ env T os ab w n, S σ → Below N env w → KTy p C σ Γ env T os ab w n (A ++ B) →
      KTy p C σ Γ env T os ab w n (A ++ X ++ B))
    (HU : ∀ σ t Γ env w n, S σ → Below N env w → UTy p C σ t Γ env w n (A ++ B) →
      UTy p C σ t Γ env w n (A ++ X ++ B)) :
    ∀ {σ : Store} {F : List Frame} {Γ : Ctx} {env : Env} {T : Ty} {os : List Node} {ab : Bool}
      {w n : Nat}, S σ → Below N env w → KTy p C σ Γ env T os ab w n (F ++ A ++ B) →
        KTy p C σ Γ env T os ab w n (F ++ A ++ X ++ B)
  | σ, [], Γ, env, T, os, ab, w, n, hσ, hb, h => by
    simpa only [List.nil_append] using HK σ Γ env T os ab w n hσ hb
      (by simpa only [List.nil_append] using h)
  | σ, f :: F, Γ, env, T, os, ab, w, n, hσ, hb, h => by
    have hXf : FreshWB σ X := freshWB_of fun f hf => (hX f hf).1
    have hpb : PinBelow σ (F ++ A ++ B) w → PinBelow σ (F ++ A ++ X ++ B) w := fun h' =>
      PinBelow.ins (P := F ++ A) (fun f hf => ((hX f hf).2 σ hσ).1)
        (fun i op cs ex hm => ((hX _ hm).2 σ hσ).2 i op cs ex rfl) h'
    have ab_ok : ∀ {A' : List Arr} {Γ' : Ctx},
        AbOKw p C σ (fun t Γa => UTy p C σ t Γa env w n (F ++ A ++ B)) A' Γ' env →
        AbOKw p C σ (fun t Γa => UTy p C σ t Γa env w n (F ++ A ++ X ++ B)) A' Γ' env :=
      fun h => abOKw_mono (InstsLe.refl σ) (fun _ _ x => uty_subst hS hX hhd HK HU hσ hb x) h
    simp only [List.cons_append] at h ⊢
    cases f with
    | project | glueFields | alloc | allocated | reclaim | release | trapped =>
      simp only [KTy] at h
    | destroyList =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, h2, h3, h4, Γk, hk, hle⟩ := h
      exact ⟨h1, h2, h3, h4, Γk, kty_subst hS hX hhd HK HU hσ hb hk, hle⟩
    | let_ =>
      simp only [KTy] at h ⊢
      obtain ⟨he, os', hos', hc, Γk, T2, os2, ab2, hk, hr⟩ := h
      refine ⟨he, os', hos', fun hT => ⟨codeLet_sub hhd (hc hT).1, susOK_sub hXf (hc hT).2.1,
        (hc hT).2.2⟩,
        Γk, T2, os2, ab2, kty_subst hS hX hhd HK HU hσ hb hk, fun hT => ?_⟩
      obtain ⟨ob, h1, h2, h3, h4, h5⟩ := hr hT
      exact ⟨ob, h1, h2, h3, ab_ok h4, h5⟩
    | seq =>
      simp only [KTy] at h ⊢
      obtain ⟨he, hc, Γk, T2, os2, ab2, hk, hr⟩ := h
      refine ⟨he, fun hT => ⟨codeOK_sub hhd (hc hT).1, susOK_sub hXf (hc hT).2.1, (hc hT).2.2⟩,
        Γk, T2, os2, ab2, kty_subst hS hX hhd HK HU hσ hb hk, fun hT => ?_⟩
      obtain ⟨h0, ob, h1, h2, h3, h4, h5⟩ := hr hT
      exact ⟨h0, ob, h1, h2, h3, ab_ok h4, h5⟩
    | if_ =>
      simp only [KTy] at h ⊢
      obtain ⟨he, hc, Γk, T2, os2, ab2, hk, hr⟩ := h
      refine ⟨he, fun hT => ⟨codeOK_sub hhd (hc hT).1, codeOK_sub hhd (hc hT).2.1,
        susOK_sub hXf (hc hT).2.2.1, (hc hT).2.2.2⟩, Γk, T2, os2, ab2,
        kty_subst hS hX hhd HK HU hσ hb hk,
        fun hT => ?_⟩
      obtain ⟨h0, ot, oe, h1, h2, h3, h4, h5, h6, h7⟩ := hr hT
      exact ⟨h0, ot, oe, h1, h2, h3, h4, ab_ok h5, h6, h7⟩
    | binR =>
      simp only [KTy] at h ⊢
      obtain ⟨he, hc, Γk, T2, ab2, hk, hr⟩ := h
      refine ⟨he, fun hT => ⟨(hc hT).1, susOK_sub hXf (hc hT).2.1, (hc hT).2.2⟩, Γk, T2, ab2,
        kty_subst hS hX hhd HK HU hσ hb hk, fun hT => ?_⟩
      obtain ⟨h0, ob, h1, h2, h3, h4⟩ := hr hT
      exact ⟨h0, ob, h1, h2, ab_ok h3, h4⟩
    | cells =>
      simp only [KTy] at h ⊢
      rcases h with ⟨env0, Γ0, he, h1, hk⟩ | ⟨hi, hk⟩
      · exact .inl ⟨env0, Γ0, he, h1, kty_subst hS hX hhd HK HU hσ (hb.envPre he) hk⟩
      · exact .inr ⟨hi, kty_subst hS hX hhd HK HU hσ hb hk⟩
    | binL | event =>
      simp only [KTy] at h ⊢
      obtain ⟨T2, hk, hr⟩ := h
      exact ⟨T2, kty_subst hS hX hhd HK HU hσ hb hk, hr⟩
    | args =>
      simp only [KTy] at h ⊢
      obtain ⟨he, hc, hts, hte, ts, R, dos, Γk, T2, os2, ab2, h1, h2, h3, h4, hk, hr⟩ := h
      refine ⟨he, fun hT => ⟨(hc hT).1, susOK_sub hXf (hc hT).2.1, (hc hT).2.2⟩,
        thenSus_ins hXf hts _ B rfl, hte,
        ts, R, dos, Γk, T2, os2, ab2, h1, h2, h3, h4, kty_subst hS hX hhd HK HU hσ hb hk,
        fun hT => ?_⟩
      obtain ⟨h5, hok, pos, hA, hB, hC, Γf, arr, dead, aos, h6, h7, h8, h9⟩ := hr hT
      exact ⟨h5, hok, pos, hA, hB, hC, Γf, arr, dead, aos, h6, h7, ab_ok h8, fun hd =>
        ⟨(h9 hd).1, ThenK.imp (fun _ _ x => uty_subst hS hX hhd HK HU hσ hb x) (h9 hd).2⟩⟩
    | assign =>
      simp only [KTy] at h ⊢
      obtain ⟨he, Γk, T2, hk, hr⟩ := h
      exact ⟨he, Γk, T2, kty_subst hS hX hhd HK HU hσ hb hk, hr⟩
    | call =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, hp, h2, Γc, envc, wc, nl, abc, osc, h3, hav, h4, h5, h6, hs, hnl, hfb, hch, hcr,
        hk⟩ := h
      exact ⟨h1, hp, h2, Γc, envc, wc, nl, abc, osc, h3, hav, h4, h5, h6, hs, hnl, hfb.ins, hch,
        hcr, kty_subst hS hX hhd HK HU hσ (hb.caller h5 h6) hk⟩
    | guard =>
      simp only [KTy] at h ⊢
      obtain ⟨Γ0, Γk, ab0, hk, hr⟩ := h
      exact ⟨Γ0, Γk, ab0, kty_subst hS hX hhd HK HU hσ hb hk, hr⟩
    | cleanup =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, h2, h3, hpw⟩ := h
      exact ⟨h1, h2, fun hT => ⟨(h3 hT).1, uty_subst hS hX hhd HK HU hσ hb (h3 hT).2⟩, hpb hpw⟩
    | dropBody =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, h2, Γc, envc, wc, nl, h3, hU, h4, h5, h6, hs, hnl, hfb, hk⟩ := h
      exact ⟨h1, h2, Γc, envc, wc, nl, h3, hU, h4, h5, h6, hs, hnl, hfb.ins,
        kty_subst hS hX hhd HK HU hσ (hb.caller h5 h6) hk⟩
    | withBody =>
      simp only [KTy] at h ⊢
      obtain ⟨hbd, x, env0, Γ0, rfl, hwn, h2, hk⟩ := h
      exact ⟨inBodyH_ins hXf hbd _ B rfl, x, env0, Γ0, rfl, hwn, h2,
        kty_subst hS hX hhd HK HU hσ hb.cap hk⟩
    | withOuter i =>
      simp only [KTy] at h ⊢
      obtain ⟨hw, hbd, hni, hsi, hwn, hso⟩ := h
      exact ⟨withInst_mono (InstsLe.refl σ) (fun _ _ ⟨Γa, e0, e1, Γk, abk, e2, e3⟩ =>
        ⟨Γa, e0, fun hf hT =>
          ⟨(e1 hf hT).1, fun t ht => uty_subst hS hX hhd HK HU hσ hb ((e1 hf hT).2 t ht)⟩,
          Γk, abk, e2, kty_subst hS hX hhd HK HU hσ hb e3⟩) hw, inBodyH_ins hXf hbd _ B rfl, hni,
        hsi, hwn, hso⟩
    | «finally» =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, hi, hni, hfd, Γc, envc, wc, nl, Tw, osw, abw, h3, hav, h4, h5, h6, hs, hnl, hfb,
        h7, hva, hk⟩ := h
      exact ⟨h1, hi, hni, hfd, Γc, envc, wc, nl, Tw, osw, abw, h3, hav, h4, h5, h6, hs, hnl, hfb.ins,
        h7, hva, kty_subst hS hX hhd HK HU hσ (hb.caller h5 h6) hk⟩
    | clause i op cs ex =>
      simp only [KTy] at h ⊢
      rcases h with ⟨hsa, hx0, hi, hk⟩ | ⟨hx, hi0, h1, hpin, hns, hs⟩
      · exact .inl ⟨hsa, hx0, hi, kty_subst hS hX hhd HK HU hσ hb hk⟩
      refine .inr ⟨hx, hi0, h1, hpin, fun hn => ?_, fun hsp => ?_⟩
      · obtain ⟨h2, Γc, envc, wc, nl, abc, osc, h3, hav, h4, h5, h6, hs, hnl, hfb, hch, hk⟩ :=
          hns hn
        exact ⟨h2, Γc, envc, wc, nl, abc, osc, h3, hav, h4, h5, h6, hs, hnl, hfb.ins, hch,
          kty_subst hS hX hhd HK HU hσ (hb.caller h5 h6) hk⟩
      · obtain ⟨hT, b, hb', hwb, hbl, hc⟩ := hs hsp
        refine ⟨hT, b, hb', hwb, hbl, fun c hh => ?_⟩
        obtain ⟨hcl, F2, hF, hF0, Tc, osc, Γt, envt, abt, wt, nl, hres, hr, hav, he, hlt, hwt, hsl,
          hnl, hfb, hk2, hch, ho⟩ := hc c hh
        have hσ' := hS σ c hσ
        have hbt : Below N envt wt := hb.caller hlt hwt
        refine ⟨hcl, F2, hF, hF0, Tc, osc, Γt, envt, abt, wt, nl, hres, hr, hav, he, hlt, hwt, hsl,
          hnl, hfb.sub fun _ _ hv => ins_subset2 _ hv, ?_, hch, fun hon => ?_⟩
        · have := kty_subst hS hX hhd HK HU (F := F2 ++ F) hσ' hbt
            (by simpa only [List.append_assoc] using hk2)
          simpa only [List.append_assoc] using this
        · obtain ⟨Γu, hru, hau, hfu, hu⟩ := ho hon
          have := uty_subst hS hX hhd HK HU (F := F2 ++ F) hσ' hbt
            (by simpa only [List.append_assoc] using hu)
          exact ⟨Γu, hru, hau, hfu.sub fun _ _ hv => ins_subset2 _ hv,
            by simpa only [List.append_assoc] using this⟩
    | terminal =>
      simp only [KTy] at h ⊢
      exact ⟨h.1, h.2.1, hpb h.2.2⟩
    | abort =>
      simp only [KTy] at h ⊢
      exact ⟨fun hT => ⟨(h.1 hT).1, uty_subst hS hX hhd HK HU hσ hb (h.1 hT).2.1, (h.1 hT).2.2⟩,
        hpb h.2⟩
    | match_ =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, hc, Γk, T2, os2, ab2, hk, hc2⟩ := h
      refine ⟨h1, fun hT => ⟨codeArms_sub hhd (hc hT).1, susOK_sub hXf (hc hT).2.1,
        (hc hT).2.2⟩,
        Γk, T2, os2, ab2, kty_subst hS hX hhd HK HU hσ hb hk, fun hT => ?_⟩
      obtain ⟨en, n, obs, e1, e2, e3, e4, e5, e6⟩ := hc2 hT
      exact ⟨en, n, obs, e1, e2, e3, e4, e5, ab_ok e6⟩
    | resume =>
      simp only [KTy] at h ⊢
      obtain ⟨he, ⟨Γk, ab2, hk⟩, hr⟩ := h
      exact ⟨he, ⟨Γk, ab2, kty_subst hS hX hhd HK HU hσ hb hk⟩,
        fun hT => ⟨(hr hT).1, (hr hT).2.1, tailK_sub hhd (hr hT).2.2.1, (hr hT).2.2.2⟩⟩
    | resumeRet => simp only [KTy] at h ⊢; exact kty_subst hS hX hhd HK HU hσ hb h
termination_by σ F => (σ.conts.length, F.length)

end

/-- An unwind to `t`, which no `withBody` of `F` stops, survives frames `X` inserted below `F`;
the unwind never leaves the store, so the bridge `HU` need only hold in it. -/
theorem uty_subst_t {N t : Nat} {σ : Store} {A X B : List Frame}
    (hX : ∀ f ∈ X, (∀ j, f ≠ .withBody j) ∧ ¬ PinQ σ f ∧
      ∀ i op cs ex, f = .clause i op cs ex → ∀ c ∈ cs, c < σ.cells.length)
    (HU : ∀ Γ env w n, Below N env w → UTy p C σ t Γ env w n (A ++ B) →
      UTy p C σ t Γ env w n (A ++ X ++ B)) :
    ∀ {F : List Frame} {Γ : Ctx} {env : Env} {w n : Nat}, (∀ f ∈ F, f ≠ .withBody t) →
      Below N env w → UTy p C σ t Γ env w n (F ++ A ++ B) →
      UTy p C σ t Γ env w n (F ++ A ++ X ++ B)
  | [], Γ, env, w, n, _, hb, h => by
    simpa only [List.nil_append] using HU Γ env w n hb (by simpa only [List.nil_append] using h)
  | f :: F, Γ, env, w, n, hF, hb, h => by
    have hXf : FreshWB σ X := freshWB_of fun f hf => (hX f hf).1
    have hF' : ∀ f ∈ F, f ≠ .withBody t := fun f hf => hF f (List.mem_cons_of_mem _ hf)
    simp only [List.cons_append] at h ⊢
    cases f with
    | let_ | seq | if_ | binR | binL | event | abort | match_ | resume | resumeRet | assign =>
      simp only [UTy] at h ⊢; exact uty_subst_t hX HU hF' hb h
    | cells cs =>
      simp only [UTy] at h ⊢
      rcases h with ⟨env0, Γ0, h1, hk⟩ | ⟨hi, hk⟩
      · exact .inl ⟨env0, Γ0, h1, uty_subst_t hX HU hF' (hb.cellsPre h1) hk⟩
      · exact .inr ⟨hi, uty_subst_t hX HU hF' hb hk⟩
    | args rest done env' th =>
      simp only [UTy] at h ⊢
      exact ⟨h.1, uty_subst_t hX HU hF' hb h.2⟩
    | call cs =>
      simp only [UTy] at h ⊢
      obtain ⟨h1, h2, hp, Γc, envc, wc, nl, h3, hav, h4, h5, h6, hs, hnl, hfb, hk⟩ := h
      exact ⟨h1, h2, hp, Γc, envc, wc, nl, h3, hav, h4, h5, h6, hs, hnl, hfb.ins,
        uty_subst_t hX HU hF' (hb.caller h5 h6) hk⟩
    | clause i op cs ex =>
      simp only [UTy] at h ⊢
      rcases h with ⟨hsa, hx0, hi, hk⟩ |
        ⟨hns, hi0, hx, h1, h2, hp, Γc, envc, wc, nl, h3, hav, h4, h5, h6, hs, hnl, hfb, hk⟩
      · exact .inl ⟨hsa, hx0, hi, uty_subst_t hX HU hF' hb hk⟩
      · exact .inr ⟨hns, hi0, hx, h1, h2, hp, Γc, envc, wc, nl, h3, hav, h4, h5, h6, hs, hnl,
          hfb.ins, uty_subst_t hX HU hF' (hb.caller h5 h6) hk⟩
    | guard g env' =>
      simp only [UTy] at h ⊢
      obtain ⟨h1, Γ0, A0, og, h2, h3, h4, h5, h6, hw2, hsus, hk, hpb⟩ := h
      exact ⟨h1, Γ0, A0, og, h2, h3, h4, h5, h6, hw2, susOK_sub hXf hsus,
        fun hn => ⟨(hk hn).1, uty_subst_t hX HU hF' hb (hk hn).2⟩,
        PinBelow.ins (P := F ++ A) (fun f hf => (hX f hf).2.1)
          (fun i op cs ex hm => (hX _ hm).2.2 i op cs ex rfl) hpb⟩
    | withBody i =>
      simp only [UTy] at h ⊢
      obtain ⟨hex, hbd, x, e, env0, Γ0, rfl, h4, hwn, hso, hne, -⟩ := h
      have hti : t ≠ i := fun he => hF _ List.mem_cons_self (by rw [he])
      exact ⟨hex, inBodyH_ins hXf hbd _ B rfl, x, e, env0, Γ0, rfl, h4, hwn, hso,
        fun hn => uty_subst_t hX HU hF' hb.cap (hne hn), fun he => absurd he hti⟩
    | withOuter i =>
      simp only [UTy] at h ⊢
      obtain ⟨h1, h2, hni, hsi, hwn, hso, Γa, hle, hfc, hk⟩ := h
      exact ⟨h1, inBodyH_ins hXf h2 _ B rfl, hni, hsi, hwn, hso, Γa, hle, hfc,
        uty_subst_t hX HU hF' hb hk⟩
    | «finally» i v =>
      simp only [UTy] at h ⊢
      obtain ⟨hni, hx, hfd, Γc, envc, wc, nl, Tw, h1, hav, h2, h3, h4, hs, hnl, hfb, h5, h6, hk⟩ := h
      exact ⟨hni, hx, hfd, Γc, envc, wc, nl, Tw, h1, hav, h2, h3, h4, hs, hnl, hfb.ins, h5, h6,
        uty_subst_t hX HU hF' (hb.caller h3 h4) hk⟩
    | _ => simp only [UTy] at h

end KW.Soundness
