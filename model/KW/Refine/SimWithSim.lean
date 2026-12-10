/-
Toward the simulation of `with` (`simK_with`): the invariant its body is checked under.
-/
module

public import KW.Refine.SimWithGood

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

section
variable {m l : Nat} {c hn : String} {caps : List String} {body : Expr} {s : St} {i : Check.Info}
  {s' : St}

/-- An abort target the body names: `c` at the `with`'s level, or one the context had. -/
theorem wa_nameLv3 (tr : WithTr m l c hn caps body s i s') {x : String} {t : Int}
    (h : NameLv tr.s3 x t) : (x = c ∧ t = s.ctx.level) ∨ NameLv s x t := by
  rcases h with ⟨ci, hci, ht⟩ | ⟨hx, cl, hcl, ht⟩
  · rw [wa_find3 tr x] at hci
    split at hci
    · rename_i e; cases hci; exact .inl ⟨e.symm, by rw [← ht, tr.info_.2.1]⟩
    · exact .inr (.inl ⟨ci, hci, ht⟩)
  · rw [tr.ctx3] at hcl
    exact .inr (.inr ⟨hx, cl, hcl, ht⟩)

theorem wa_flowDead3 (tr : WithTr m l c hn caps body s i s') : tr.s3.flow.dead = s.flow.dead := by
  obtain ⟨os, e⟩ := tr.flow3
  rw [e]; rfl

/-- An escape the body's state lists: `c`'s (the instance's escapes), or one the context had. -/
theorem wa_escLv3 (tr : WithTr m l c hn caps body s i s') {x : String} {O : List String} {t : Int}
    {fs : Check.Fact} (h : EscLv tr.s3 x O t fs) :
    (x = c ∧ ∃ o ∈ O, ∃ ls, (o, ls) ∈ tr.info.escapes ∧ (t, fs) ∈ ls) ∨ EscLv s x O t fs := by
  obtain ⟨ci, hci, rest⟩ := h
  rw [wa_find3 tr x] at hci
  split at hci
  · rename_i e; cases hci; exact .inl ⟨e.symm, rest⟩
  · exact .inr ⟨ci, hci, rest⟩

/-- Δ_inst's capabilities are ones the context binds by name. -/
theorem wa_inst_find (tr : WithTr m l c hn caps body s i s') (hm : s.mute = 0) :
    ∀ ci ∈ tr.inst, ∃ x, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.cap ci) := by
  have r1 := call_qs_resolveCaps (names := caps) (l := l) hm
  unfold QS at r1; rw [tr.resolve.1] at r1
  obtain ⟨-, got, hgot, hlen1, hbnd⟩ := r1 tr.resolve.2
  have e1 := Option.some.inj hgot; subst e1
  intro ci hci
  obtain ⟨jj, hjj⟩ := List.mem_iff_getElem?.mp hci
  have hjl : jj < caps.length := by rw [← hlen1]; exact (List.getElem?_eq_some_iff.mp hjj).1
  exact ⟨caps[jj], hbnd _ _ (List.mem_iff_getElem?.mpr
    ⟨jj, List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem hjl, hjj⟩⟩)⟩

/-- A wider exemption on the related locals only. -/
theorem CorrN.X_monoIds {p : Program} {s : St} {f : Flow} {G X X' : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) (hx : ∀ i ∈ locIds bs, X i → X' i) :
    CorrN p s f G X' ν cm bs Γ mk := by
  induction h with
  | nil => exact .nil _
  | loc h1 h2 h3 h4 h5 _ ih => exact .loc h1 h2 h3 h4 h5 (ih fun i hi => hx i (by simp [locIds, hi]))
  | masked h1 h2 _ ih => exact .masked h1 h2 (ih fun i hi => hx i (by simp [locIds, hi]))
  | held h1 h2 h3 _ ih => exact .held h1 h2 h3 (ih fun i hi => hx i (by simp [locIds, hi]))
  | cap h1 h2 h3 _ ih => exact .cap h1 h2 h3 (ih fun i hi => hx i (by simpa [locIds] using hi))
  | inst h1 h2 h3 h4 h5 h6 _ ih =>
    exact .inst h1 h2 h3 h4 h5 h6 (ih fun i hi => hx i (by simpa [locIds] using hi))
  | self h1 h2 _ ih => exact .self h1 h2 (ih hx)
  | selfS h1 h2 h3 _ ih => exact .selfS h1 h2 h3 (ih hx)
  | ref h1 h2 h3 h4 _ ih =>
    exact .ref h1 h2 h3 ⟨h4.1, h4.2.1, h4.2.2.1, fun hb hs => hx _ (by simp [locIds]) (h4.2.2.2.1 hb hs), h4.2.2.2.2⟩
      (ih fun i hi => hx i (by simp [locIds, hi]))

/-- The body's invariant: `c` bound to the handler's signature at the `with`'s level, which
bounds the capabilities (`cm := s.ctx.level`); decision 2483: where there is handler state, as an
instance whose reach is below it. -/
theorem wa_inv3 {p : Program} {C : W2.Cert} {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    (tr : WithTr m l c hn caps body s i s') (hi : Inv p C s Γ cm mk) (hc : c ≠ "self")
    (hsig : toSig tr.info.sig = W2.handlerSig p tr.h) (hok : CapOK p tr.info.sig)
    (hmem : tr.h ∈ p.handlers) {we : W2.Entry}
    (hwe : we = .cap (W2.handlerSig p tr.h) ∨ ∃ i, we = .inst i ∧ i.sig = W2.handlerSig p tr.h ∧
      W2.stateful p = true ∧ (∀ m ∈ i.reach.getD [], m < Γ.length ∧ nuOf (binds s.ctx) Γ m = none) ∧
      InstOwn s Γ tr.info i) :
    Inv p C tr.s3 ((c, we) :: Γ) s.ctx.level (false :: mk) := by
  have hwsig : capSig (some we) = some (W2.handlerSig p tr.h) := by
    rcases hwe with rfl | ⟨i, rfl, hs, -⟩
    · rfl
    · simp [capSig, hs]
  have hw := hi.winv
  have hb := with_binds3 tr
  have hli := with_locIds3 tr
  have hc3 := tr.ctx3
  have hk := tr.keeps3
  have hlx : LocExt s tr.s3 := ⟨by rw [with_size3 tr]; omega, with_locals3 tr⟩
  have hG : ∀ id, Guarded tr.s3 id ↔ Guarded s id := by
    intro id; unfold Guarded; rw [hc3]
  refine { prog := by rw [hk.prog]; exact hi.prog, mute := by rw [hk.mute]; exact hi.mute,
           winv := with_winv3 tr hw, frag := hi.frag, cont := hi.cont, kinds := hi.kinds,
           decl := hi.decl, effs := hi.effs, hnames := hi.hnames, syn := hi.syn, ops := hi.ops,
           known := by rw [hk.known]; exact hi.known, answers := by rw [hk.known]; exact hi.answers,
           cert := by rw [hk.known]; exact hi.cert,
           capsU := capsU_cons_sig hi.capsU hwsig
             (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hmem))),
           live := by rw [wa_flowDead3 tr]; exact hi.live,
           lvl := by rw [hc3]; dsimp only; omega,
           corr := ?_, noself := ?_, nodup := ?_, pendK := ?_, self := ?_, selfOut := ?_,
           selfF := fun cl hcl => by
             rw [hc3] at hcl ⊢
             obtain ⟨h1, h2⟩ := hi.selfF cl hcl
             have hcs : (c == "self") = false := by simpa using hc
             exact ⟨h1, fun hf => by simpa [W2.Ctx.find, hcs] using h2 hf⟩,
           guardLv := ?_, capLow := ?_, capLv := ?_, escLow := ?_, escLv := ?_, outLow := ?_,
           withLow := hi.withLow.cap hb tr.info_.2.1 (by rw [hc3]) hw.bindLe
             fun j hj => LocExt.lvl hlx (hw.bindSz j hj),
           noHeld := fun h0 => (hi.noHeld (by rw [hc3] at h0; exact h0)).cons fun _ h => by
             rcases hwe with rfl | ⟨i, rfl, -⟩ <;> exact (nomatch h),
           frLive := FrLive.clause (by rw [hc3]) (FrLive.of_eq (by rw [hc3])
             (fun _ hfr => with_flow3 tr (hw.frame _ hfr).1) tr.ab3) hi.frLive,
           clFr := clFr_mono hi.clFr (by rw [hc3]) (by rw [hc3])
             fun _ _ id hid => .inl (by rw [hli] at hid; exact hid) }
  · rw [hb]
    have hr0 : CorrN p s tr.s3.flow (Guarded s) (DeadH p s s.flow) (nuOf (binds s.ctx) Γ) cm
        (binds s.ctx) Γ mk :=
      corr_flow_other hi.corr (fun j hj => with_flow3 tr (hw.bindSz j hj))
        (fun _ _ hlt hm => by rw [with_orig3 tr hlt]; exact hm)
        (fun _ _ h => h.flow fun id _ hl _ => with_flow3 tr (Array.getElem?_eq_some_iff.mp hl).1)
    have hr1 : Corr p s tr.s3.flow (Guarded s) cm (binds s.ctx) Γ mk :=
      hr0.X_monoIds fun id hid h => DeadH.keep h
        (fun k hk j hj => by
          rw [with_orig3 tr (hk.elim (fun e => e ▸ hw.bindSz id hid) _root_.id)]; exact hj)
        fun j hj h0 => by rw [with_flow3 tr hj]; exact h0
    have hh3 : HdrEq s.ctx tr.s3.ctx := ⟨by rw [hc3], by rw [hc3], by rw [hc3], by rw [hc3]⟩
    have hr := corr_G (fun id h => (hG id).mp h) (corr_ext hlx (by rw [hc3]) (by rw [hc3]) hr1 (hh := hh3))
    rcases hwe with rfl | ⟨i, rfl, hs, hst, hreach, hown⟩
    · exact .cap (Int.le_of_lt hi.lvl) (by rw [tr.info_.2.1]; exact Int.le_refl _)
        ⟨hok, by rw [← hsig]; exact SigLe.refl _⟩ (hr.widen (fun _ _ h => nuOf_lt h) fun _ hn => nuOf_cons_lt hc hn)
    · exact .inst (Int.le_of_lt hi.lvl) (by rw [tr.info_.2.1]; exact Int.le_refl _)
        ⟨hok, by rw [hs, ← hsig]; exact SigLe.refl _⟩ hst hreach (hown.of_ctx hh3)
        (hr.widen (fun _ _ h => nuOf_lt h) fun _ hn => nuOf_cons_lt hc hn)
  · rw [hb]; intro b hb'
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact hc
    · exact hi.noself b hb'
  · rw [hli]; exact hi.nodup
  · intro j hj
    rw [hc3] at hj
    obtain ⟨l', hl, hk'⟩ := hi.pendK j hj
    exact ⟨l', hlx.same j l' hl, hk'⟩
  · intro cl hcl hk'
    rw [hc3] at hcl
    have := hi.self cl hcl hk'
    have hcs : (c == "self") = false := by simpa using hc
    simpa [W2.Ctx.find, hcs] using this
  · intro cl hcl ht
    rw [hc3] at hcl ht; dsimp only at hcl ht
    rcases List.mem_cons.mp ht with ht | ht
    · have := hi.capLv "self" _ (.inr ⟨rfl, cl, hcl, rfl⟩) (hi.selfOut cl hcl); omega
    · exact hi.selfOut cl hcl ht
  · intro g hg j hj hjb
    rw [hc3] at hg; dsimp only at hg
    rw [hli] at hjb
    rw [with_lvl3 tr (hw.bindSz j hjb)]
    exact hi.guardLv g hg j hj hjb
  · intro x t hn hwn j hj
    rw [hli] at hj
    rw [with_lvl3 tr (hw.bindSz j hj)]
    rw [hc3] at hwn; dsimp only at hwn
    rcases wa_nameLv3 tr hn with ⟨-, rfl⟩ | hn'
    · exact absurd List.mem_cons_self hwn
    · exact hi.capLow x t hn' (fun h => hwn (List.mem_cons_of_mem _ h)) j hj
  · intro x t hn hwn
    rw [hc3] at hwn ⊢; dsimp only at hwn ⊢
    rcases wa_nameLv3 tr hn with ⟨-, rfl⟩ | hn'
    · exact absurd List.mem_cons_self hwn
    · have := hi.capLv x t hn' (fun h => hwn (List.mem_cons_of_mem _ h)); omega
  · intro x O t fs hn hwn j hj
    rw [hli] at hj
    rw [with_lvl3 tr (hw.bindSz j hj)]
    rw [hc3] at hwn; dsimp only at hwn
    have hwn' : t ∉ s.ctx.withs := fun h => hwn (List.mem_cons_of_mem _ h)
    rcases wa_escLv3 tr hn with ⟨-, o, -, ls, hls, hts⟩ | hn'
    · rw [tr.info_.2.2.2.2] at hls
      obtain ⟨-, hcase⟩ := instEscapes_level hls hts
      rcases hcase with ⟨jj, ci, hci, rfl⟩ | rfl | ⟨ci, hci, o', ls', fs', h2, h3⟩
      · obtain ⟨y, hy⟩ := wa_inst_find tr hi.mute ci (List.mem_of_getElem? hci)
        exact hi.capLow y ci.level (.inl ⟨ci, hy, rfl⟩) hwn' j hj
      · exact hi.outLow.2 j hj
      · obtain ⟨y, hy⟩ := wa_inst_find tr hi.mute ci hci
        exact hi.escLow y [o'] t fs' ⟨ci, hy, o', List.mem_singleton_self _, ls', h2, h3⟩ hwn' j hj
    · exact hi.escLow x O t fs hn' hwn' j hj
  · intro x O t fs hn hwn
    rw [hc3] at hwn ⊢; dsimp only at hwn ⊢
    rcases wa_escLv3 tr hn with ⟨-, o, -, ls, hls, hts⟩ | hn'
    · rw [tr.info_.2.2.2.2] at hls
      have := (instEscapes_level hls hts).1; omega
    · have := hi.escLv x O t fs hn' (fun h => hwn (List.mem_cons_of_mem _ h)); omega
  · refine ⟨by rw [hc3]; dsimp only; have := hi.outLow.1; omega, fun j hj => ?_⟩
    rw [hli] at hj
    rw [with_lvl3 tr (hw.bindSz j hj)]
    exact hi.outLow.2 j hj


/-- A guard's entry at the `with`'s start gives one in its body: its capability's scope, a `with`
level at or above the guard's (`guardLe`), two locals on top (`GInst.extend`; any entry for `c`,
decision 2483). -/
theorem wa_ginst3 {p : Program} {C : W2.Cert} {Γ : W2.Ctx} {mk : List Bool}
    (tr : WithTr m l c hn caps body s i s') (hw : WInv p s) (hc : c ≠ "self") {σ : W2.Entry}
    {g : Check.GuardFrame} {s0 s1 : St} {Γ0 : W2.Ctx} {cm0 : Int} {mk0 : List Bool} {H : List String}
    (hg : g ∈ s.ctx.guards) (h : GInst p C g s Γ mk s0 s1 Γ0 cm0 mk0 H) :
    GInst p C g tr.s3 ((c, σ) :: Γ) (false :: mk) s0 s1 Γ0 cm0 mk0 H :=
  h.extend (s' := tr.s3) (xs := [[(c, .cap tr.info)]]) (ws := [s.ctx.level]) (ps := [])
    (Γx := [(c, σ)]) (mkx := [false]) (by rw [tr.ctx3]; rfl) (by rw [tr.ctx3]; rfl)
    (fun t ht => by rw [List.mem_singleton] at ht; rw [ht]; exact hw.guardLe g hg)
    (by rw [tr.ctx3]; rfl) (by rw [tr.ctx3]; dsimp only; omega)
    ⟨by rw [with_size3 tr]; omega, with_locals3 tr⟩ (by rw [tr.ctx3]) (by rw [tr.ctx3])
    tr.keeps3.known (by simp) rfl (by simpa using hc)

/-- The body of a `with` keeps the guard stack: its capability's scope, a `with` level at or
above every guard's (`guardLe`), two locals on top (`GH.extend`; any entry for `c`, decision
2483). -/
theorem wa_gh3 {p : Program} {C : W2.Cert} {Γ : W2.Ctx} {mk : List Bool} {ng ng' : Bool}
    {gf gf' : Nat} (tr : WithTr m l c hn caps body s i s') (hw : WInv p s)
    (h : GH p C s Γ mk ng gf) (hc : c ≠ "self") {σ : W2.Entry} (hf : gf ≤ gf')
    (hn : ng = true → ng' = true) :
    GH p C tr.s3 ((c, σ) :: Γ) (false :: mk) ng' gf' :=
  h.extend (s' := tr.s3) (xs := [[(c, .cap tr.info)]]) (ws := [s.ctx.level]) (ps := [])
    (Γx := [(c, σ)]) (mkx := [false]) (by rw [tr.ctx3]; rfl) (by rw [tr.ctx3]; rfl)
    (fun g hg t ht => by rw [List.mem_singleton] at ht; rw [ht]; exact hw.guardLe g hg)
    (by rw [tr.ctx3]; rfl) (by rw [tr.ctx3]; dsimp only; omega)
    ⟨by rw [with_size3 tr]; omega, with_locals3 tr⟩ (by rw [tr.ctx3]) (by rw [tr.ctx3])
    tr.keeps3.known (by rw [tr.ctx3]) (by simp) rfl (by simpa using hc) hf hn

end

end KW.Refine
