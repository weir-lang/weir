/-
`withLater` changes only the context's liveness names, which no relation reads: the simulation,
frame and `Good` statements of the wrapped check carry over.
-/
module

public import KW.Refine.SimCommon

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- `s` with liveness names `x`. -/
def call_rl (s : St) (x : List String) : St := { s with ctx := { s.ctx with later := x } }

theorem call_qs_withLater {α} {names : List String} {m : Check.M α} {s : St} {P : α → St → Prop}
    (hm : Fr m) (h : QS m (call_rl s (names ++ s.ctx.later)) fun a s1 => P a (call_rl s1 s.ctx.later)) :
    QS (Check.withLater names m) s P := by
  unfold Check.withLater
  qs_bindc
  apply qs_getCtx
  intro _ _
  qs_bindc
  apply qs_modifyCtx
  intro _ _
  refine qs_bind' hm (fun _ => by fr_tac) (qs_mono h fun a s1 hp _ _ => ?_)
  qs_bindc
  apply qs_modifyCtx
  intro _ _
  exact qs_pure hp

theorem call_corr_rl {p : Program} {s : St} {x : List String} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} (h : Corr p s f G cm bs Γ mk) :
    Corr p (call_rl s x) f G cm bs Γ mk :=
  CorrN.X_mono (fun _ hd => hd.of_locals fun _ hj => ⟨hj, rfl⟩)
    (corr_ctx (s := s) (s' := call_rl s x) rfl rfl rfl h)

theorem call_winv_rl {p : Program} {s : St} {x : List String} (h : WInv p s) : WInv p (call_rl s x) := by
  obtain ⟨h0, hs⟩ := h
  refine ⟨by obtain ⟨⟩ := h0; constructor <;> first | assumption | exact MutFree.of_ctx ‹_›,
    hs.lex rfl rfl rfl rfl (Int.le_refl _) ⟨Nat.le_refl _, fun _ _ h => h⟩ rfl rfl⟩

theorem call_glob_rl {p : Program} {C : W2.Cert} {s : St} {x : List String} (h : Glob p C s) :
    Glob p C (call_rl s x) := by
  obtain ⟨⟩ := h; constructor <;> assumption

theorem call_inv_rl {p : Program} {C : W2.Cert} {s : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    {x : List String} (h : Inv p C s Γ cm mk) : Inv p C (call_rl s x) Γ cm mk := by
  have hc := call_corr_rl (x := x) h.corr
  have hw := call_winv_rl (x := x) h.winv
  have hwl : WithLow (call_rl s x) := h.withLow
  obtain ⟨⟩ := h; constructor <;> assumption

/-- `Ctl` between relabelled states. -/
theorem call_ctl_rl {p : Program} {s s' : St} {x y : List String} (h : Ctl p (call_rl s x) s') :
    Ctl p s (call_rl s' y) :=
  ⟨⟨h.keeps.diags, h.keeps.uid, h.keeps.mute, h.keeps.prog, h.keeps.known, h.keeps.diverging,
    h.keeps.reached⟩, h.scopes, h.level, h.withs, h.guards, h.pending, h.clause,
    ⟨h.locals.1, h.locals.2⟩, h.pend, h.ab, h.frame, h.resumeTy, h.forig, h.hdr⟩

theorem call_post_rl {p : Program} {s s' : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {o : W2.Out}
    {i : Check.Info} {x y : List String} (h : Post p C (call_rl s x) Γ cm mk o i s') :
    Post p C s Γ cm mk o i (call_rl s' y) :=
  { ctl := call_ctl_rl h.ctl, winv := call_winv_rl h.winv,
    ok := fun hn => let ⟨a, b, c, d, e⟩ := h.ok hn
      ⟨CorrN.X_mono (fun _ h => h.imp (fun e => by simp [Ex] at e)
          (fun d => d.of_locals fun _ hj => ⟨hj, rfl⟩))
        (corr_ctx (s := s') (s' := call_rl s' y) rfl rfl rfl a), b, c, d, e.of_ctx rfl rfl⟩,
    eff := h.eff,
    ab := fun r hr t ht hw hg => let ⟨F, hF, hd, hc⟩ := h.ab r hr t ht hw hg;
      ⟨F, hF, hd, RecRel.of_ctx (s := s') (s' := call_rl s' y) rfl rfl rfl hc⟩,
    abX := fun r hr t ht hw => by
      have h1 : CrossAb p C (call_rl s x) Γ mk (call_rl s' y) t r.cap r.ctx :=
        CrossAb.ext (a := s') (b := call_rl s' y) (AbExt.of_eq rfl) ⟨Nat.le_refl _, fun _ _ h => h⟩ rfl rfl
          (h.abX r hr t ht hw)
      have hc : Ctl p s (call_rl s x) := call_ctl_rl (s' := call_rl s x) (x := x) (y := x) (Ctl.refl p _)
      exact h1.back_ctl hc (KW.Soundness.Ctx.GLe.refl _),
    pend := h.pend, selfOk := h.selfOk, cause := h.cause, escEff := h.escEff,
    crossOk := fun r hr t ht => (h.crossOk r hr t ht).back_ctl
      (call_ctl_rl (s' := call_rl s x) (x := x) (y := x) (Ctl.refl p _))
      (KW.Soundness.Ctx.GLe.refl _),
    afT := h.afT }

/-- `withLater` restores the context to a relabelling, which `Ctl` does not read. -/
theorem call_ctl_to {p : Program} {s : St} {x : List String} : Ctl p s (call_rl s x) :=
  call_ctl_rl (s' := call_rl s x) (x := x) (y := x) (Ctl.refl p _)

/-- A check under `withLater`, simulated. -/
theorem call_later_sim {p : Program} {C : W2.Cert} {run : Expr → Check.M Check.Info} {e : Expr}
    {gf : Nat} (hfr : Fr (run e)) (h : SimAt p C run e gf) {names : List String} {s : St}
    {Γ : W2.Ctx} {cm : Int}
    {mk : List Bool} (h1 : codeS1 e = true) (h2 : synOK e = true)
    (h3 : W4.argsIn (W4.sigOf p) e = true) (h4 : Vis Γ mk e) (h4' : AsgOK Γ e)
    (hgi : GImm s Γ mk (hasGuard e) (bfree e) (Check.takesPayload e))
    (h5 : Inv p C s Γ cm mk) (h6 : GH p C s Γ mk (noGuard e) gf) :
    QS (Check.withLater names (run e)) s fun i s' => ∃ o, W2.chk p C Γ e = some o ∧
      Post p C s Γ cm mk o i s' ∧
      (noGuard e = true → ∀ r ∈ o.arr, ∀ t, ALv s r.cap r.ops t → t ∉ s.ctx.withs →
        r.ctx.abortFree p = true) :=
  call_qs_withLater hfr (qs_mono (h _ Γ cm mk h1 h2 h3 h4 h4' hgi (call_inv_rl h5)
      (h6.ctlS call_ctl_to (Nat.le_refl _)))
    fun _ _ ⟨o, ho, hp, ha⟩ => ⟨o, ho, call_post_rl hp, ha⟩)

/-- An operand checked under `withLater` (decision 2482). -/
theorem fr_later {p : Program} {run : Expr → Check.M Check.Info} {e : Expr} (hfr : Fr (run e))
    (h : FrAt p run e) {names : List String} {s : St} (h1 : codeS1 e = true)
    (h2 : WInv p s) (hg : GSyn s e) :
    QS (Check.withLater names (run e)) s fun _ s' => FrLive s → FrLive s' :=
  call_qs_withLater hfr (qs_mono (h _ h1 (call_winv_rl h2) (hg.mv rfl))
    fun _ _ hf h0 => FrLive.ctx rfl rfl rfl (hf (FrLive.ctx rfl rfl rfl h0)))

theorem call_later_ctl {p : Program} {run : Expr → Check.M Check.Info} {e : Expr}
    (hfr : Fr (run e)) (h : CtlAt p run e) {names : List String} {s : St}
    (h1 : codeS1 e = true) (h5 : WInv p s) (h6 : GSyn s e) :
    QS (Check.withLater names (run e)) s fun _ s' => Ctl p s s' ∧ WInv p s' ∧ Keep (W2.fv e) s s' ∧
      (asgs e = [] → GuardsQ s → StaleK s s') :=
  call_qs_withLater hfr (qs_mono (h _ (w2T h1) (call_winv_rl h5) (h6.of rfl h6.syn id))
    fun _ _ ⟨hc, hw, hk, hst⟩ => ⟨call_ctl_rl hc, call_winv_rl hw,
      by obtain ⟨⟩ := hk; constructor <;> assumption, fun ha hq => hst ha (hq.ctl (call_ctl_to (p := p)))⟩)

theorem call_later_good {p : Program} {C : W2.Cert} {run : Expr → Check.M Check.Info} {e : Expr}
    (hfr : Fr (run e)) (h : GoodAt p C run e) {names : List String} {s : St} {sc : W2.Scope}
    (h1 : codeS1 e = true) (h2 : synOK e = true) (h5 : WInv p s) (h6 : GSyn s e) (hg : Glob p C s)
    (hc : CapScope p s sc) (hb : BindTy s) :
    QS (Check.withLater names (run e)) s fun i _ => i.ty.hasErr = false :=
  call_qs_withLater hfr (qs_mono (h _ sc h1 h2 (call_winv_rl h5) (h6.mv rfl) (call_glob_rl hg) hc hb)
    fun _ _ h => h)

end KW.Refine
