/-
Drop glue (`W2.glueOk`), from weir's quiet `chkDropInst` and the expression simulation `SimB`.
-/
module

public import KW.Refine.Units

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy Summary Bound)

/-- What `check₂`'s `glueOk` needs of a glue body. -/
def GluePost (p : Program) (C : W2.Cert) (b : Expr) : Prop :=
  ∃ o, W2.chk p C [("self", .other)] b = some o ∧ (o.ty = .unit ∨ o.ty = .never) ∧ o.arr = []

theorem unit_glue_inv {p : Program} {C : W2.Cert} {K : List (Check.Inst × Summary)} {s : St}
    (hw : FragW4R p) (hd : DeclW3 p) (hcont : W3.ContSyn p) (hdec : DeclsOK p) (hcert : CertOK p C K)
    (hknown : KnownOK p C K) (hans : AnswersOK K) (hhn : HandlerNames p)
    (hsyn : SynOK p) (hops : ClauseOps p) (hF : Fresh p K s) (hb : binds s.ctx = [])
    (hsf : s.ctx.selfFields = some []) :
    Inv p C s [("self", .other)] Check.OUTER [false] := by
  have hpend : ∀ id, id ∉ s.ctx.pending := by rw [hF.pending]; exact fun _ h => nomatch h
  have hguard : ∀ g, g ∉ s.ctx.guards := by rw [hF.guards]; exact fun _ h => nomatch h
  have hwith : ∀ t, t ∉ s.ctx.withs := by rw [hF.withs]; exact fun _ h => nomatch h
  have hab : ∀ u F, s.aborted.lookup u ≠ some F := by rw [hF.aborted]; exact fun _ _ h => nomatch h
  have hids : ∀ id, id ∉ locIds (binds s.ctx) := by rw [hb]; exact fun _ h => nomatch h
  have hname : ∀ c t, ¬ NameLv s c t := by
    rintro c t (⟨ci, hci, -⟩ | ⟨-, cl, hcl, -⟩)
    · rw [hb] at hci; cases hci
    · rw [hF.clause] at hcl; cases hcl
  have hnoesc : ∀ c O t fs, ¬ EscLv s c O t fs := by
    rintro c O t fs ⟨ci, hci, -⟩
    rw [hb] at hci; cases hci
  have hwinv : WInv p s :=
    { prog := hF.prog, mute := hF.mute
      abKeys := fun u F h => absurd h (hab u F)
      withsLt := fun t h => absurd h (hwith t)
      pendLe := fun id h => absurd h (hpend id)
      pendSz := fun id h => absurd h (hpend id)
      pendFresh := fun id h => absurd h (hpend id)
      pendNG := fun id h => absurd h (hpend id)
      abPend := fun u F h => absurd h (hab u F)
      guardIds := fun g h => absurd h (hguard g)
      flowSz := hF.flowSz
      bindSz := fun id h => absurd h (hids id)
      bindLe := fun id h => absurd h (hids id)
      guardLe := fun g h => absurd h (hguard g)
      abSz := fun u F h => absurd h (hab u F)
      outer := by rw [hF.level]; decide
      capsLe := fun x ci h => by rw [hb] at h; cases h
      frame := fun f h => by rw [hF.frame] at h; cases h
      selfIds := fun ws h x id hm => by rw [hsf] at h; cases h; cases hm
      ownW := hF.ownW
      mutFree := hF.mutFree
      kb := hF.kb
      loanK := fun q h => by rw [hF.loans] at h; cases h
      varK := fun q h => by rw [hF.variants] at h; cases h
      genU := fun j hj hk => absurd hk (hF.noGen j hj)
      stack := .inl hF.guards }
  have hkinds : ∀ t, W2.copyTy p t = true → W2.md p t = false := by
    intro t ht
    cases t with
    | struct n =>
      simp only [W2.copyTy, bitcopy, Option.any_eq_true] at ht
      obtain ⟨sd, hsd, hc⟩ := ht
      obtain ⟨h1, h2⟩ := hdec.kinds sd (List.mem_of_find?_eq_some hsd) hc
      have hh : Check.heldAny p (Check.ownsOne p) (.struct n) = false :=
        W2.heldAny_struct_nil fun sd hsd => frag_fields hw hsd
      simp [W2.md, isLinear, needsDrop, hsd, h1, h2, hh]
    | enum n => simp only [W2.md]; exact frag_enum_md hw n
    | _ => simp_all [W2.copyTy, W2.md]
  exact
    { prog := hF.prog, mute := hF.mute
      corr := by
        rw [hb]
        exact .self (Int.le_refl _) (fun cl h => by rw [hF.clause] at h; cases h) (.nil _)
      live := hF.dead
      lvl := by rw [hF.level]; decide
      noself := by rw [hb]; exact fun _ h => nomatch h
      nodup := by rw [hb]; exact List.nodup_nil
      pendK := fun id h => absurd h (hpend id)
      self := fun cl h => by rw [hF.clause] at h; cases h
      selfF := fun cl h => by rw [hF.clause] at h; cases h
      clFr := fun cl h => by rw [hF.clause] at h; cases h
      known := by rw [hF.known]; exact hknown
      winv := hwinv, cert := by rw [hF.known]; exact hcert, kinds := hkinds
      capsU := fun x sg hx => by
        simp only [W2.Ctx.find] at hx
        split at hx <;> simp [capSig] at hx
      selfOut := fun cl h => by rw [hF.clause] at h; cases h
      guardLv := fun g h => absurd h (hguard g)
      effs := fun h hh => hdec.effs h hh
      capLow := fun c t hn => absurd hn (hname c t)
      capLv := fun c t hn => absurd hn (hname c t)
      escLow := fun c O t fs h => absurd h (hnoesc c O t fs)
      escLv := fun c O t fs h => absurd h (hnoesc c O t fs)
      outLow := ⟨by rw [hF.level]; decide, fun id h => absurd h (hids id)⟩
      hnames := hhn, frag := hw, decl := hd, cont := ContSynS.of_w4 hd (W4.contSyn_of_w3 hcont)
      answers := by rw [hF.known]; exact hans, syn := hsyn, ops := hops, withLow := .nil hF.withs
      noHeld := fun _ x u hm => by simp at hm
      frLive := fun cl h => by rw [hF.clause] at h; cases h }

/-- Glue of a struct without fields owns no `self` field (`ownGlueFields`): nothing changes. -/
theorem qs_ownGlueFields_bare {sd : StructDecl} {s : St} {P : Unit → St → Prop}
    (h : sd.fields = []) (hP : P () s) : QS (Check.ownGlueFields sd) s P := by
  unfold Check.ownGlueFields
  simp only [h, List.isEmpty_nil, ↓reduceIte]
  exact qs_pure hP

set_option maxHeartbeats 2000000 in
theorem unit_glue_qs {p : Program} {C : W2.Cert} {K : List (Check.Inst × Summary)} {sd : StructDecl}
    {b : Expr} {s : St} (hsim : SimB p C Check.fuel) (hsd : sd ∈ p.structs) (hbd : sd.drop = some b)
    (hw : FragW4R p) (hd : DeclW3 p) (hcont : W3.ContSyn p) (hfuel : FuelOK p) (hsyn : SynOK p)
    (hdec : DeclsOK p) (hcert : CertOK p C K) (hknown : KnownOK p C K) (hans : AnswersOK K)
    (hhn : HandlerNames p) (hops : ClauseOps p)
    (hs : StartOK p K s) :
    QS (Check.chkDropInst Check.fuel sd b []) s fun _ _ => GluePost p C b := by
  have hmem : b ∈ unitBodies p := by
    simp only [unitBodies, List.mem_append, List.mem_filterMap]
    exact Or.inl (Or.inr ⟨sd, hsd, hbd⟩)
  have hex : codeS1 b = true := by
    have := hd.dropBody sd hsd
    rw [hbd] at this; simpa using this
  unfold Check.chkDropInst
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_modify fun _ _ => ?_)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (unit_qs_bindCaps _ _ _)
    fun r s2 ⟨hcaps, hg2, hsc2⟩ _ _ => ?_)
  have hF1 : Fresh p K { s with ctx := {}, flow := {}, aborted := [], handed := [] } :=
    ⟨hs.prog, hs.mute, hs.known, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, rfl, rfl,
      ⟨usesMut_false hw hd, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
      fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  have hF2 : Fresh p K s2 := hF1.grow hg2
  clear hg2
  obtain ⟨scope0, capNodes⟩ := r
  dsimp only at hcaps ⊢
  have h0 : scope0 = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
    obtain ⟨a, ha, -⟩ := hcaps.mem_right x (List.mem_reverse.mpr hx)
    simp at ha
  subst h0
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_modifyCtx fun _ _ => ?_)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_ownGlueFields_bare (hd.bare sd hsd) fun _ _ => ?_)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_pushScope fun _ _ => ?_)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_pushScope fun _ _ => ?_)
  refine unit_qs_gen fun s3 e3 => ?_
  have hF3 : Fresh p K s3 := by
    subst e3
    exact ⟨hF2.prog, hF2.mute, hF2.known, hF2.level, hF2.withs, hF2.guards, hF2.pending, hF2.clause,
      hF2.aborted, hF2.dead, hF2.flowSz, hF2.frame, hF2.ownW, MutFree.of_ctx hF2.mutFree, hF2.kb,
      hF2.loans, hF2.variants, hF2.noGen⟩
  have hb3 : binds s3.ctx = [] := by subst e3; simp [binds, hsc2]
  have hsf3 : s3.ctx.selfFields = some [] := by subst e3; rfl
  clear e3
  have hinv := unit_glue_inv hw hd hcont hdec hcert hknown hans hhn hsyn hops hF3 hb3 hsf3
  have hdepth : 3 * wd b + 1 < Check.fuel := by
    have := hfuel b hmem; omega
  have hvis : Vis [("self", .other)] [false] b := fun x _ =>
    ⟨unit_maskOf_false [("self", .other)] x, fun t h => by
      simp only [W2.Ctx.find] at h; split at h <;> simp_all, fun T kd o h => by
      simp only [W2.Ctx.find] at h; split at h <;> simp_all, fun _ r h => by
      simp only [W2.Ctx.find] at h; split at h <;> simp_all⟩
  have hbf : bfree b = true := by
    have := hd.dropFree sd hsd
    rw [hbd] at this; simpa using this
  have hgi : GImm s3 [("self", .other)] [false] (hasGuard b) (bfree b)
      (Check.takesPayload b) :=
    ⟨MaskCl.of_false fun x hx => by simpa using hx,
      fun _ => ⟨hbf, fun e he => by simp only [List.mem_singleton] at he; subst he; exact .inl rfl⟩,
      fun hg => absurd hF3.guards hg, fun _ _ _ _ h => by simp at h⟩
  refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac) (qs_mono
    (hsim b hdepth s3 _ _ _ hex (hsyn b hmem) (Soundness.frag_drop_argsIn hw.frag hsd hbd) hvis
      (asgOK_owned (fun y hy t => by simp only [List.mem_singleton] at hy; subst hy; nofun)
        fun y r hy => by simp at hy)
      hgi hinv (GH.nil hF3.guards)) fun i s5 ⟨o, hchk, hpost, _⟩ _ _ => ?_)
  have hm5 : s5.mute = 0 := hpost.winv.mute
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_expectTy hm5)
    fun _ s6 ⟨_, hexp⟩ _ _ => fun _ => ?_)
  refine ⟨o, hchk, ?_, ?_⟩
  · by_cases hn : o.ty = .never
    · exact .inr hn
    · obtain ⟨-, -, hi, ht, -⟩ := hpost.ok hn
      rw [hi] at hexp
      exact .inl (unit_expect_of (t := o.ty) (u := .unit) ht.1 rfl hexp).symm
  · refine List.eq_nil_iff_forall_not_mem.mpr fun r hr => ?_
    obtain ⟨t, hn, -⟩ := hpost.eff r hr
    rcases hn with ⟨ci, hci, -⟩ | ⟨-, cl, hcl, -⟩
    · rw [hb3] at hci; cases hci
    · rw [hF3.clause] at hcl; cases hcl

end KW.Refine
