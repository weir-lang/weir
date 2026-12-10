/-
The wrappers `chkExpr (n+1)`, `chkBlock (n+1)` and `chkChain (n+1)` around `chkKind n` /
`chkExpr n`: they change only `block`/`keepBlock` (which no relation reads), mark the effect's
sites (keeping its abort levels), and `chkExpr` and `chkBlock` mark the flow dead after a value
of type `!` (where `Post.ok` says nothing).
-/
module

public import KW.Refine.SimSeqComp

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

section
variable {p : Program} {C : W2.Cert} {n : Nat}

/-- The state `chkExpr`'s prelude hands `chkKind`: a block of its own unless a chain keeps one. -/
abbrev seqPre (s : St) : St :=
  { s with ctx := { s.ctx with block := if s.ctx.keepBlock then s.ctx.block else [], keepBlock := false } }

/-- `chkExpr (n+1)` is `chkKind n` from `seqPre`, then a `SeqEq` step, with the same type and abort
levels, and the same origins unless the value is no borrow (weir drops them, decision 2482), then
the flow dead after a value of type `!` (decision 693). -/
theorem seq_qs_chkExprPre {e : Expr} {s : St} {P : Check.Info → St → Prop}
    (h : QS (Check.chkKind n e) (seqPre s) fun i s2 => ∀ s3, SeqEq s2 s3 →
      ∀ i' : Check.Info, i'.ty = i.ty → (i'.origins = i.origins ∨ ∀ u, i.ty ≠ .ref u) →
        EffLe i.eff i'.eff → P i' s3 ∧ (i.ty = .never → P i' (seqDead s3))) :
    QS (Check.chkExpr (n + 1) e) s P := by
  simp only [Check.chkExpr]
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_modifyCtx; intro _ _
  refine qs_bind' (fr_chkKind' _ _) (fun _ => by fr_tac) (qs_mono h fun i s2 hp _ _ => ?_)
  qs_bindc; apply qs_modifyCtx; intro _ _
  qs_bindc; apply qs_prog; intro _ _
  split
  · rename_i hn
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_noop (noop_pathDiesOwed _ _) fun _ _ => ?_)
    refine qs_bind' (fr_modifyFlow _) (fun _ => by fr_tac) (qs_modifyFlow fun _ _ => ?_)
    apply qs_pure
    refine (hp _ ?_ _ ?_ ?_ ?_).2 (by simpa using hn)
    · exact seq_eq_ctx _ _ rfl rfl rfl rfl rfl rfl rfl
    · split <;> rfl
    · split
      · exact .inl rfl
      · rename_i hcb; exact .inr fun u hu => hcb (by rw [hu]; rfl)
    · split <;> first | exact EffLe.refl _ | exact effLe_mark _ _
  · apply qs_pure
    refine (hp _ ?_ _ ?_ ?_ ?_).1
    · exact seq_eq_ctx _ _ rfl rfl rfl rfl rfl rfl rfl
    · split <;> rfl
    · split
      · exact .inl rfl
      · rename_i hcb; exact .inr fun u hu => hcb (by rw [hu]; rfl)
    · split <;> first | exact EffLe.refl _ | exact effLe_mark _ _

/-- `chkExpr (n+1)` from a state outside a chain (`WInv0.kb`): `chkKind n` from a `SeqEq` step
that starts a block of its own. -/
theorem seq_qs_chkExpr {e : Expr} {s : St} {P : Check.Info → St → Prop}
    (hkb : s.ctx.keepBlock = false)
    (h : ∀ s1, SeqEq s s1 → s1.ctx.block = [] → QS (Check.chkKind n e) s1 fun i s2 => ∀ s3, SeqEq s2 s3 →
      ∀ i' : Check.Info, i'.ty = i.ty → (i'.origins = i.origins ∨ ∀ u, i.ty ≠ .ref u) →
        EffLe i.eff i'.eff → P i' s3 ∧ (i.ty = .never → P i' (seqDead s3))) :
    QS (Check.chkExpr (n + 1) e) s P :=
  seq_qs_chkExprPre (h _ (seq_eq_ctx s _ rfl rfl rfl rfl rfl rfl rfl (h15 := hkb.symm))
    (by simp [hkb]))

/-- `chkChain (n+2)` is `chkKind n` from a `SeqEq` step whose block is the chain's (through `chkExpr`'s
prelude: the chain's `keepBlock` lives only between the two, `WInv0.kb`). -/
theorem seq_qs_chkChain {e : Expr} {blk : List Nat} {s : St} {P : Check.Info → St → Prop}
    (hkb : s.ctx.keepBlock = false)
    (h : ∀ s1, SeqEq s s1 → s1.ctx.block = blk → QS (Check.chkKind n e) s1 fun i s2 => ∀ s3, SeqEq s2 s3 →
      ∀ i' : Check.Info, i'.ty = i.ty → (i'.origins = i.origins ∨ ∀ u, i.ty ≠ .ref u) →
        EffLe i.eff i'.eff → P i' s3 ∧ (i.ty = .never → P i' (seqDead s3))) :
    QS (Check.chkChain (n + 2) blk e) s P := by
  simp only [Check.chkChain]
  qs_bindc; apply qs_modifyCtx; intro _ _
  exact seq_qs_chkExprPre (h _ (seq_eq_ctx s _ rfl rfl rfl rfl rfl rfl rfl (h15 := hkb.symm)) rfl)

/-- `chkBlock (n+1)` is `chkExpr n`, then the flow dead after a value of type `!`. -/
theorem seq_qs_chkBlock {e : Expr} {s : St} {P : Check.Info → St → Prop}
    (h : QS (Check.chkExpr n e) s fun i s2 => P i s2 ∧ (i.ty = .never → P i (seqDead s2))) :
    QS (Check.chkBlock (n + 1) e) s P := by
  simp only [Check.chkBlock]
  refine qs_bind' (fr_chkExpr' _ _) (fun _ => by fr_tac) (qs_mono h fun i s2 hp _ _ => ?_)
  split
  · rename_i hn
    exact qs_bind' (fr_modifyFlow _) (fun _ => fr_pure _)
      (qs_modifyFlow fun _ _ => qs_pure (hp.2 (by simpa using hn)))
  · exact qs_pure hp.1

/-! ## `chkExpr` -/

theorem simE_succ (hK : SimK p C n) : SimE p C (n + 1) := by
  intro e hk s Γ cm mk hw hsyn ha hv hasg hgi hi hgh
  refine seq_qs_chkExpr hi.winv.kb fun s1 h1 hb1 => qs_mono (hK e hk s1 Γ cm mk hw hsyn ha
    hv hasg (GImm.st hgi h1.guards h1.clause) (h1.inv hi)
    (hgh.ctlS h1.ctl (by omega))) ?_
  rintro i s2 ⟨o, ho, hp, ha⟩ s3 h3 i' hty hos hab
  simp only [hb1] at hp
  have hq := ((PostE.pre h1 hp).post h3).info hty hos hab
  have ha' := fun hng' r hr t ht hw' =>
    ha hng' r hr t (h1.aLv.2 ht) (by rw [h1.withs]; exact hw')
  exact ⟨⟨o, ho, hq, ha'⟩, fun hn => ⟨o, ho, hq.dead (hty.trans hn), ha'⟩⟩

theorem ctlE_succ (hK : CtlK p n) : CtlE p (n + 1) := by
  intro e s hw hwi hgs
  refine seq_qs_chkExpr hwi.kb fun s1 h1 _ => qs_mono (hK e s1 hw (h1.winv hwi) (hgs.mv h1.guards)) ?_
  rintro i s2 ⟨hc, hw2, hk, hst⟩ s3 h3 _ _ _ _
  have hc3 := (h1.ctl.trans hc).trans h3.ctl
  have hk3 := (h1.keep.trans hk (h1.ctl (p := p)) hwi).trans h3.keep
    ((h1.ctl (p := p)).trans hc) hwi
  have hst3 : asgs e = [] → GuardsQ s → StaleK s s3 := fun ha hq =>
    (h1.stk.trans (h1.ctl (p := p)) (hst ha (hq.ctl (h1.ctl (p := p))))).trans ((h1.ctl (p := p)).trans hc) h3.stk
  exact ⟨⟨hc3, h3.winv hw2, hk3, hst3⟩, fun _ => ⟨hc3.trans (seq_ctl_dead p s3),
    seq_winv_dead (h3.winv hw2), hk3.trans (seq_keep_dead _ s3) hc3 hwi,
    fun ha hq => (hst3 ha hq).trans hc3 (seq_stk_dead s3)⟩⟩

theorem goodE_succ (hK : GoodK p C n) : GoodE p C (n + 1) := by
  intro e hk s sc hw hsyn hwi hgs hg hcs hbt
  refine seq_qs_chkExpr hwi.kb fun s1 h1 _ => qs_mono (hK e hk s1 sc hw hsyn (h1.winv hwi)
    (hgs.mv h1.guards) (h1.glob hg)
    (h1.capScope hcs) (h1.bindTy hbt)) ?_
  rintro i s2 hne s3 _ i' hty _ _
  rw [hty]; exact ⟨hne, fun _ => hne⟩

/-! ## `chkChain` -/

/-- Through `chkKind`: `chkChain`'s state between its `modifyCtx` and `chkExpr`'s prelude keeps
the block (`keepBlock`), where no invariant holds (`WInv0.kb`). -/
theorem simC_succ (hK : SimK p C n) : SimC p C (n + 2) := by
  intro e blk hk s Γ cm mk hw hsyn ha hv hasg hgi hi hgh
  refine seq_qs_chkChain hi.winv.kb fun s1 h1 hb1 => qs_mono (hK e (by omega) s1 Γ cm mk hw hsyn ha
    hv hasg (GImm.st hgi h1.guards h1.clause) (h1.inv hi)
    (hgh.ctlS h1.ctl (by omega))) ?_
  rintro i s2 ⟨o, ho, hp, ha⟩ s3 h3 i' hty hos hab
  simp only [hb1] at hp
  have hq := ((PostE.pre h1 hp).post h3).info hty hos hab
  have ha' := fun hng' r hr t ht hw' =>
    ha hng' r hr t (h1.aLv.2 ht) (by rw [h1.withs]; exact hw')
  exact ⟨⟨o, ho, hq, ha'⟩, fun hn => ⟨o, ho, hq.dead (hty.trans hn), ha'⟩⟩

theorem ctlC_succ (hK : CtlK p n) : CtlC p (n + 2) := by
  intro e blk s hw hwi hgs
  refine seq_qs_chkChain hwi.kb fun s1 h1 _ => qs_mono (hK e s1 hw (h1.winv hwi) (hgs.mv h1.guards)) ?_
  rintro i s2 ⟨hc, hw2, hk, hst⟩ s3 h3 _ _ _ _
  have hc3 := (h1.ctl.trans hc).trans h3.ctl
  have hk3 := (h1.keep.trans hk (h1.ctl (p := p)) hwi).trans h3.keep
    ((h1.ctl (p := p)).trans hc) hwi
  have hst3 : asgs e = [] → GuardsQ s → StaleK s s3 := fun ha hq =>
    (h1.stk.trans (h1.ctl (p := p)) (hst ha (hq.ctl (h1.ctl (p := p))))).trans ((h1.ctl (p := p)).trans hc) h3.stk
  exact ⟨⟨hc3, h3.winv hw2, hk3, hst3⟩, fun _ => ⟨hc3.trans (seq_ctl_dead p s3),
    seq_winv_dead (h3.winv hw2), hk3.trans (seq_keep_dead _ s3) hc3 hwi,
    fun ha hq => (hst3 ha hq).trans hc3 (seq_stk_dead s3)⟩⟩

theorem goodC_succ (hK : GoodK p C n) : GoodC p C (n + 2) := by
  intro e blk hk s sc hw hsyn hwi hgs hg hcs hbt
  refine seq_qs_chkChain hwi.kb fun s1 h1 _ => qs_mono (hK e (by omega) s1 sc hw hsyn (h1.winv hwi)
    (hgs.mv h1.guards) (h1.glob hg)
    (h1.capScope hcs) (h1.bindTy hbt)) ?_
  rintro i s2 hne s3 _ i' hty _ _
  rw [hty]; exact ⟨hne, fun _ => hne⟩

/-! ## `chkBlock` -/

theorem simB_succ (hE : SimE p C n) : SimB p C (n + 1) := by
  intro e hk s Γ cm mk hw hsyn ha hv hasg hgi hi hgh
  refine seq_qs_chkBlock (qs_mono (hE e (by omega) s Γ cm mk hw hsyn ha hv hasg hgi hi (hgh.mono (by omega))) ?_)
  rintro i s2 ⟨o, ho, hp, ha⟩
  exact ⟨⟨o, ho, hp, ha⟩, fun hn => ⟨o, ho, hp.dead hn, ha⟩⟩

theorem ctlB_succ (hE : CtlE p n) : CtlB p (n + 1) := by
  intro e s hw hwi hgs
  refine seq_qs_chkBlock (qs_mono (hE e s hw hwi hgs) ?_)
  rintro i s2 ⟨hc, hw2, hk, hst⟩
  exact ⟨⟨hc, hw2, hk, hst⟩, fun _ => ⟨hc.trans (seq_ctl_dead p s2), seq_winv_dead hw2,
    hk.trans (seq_keep_dead _ s2) hc hwi, fun ha hq => (hst ha hq).trans hc (seq_stk_dead s2)⟩⟩

theorem goodB_succ (hE : GoodE p C n) : GoodB p C (n + 1) := by
  intro e hk s sc hw hsyn hwi hgs hg hcs hbt
  refine seq_qs_chkBlock (qs_mono (hE e (by omega) s sc hw hsyn hwi hgs hg hcs hbt) ?_)
  rintro i s2 h
  exact ⟨h, fun _ => h⟩

end

end KW.Refine
