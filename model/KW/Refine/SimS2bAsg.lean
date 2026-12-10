/-
S2b (decision 3522): `*b = e` through a local. Weir's `chkKind` `.assign` at a `.deref` place: the
value, `writeEndsLoans`, `noteWrite`, the type checks, `storePlace` of the value's origins,
`retireVariantsBy` for a payload holding an enum, the `&mut` test of `b`'s type. Its frame, site,
no-stale-name and frame-ownership cases (the simulation is `SimS2bSim.lean`); `All p C n` at the
fuel below. The write after the value is a renewal of the state it starts in (`qs_asgDTail`).
Decision 6535 takes the write out of S1 code, so these cases are unreached; they stay checked for
the day the relation carries `Ctx.writtenThrough`'s kill.
-/
module

public import KW.Refine.SimAllDefs
public import KW.Refine.AsgDerefSpec

@[expose] public section

namespace KW.Refine

section
variable {p : Program} {C : W2.Cert} {n : Nat}

theorem asgD_fv {l : Nat} {b : String} {rhs : Expr} :
    W2.fv (.assign l (.deref (.var b)) rhs) = b :: W2.fv rhs := rfl

/-- S2b stub: the frame of `*b = e`. -/
theorem ctlK_asgDeref (hn : All p C n) : ∀ (l : Nat) (b : String) (rhs : Expr),
    CtlAt p (Check.chkKind (n + 1)) (.assign l (.deref (.var b)) rhs) := by
  intro l b rhs s hw hwi hgs
  obtain ⟨_, -, -, hc1⟩ := codeS1_asgDeref (by simpa [codeT] using hw)
  have hfr : ∀ y ∈ W2.fv rhs, y ∈ W2.fv (.assign l (.deref (.var b)) rhs) := fun y hy => by
    rw [asgD_fv]; exact List.mem_cons_of_mem _ hy
  rw [chkKind_assign_deref]
  qs_bindc; apply qs_prog; intro _ _
  rw [hwi.prog]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => fr_asgDTail _ _ _ _ _)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => qs_mono (hn.ctlE rhs s1 (w2T hc1)
      (h1.winv hwi) (hgs.sub h1.guards (by gpart) (by gpart)))
      fun i s2 ⟨hc2, hw2, hk2, hst2⟩ s3 h3 _ _ => ?_)
  have hw3 : WInv p s3 := h3.winv hw2
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  have hk3 : Keep (W2.fv (.assign l (.deref (.var b)) rhs)) s s3 :=
    ((h1.keep.trans (hk2.mono hfr) (h1.ctl (p := p)) hwi).trans h3.keep (h1.ctl.trans hc2) hwi)
  refine qs_mono (qs_asgDTail hw3) fun _ s4 ⟨_, hr⟩ => ?_
  refine ⟨hc3.trans (hr.ctl hw3), hr.winv hw3, hk3.trans (hr.keep hw3) hc3 hwi, fun ha hgq => ?_⟩
  exact (nst_seqStk h1 hc2 (hst2 (by simpa [asgs] using ha) (hgq.ctl (h1.ctl (p := p)))) h3).trans
    hc3 (hr.staleK hw3)

/-- S2b stub: the site lemma of `*b = e`. -/
theorem goodK_asgDeref (hn : All p C n) : ∀ (l : Nat) (b : String) (rhs : Expr),
    3 * wd (.assign l (.deref (.var b)) rhs) < n + 2 →
    GoodAt p C (Check.chkKind (n + 1)) (.assign l (.deref (.var b)) rhs) := by
  intro l b rhs _ s _ hw _ hwi hgs _ _ _
  obtain ⟨_, -, -, hc1⟩ := codeS1_asgDeref hw
  rw [chkKind_assign_deref]
  qs_bindc; apply qs_prog; intro _ _
  rw [hwi.prog]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => fr_asgDTail _ _ _ _ _)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => qs_mono (hn.ctlE rhs s1 (w2T hc1)
      (h1.winv hwi) (hgs.sub h1.guards (by gpart) (by gpart)))
      fun i s2 ⟨_, hw2, _, _⟩ s3 h3 _ _ => ?_)
  exact qs_mono (qs_asgDTail (h3.winv hw2)) fun _ _ ⟨he, _⟩ => by subst he; rfl

/-- S2b stub: no stale name in `*b = e`. -/
theorem nstK_asgDeref (hn : All p C n) : ∀ (l : Nat) (b : String) (rhs : Expr),
    3 * wd (.assign l (.deref (.var b)) rhs) < n + 2 →
    NStAt p (Check.chkKind (n + 1)) (.assign l (.deref (.var b)) rhs) := by
  intro l b rhs hk s hp hw ha hwi hgq hgs
  have hkx : 3 * wd rhs < n := by simp only [wd] at hk; omega
  obtain ⟨_, -, -, hc1⟩ := codeS1_asgDeref hw
  have ha' : asgs rhs = [] := by simpa [asgs] using ha
  rw [asgD_fv, chkKind_assign_deref]
  qs_bindc; apply qs_prog; intro _ _
  rw [hwi.prog]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => fr_asgDTail _ _ _ _ _)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => ?_)
  have hg1 : GSyn s1 rhs := hgs.sub h1.guards (by gpart) (by gpart)
  refine qs_mono (qs_and (hn.ctlE rhs s1 (w2T hc1) (h1.winv hwi) hg1)
    (hn.nstE rhs hkx s1 hp hc1 ha' (h1.winv hwi) (hgq.ctl (h1.ctl (p := p))) hg1))
    fun i s2 ⟨⟨hc2, hw2, _, hst2⟩, hna⟩ s3 h3 _ _ => ?_
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  have hst3 : StaleK s s3 := nst_seqStk h1 hc2 (hst2 ha' (hgq.ctl (h1.ctl (p := p)))) h3
  have hns := hna.stk (SeqEq.ctl (p := p) h1) h1.stk
  intro hq x hx id f hd
  rcases List.mem_cons.mp hx with rfl | hx
  · exact qs_asgDTail_dead (h3.winv hw2) (hd.stk hc3 hst3) hq
  · exact hns x hx id f hd

/-- S2b stub: frame ownership across `*b = e`. -/
theorem frK_asgDeref (hn : All p C n) : ∀ (l : Nat) (b : String) (rhs : Expr),
    FrAt p (Check.chkKind (n + 1)) (.assign l (.deref (.var b)) rhs) := by
  intro l b rhs s hw hwi hgs
  obtain ⟨_, -, -, hc1⟩ := codeS1_asgDeref hw
  rw [chkKind_assign_deref]
  qs_bindc; apply qs_prog; intro _ _
  rw [hwi.prog]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => fr_asgDTail _ _ _ _ _)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => qs_mono (qs_and (hn.frE rhs s1 hc1
      (h1.winv hwi) (hgs.sub h1.guards (by gpart) (by gpart))) (hn.ctlE rhs s1 (w2T hc1)
      (h1.winv hwi) (hgs.sub h1.guards (by gpart) (by gpart))))
      fun i s2 ⟨hf2, _, hw2, _⟩ s3 h3 _ _ => ?_)
  have hw3 : WInv p s3 := h3.winv hw2
  exact qs_mono (qs_asgDTail hw3) fun _ _ ⟨_, hr⟩ h => hr.frLive hw3
    (FrLive.ctx h3.frame h3.flow h3.aborted (hf2 (FrLive.ctx h1.frame h1.flow h1.aborted h)))

end

end KW.Refine
