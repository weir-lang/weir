/-
Operands: `chkArgs` at fuel `n + 1` from the operand statements at fuel `n` (frame, `Good`, and
the simulation against `W2.chkArgs`).
-/
module

public import KW.Refine.SimCallBase

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-! ## Lists of operands -/

theorem call_mem_inW2 : ∀ {args : List Expr}, codesS1 args = true → ∀ a ∈ args, codeS1 a = true
  | [], _, _, h => by simp at h
  | b :: bs, h, a, ha => by
    simp only [codesS1, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact call_mem_inW2 h.2 a ha

theorem call_mem_synOK : ∀ {args : List Expr}, synOKL args = true → ∀ a ∈ args, synOK a = true
  | [], _, _, h => by simp at h
  | b :: bs, h, a, ha => by
    simp only [synOKL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact call_mem_synOK h.2 a ha

theorem call_mem_noGuard : ∀ {args : List Expr}, noGuardL args = true → ∀ a ∈ args, noGuard a = true
  | [], _, _, h => by simp at h
  | b :: bs, h, a, ha => by
    simp only [noGuardL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact call_mem_noGuard h.2 a ha

theorem call_mem_fv : ∀ {args : List Expr} {a : Expr}, a ∈ args → ∀ x ∈ W2.fv a, x ∈ W2.fvs args
  | [], _, h => by simp at h
  | b :: bs, a, ha => by
    intro x hx
    simp only [W2.fvs, List.mem_append]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inl hx
    · exact .inr (call_mem_fv ha x hx)

theorem call_zip_right {α β} : ∀ {xs : List α} {ys : List β} {b : β}, ys.length = xs.length → b ∈ ys →
    ∃ a, (a, b) ∈ xs.zip ys
  | _, [], _, _, h => by simp at h
  | [], y :: ys, _, h, _ => by simp at h
  | x :: xs, y :: ys, b, h, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨x, by simp⟩
    · obtain ⟨a, ha⟩ := call_zip_right (xs := xs) (by simpa using h) hb
      exact ⟨a, by simp [ha]⟩

/-! ## Facts the loop carries -/

theorem call_glob_LR {p : Program} {C : W2.Cert} {s s' : St} (h : Glob p C s) (hl : call_LR p s s') :
    Glob p C s' := by
  have hk : s'.known = s.known := hl.keeps.known
  obtain ⟨⟩ := h; constructor <;> (try rw [hk]) <;> assumption

theorem call_capScope_LR {p : Program} {s s' : St} {sc : W2.Scope} (h : CapScope p s sc)
    (hl : call_LR p s s') : CapScope p s' sc := by
  unfold CapScope; rw [call_binds_eq hl.scopes]; exact h

theorem call_bindTy_LR {p : Program} {s s' : St} (h : BindTy s) (hw : WInv p s) (hl : call_LR p s s') :
    BindTy s' := by
  intro id hid
  rw [call_binds_eq hl.scopes] at hid
  have := h id hid
  obtain ⟨l, hl0⟩ : ∃ l, s.ctx.locals[id]? = some l := ⟨_, Array.getElem?_eq_getElem (hw.bindSz id hid)⟩
  have hl' := hl.locals.same id l hl0
  simp only [Array.getD_eq_getD_getElem?, hl0, hl', Option.getD_some] at this ⊢
  exact this

theorem fr_call_tail (n : Nat) (args : List Expr) (extra : List String) (line : Nat) :
    Fr (call_tail n args extra line) := by
  unfold call_tail; fr_tac

/-! ## The dead frame node across the operand loop (decision 1722) -/

/-- An operand of an operand list assigning nothing assigns nothing. -/
theorem asgsL_nil_mem : ∀ {args : List Expr}, asgsL args = [] → ∀ a ∈ args, asgs a = []
  | [], _, _, h => by simp at h
  | b :: bs, h, a, ha => by
    simp only [asgsL, List.append_eq_nil_iff] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact asgsL_nil_mem h.2 a ha

/-- `StaleK.trans` along the operand loop's relation. -/
theorem StaleK.transLR {p : Program} {a b c : St} (h1 : StaleK a b) (hc : call_LR p a b)
    (h2 : StaleK b c) : StaleK a c := fun f id hf hid h =>
  h2 f id (by rw [hc.frame]; exact hf) (Nat.lt_of_lt_of_le hid hc.locals.size) (h1 f id hf hid h)

/-- `hold` keeps the dead frame node. -/
theorem call_qs_hold_stk {p : Program} {t : CTy} {os : List Nat} {line : Nat} {s : St}
    (hw : WInv p s) : QS (Check.hold t os line) s fun _ s' => StaleK s s' := by
  intro _
  rw [call_run_hold]
  dsimp only
  split
  · exact StaleK.refl s
  · exact call_hold_stk t os line hw

/-- `StaleK` to a state agreeing on the older locals' ownership and on origins and records. -/
theorem StaleK.tail {p : Program} {s s1 s' : St} (hw : WInv p s) (h : StaleK s s1)
    (hf : ∀ id, id < s.ctx.locals.size → s'.flow.get id = s1.flow.get id)
    (ho : ∀ id, id < s.ctx.locals.size → s'.flow.orig id = s1.flow.orig id)
    (ha : s'.aborted = s1.aborted) : StaleK s s' :=
  fun f id hfr hid hs => by
    have h1 := h f id hfr hid hs
    exact ⟨⟨by rw [hf f (hw.frame f hfr).1]; exact h1.1.1, by rw [ho id hid]; exact h1.1.2⟩,
      by rw [ha]; exact h1.2⟩

set_option maxHeartbeats 2000000 in
/-- The operand loop keeps the dead frame node when no operand assigns (decision 1722). -/
theorem call_loop_stk {p : Program} {n : Nat} {extra : List String} {s0 : St} :
    ∀ (xs : List Expr) (acc : Check.Eff × List CTy × List (List Nat) × List Check.Owner × List Expr)
      (s : St),
      (∀ a ∈ xs, ∀ nm s1, call_LR p s0 s1 → WInv p s1 →
        QS (Check.withLater nm (Check.chkExpr n a)) s1 fun _ s2 =>
          Ctl p s1 s2 ∧ WInv p s2 ∧ StaleK s1 s2) →
      call_LR p s0 s → WInv p s → StaleK s0 s →
      QS (forIn xs acc (call_body n extra)) s fun _ s' => call_LR p s0 s' ∧ WInv p s' ∧ StaleK s0 s' := by
  intro xs
  induction xs with
  | nil =>
    intro acc s _ hl hw hst
    exact qs_pure ⟨hl, hw, hst⟩
  | cons a xs ih =>
    intro acc s hstep hl hw hst
    rw [List.forIn_cons]
    refine qs_bind' (fr_call_body n extra a acc) (fun r => ?_) ?_
    · cases r
      · exact fr_pure _
      · exact fr_forIn fun a b => fr_call_body n extra a b
    unfold call_body
    refine qs_bind' (fr_withLater _ (fr_chkExpr' n a)) (fun _ => by fr_tac)
      (qs_mono (hstep a List.mem_cons_self _ s hl hw) fun i s2 ⟨hc2, hw2, hst2⟩ _ _ => ?_)
    qs_bindc; qs_noopc; intro _ _
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_and (call_qs_hold hw2)
      (call_qs_hold_stk hw2)) fun _ s3 ⟨⟨hl3, hw3, _⟩, hst3⟩ _ _ => ?_)
    refine qs_pure ?_
    intro _ _
    dsimp only
    have hl2 : call_LR p s0 s2 := hl.trans (call_LR.of_ctl hc2)
    exact ih _ s3 (fun b hb => hstep b (List.mem_cons_of_mem _ hb)) (hl2.trans hl3) hw3
      ((hst.transLR hl hst2).transLR hl2 hst3)

/-! ## Frame and `Good` -/

theorem ctlA_succ {p : Program} {n : Nat} (hc : CtlE p n) : CtlA p (n + 1) := by
  intro ts args extra line s hargs hw hgs
  refine qs_chkArgs hw.mutFree.footing ?_
  split
  · exact qs_err_bind hw.mute fun _ => fr_call_tail n args extra line
  have hS : QS (forIn args (({} : Check.Eff), ([] : List CTy), ([] : List (List Nat)),
      ([] : List Check.Owner), args) (call_body n extra)) s fun _ s' =>
        asgsL args = [] → GuardsQ s → StaleK s s' :=
    fun hq hn hgq => (call_loop_stk args _ s
      (fun a ha nm s1 hl1 hw1 => qs_mono (call_later_ctl (fr_chkExpr' n a) (hc a) (call_mem_inW2 hargs a ha)
        hw1 (hgs.mem ha hl1.guards))
        fun _ _ ⟨h1, h2, _, h4⟩ => ⟨h1, h2, h4 (asgsL_nil_mem hn a ha)
          (fun g hg => hgq g (hl1.guards ▸ hg))⟩)
      (call_LR.refl p s) hw (StaleK.refl s) hq).2.2
  refine call_qs_tail hw (qs_mono (qs_and (call_loop_ctl (E := fun _ _ => True) (N := W2.fvs args) hw
    args _ s rfl
    (fun a ha nm s1 hl1 hw1 => qs_mono (call_later_ctl (fr_chkExpr' n a) (hc a) (call_mem_inW2 hargs a ha) hw1
      (hgs.mem ha hl1.guards))
      fun _ _ ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3, trivial⟩)
    (fun a ha => call_mem_fv ha) (call_LR.refl p s) hw (Keep.refl _ s)) hS)
    fun r s1 ⟨⟨hl, hw1, hk, _⟩, hst⟩ => ⟨hl, hw1, fun s' hc' hw' hf ha _ _ ho _ _ => ⟨hc', hw',
      call_keep_flow hk (fun id hid => hf id (hw.bindSz id hid)) ha,
      fun hn hgq => StaleK.tail hw (hst hn hgq) hf ho ha⟩⟩)

theorem goodA_succ {p : Program} {C : W2.Cert} {n : Nat} (hg : GoodE p C n) (hc : CtlE p n) :
    GoodA p C (n + 1) := by
  intro ts args extra line s sc hfuel hargs hsyn hw hgs hgl hcs hbt
  refine qs_chkArgs hw.mutFree.footing ?_
  split
  · exact qs_err_bind hw.mute fun _ => fr_call_tail n args extra line
  refine call_qs_tail hw (qs_mono (call_loop_ctl
    (E := fun _ i => i.ty.hasErr = false) (N := W2.fvs args) hw args _ s rfl
    (fun a ha nm s1 hl1 hw1 => qs_mono (qs_and
      (call_later_ctl (fr_chkExpr' n a) (hc a) (call_mem_inW2 hargs a ha) hw1 (hgs.mem ha hl1.guards))
      (call_later_good (fr_chkExpr' n a)
        (hg a (by have := wd_le_wdL _ ha; omega))
        (call_mem_inW2 hargs a ha) (call_mem_synOK hsyn a ha) hw1 (hgs.mem ha hl1.guards)
        (call_glob_LR hgl hl1)
        (call_capScope_LR hcs hl1) (call_bindTy_LR hbt hw hl1)))
      fun _ _ ⟨⟨h1, h2, h3, _⟩, h4⟩ => ⟨h1, h2, h3, h4⟩)
    (fun a ha => call_mem_fv ha) (call_LR.refl p s) hw (Keep.refl _ s))
    fun r s1 ⟨hl, hw1, hk, is, hlen, hE, hty, _⟩ => ⟨hl, hw1, fun s' _ _ _ _ _ _ _ _ _ => ?_⟩)
  intro t ht
  simp only [hty, List.nil_append, List.mem_map] at ht
  obtain ⟨i, hi, rfl⟩ := ht
  obtain ⟨a, ha⟩ := call_zip_right hlen hi
  exact CTy.ne_err_of_hasErr (hE _ ha)

end KW.Refine
