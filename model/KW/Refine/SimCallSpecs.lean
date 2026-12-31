/-
Quiet specs of the helpers a call and a perform run after their operands.
-/
module

public import KW.Refine.SimCallSim
public import KW.Refine.AsgSpec

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-! ## Zips by position -/

theorem call_zip_idx {α β} {xs : List α} {ys : List β} {a : α} {b : β} (h : (a, b) ∈ xs.zip ys) :
    ∃ j, ∃ (h1 : j < xs.length) (h2 : j < ys.length), xs[j] = a ∧ ys[j] = b := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp h
  have hj' : j < xs.length ∧ j < ys.length := Nat.lt_min.mp (by simpa using hj)
  refine ⟨j, hj'.1, hj'.2, ?_⟩
  rw [List.getElem_zip] at he
  simpa using he

theorem call_idx_zip {α β} {xs : List α} {ys : List β} {j : Nat} (h1 : j < xs.length) (h2 : j < ys.length) :
    (xs[j], ys[j]) ∈ xs.zip ys := by
  have : j < (xs.zip ys).length := by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨h1, h2⟩
  have := List.getElem_mem this
  rwa [List.getElem_zip] at this

/-! ## The result's loan (S1b)

`&x` takes a loan, so a call's or perform's result whose origins hold one may take a loan of its
own (`resultLoan`): a fresh loan local, unowned and with no origins, which no binding names. -/

/-- The state after a result takes loan `L` (`resultLoan`): a loan local pushed and recorded. -/
def pushLoan (s : St) (L : Check.Loan) (line : Nat) : St :=
  { s with
    ctx := { s.ctx with
      locals := s.ctx.locals.push ⟨"loan", .loan, .unit, s.ctx.level, line⟩,
      loans := s.ctx.loans ++ [(s.ctx.locals.size, L)] },
    flow := (s.flow.set s.ctx.locals.size false).setOrig s.ctx.locals.size [] }

theorem pushLoan_lvl (s : St) (L : Check.Loan) (line : Nat) (id : Nat) :
    lvlOf (pushLoan s L line) id = if id = s.ctx.locals.size then s.ctx.level else lvlOf s id := by
  unfold lvlOf pushLoan
  rw [call_getD_push]
  split <;> rfl

theorem pushLoan_get (s : St) (L : Check.Loan) (line : Nat) (id : Nat) :
    (pushLoan s L line).flow.get id = if id = s.ctx.locals.size then false else s.flow.get id := by
  simp only [pushLoan, Flow.get_setOrig, Flow.get_set]

theorem pushLoan_locExt (s : St) (L : Check.Loan) (line : Nat) : LocExt s (pushLoan s L line) :=
  ⟨by simp [pushLoan], fun id l h => by
    simp only [pushLoan, Array.getElem?_push]
    have : id < s.ctx.locals.size := by
      rcases Nat.lt_or_ge id s.ctx.locals.size with h' | h'
      · exact h'
      · rw [Array.getElem?_eq_none h'] at h; cases h
    rw [ite_eq_right (by omega)]; exact h⟩

/-- The loan local keeps every older local and its origins. -/
theorem pushLoan_ofix (s : St) (L : Check.Loan) (line : Nat) : OFix s (pushLoan s L line) :=
  ⟨by simp [pushLoan], fun id hid => by
    show ((s.flow.set _ false).setOrig _ []).orig id = _
    rw [Flow.orig_setOrig, ite_eq_right (by omega)]; rfl⟩

theorem pushLoan_oKeep (s : St) (L : Check.Loan) (line : Nat) :
    OKeep s s.flow (pushLoan s L line).flow := fun id j hid h => by
  rw [(pushLoan_ofix s L line).2 id hid]; exact h

theorem pushLoan_ctl {p : Program} {s : St} (L : Check.Loan) (line : Nat) (hw : WInv p s) :
    Ctl p s (pushLoan s L line) :=
  ⟨keeps_triv rfl rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, pushLoan_locExt s L line,
    fun id hid => by rw [pushLoan_get, ite_eq_right (by have := hw.pendSz id hid; omega)],
    AbExt.of_eq rfl, rfl, rfl,
    fun fr id _ hid _ h => OrigOn.of_eq (by rw [(pushLoan_ofix s L line).2 id hid]; exact h) rfl,
    ⟨rfl, rfl, rfl, rfl⟩⟩

theorem pushLoan_stk {p : Program} {s : St} (L : Check.Loan) (line : Nat) (hw : WInv p s) :
    StaleK s (pushLoan s L line) := fun f id hf hid hs => by
  have hfs : f < s.ctx.locals.size := (hw.frame f hf).1
  exact ⟨((hs.1.set (j := s.ctx.locals.size) (b := false) (by omega)).setOrig (by omega)), hs.2⟩

theorem pushLoan_frLive {s : St} (L : Check.Loan) (line : Nat) {p : Program} (hw : WInv p s)
    (h : FrLive s) : FrLive (pushLoan s L line) :=
  FrLive.of_eq (s := s) (s' := pushLoan s L line) rfl (fun fr hfr => by
    rw [pushLoan_get, ite_eq_right (by have := (hw.frame fr hfr).1; omega)]) rfl h

/-- The loan local `pushLoan` records is a loan-kind local (`WInv0.loanK`). -/
theorem pushLoan_loanK {s : St} (L : Check.Loan) (line : Nat)
    (hk : ∀ q ∈ s.ctx.loans, (s.ctx.locals.getD q.1 default).kind = .loan) :
    ∀ q ∈ (pushLoan s L line).ctx.loans, ((pushLoan s L line).ctx.locals.getD q.1 default).kind = .loan := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · have k := hk q hq
    rw [(pushLoan_locExt s L line).getD (lt_of_kind_loan k)]; exact k
  · rw [List.mem_singleton] at hq; subst hq
    show ((s.ctx.locals.push _).getD s.ctx.locals.size default).kind = _
    rw [call_getD_push, ite_eq_left rfl]

theorem pushLoan_winv {p : Program} {s : St} (L : Check.Loan) (line : Nat) (hw : WInv p s) :
    WInv p (pushLoan s L line) := by
  have hsz : (pushLoan s L line).ctx.locals.size = s.ctx.locals.size + 1 := by simp [pushLoan]
  have hlv : ∀ id, id < s.ctx.locals.size → lvlOf (pushLoan s L line) id = lvlOf s id := fun id h => by
    rw [pushLoan_lvl, ite_eq_right (by omega)]
  refine ⟨⟨hw.prog, hw.mute, hw.abKeys, hw.withsLt, ?_, ?_, hw.pendFresh, hw.pendNG, ?_, ?_, ?_,
    ?_, ?_, hw.guardLe, fun u F hF => by have := hw.abSz u F hF; rw [hsz]; omega, hw.outer,
    hw.capsLe.of_ctx rfl rfl, ?_, fun ws h x id hm => by
      obtain ⟨h1, h2, h3, h4⟩ := hw.selfIds ws h x id hm
      exact ⟨by rw [hsz]; omega, h2, h3, h4⟩, hw.ownW, MutFree.of_ctx hw.mutFree, hw.kb,
    pushLoan_loanK L line hw.loanK,
    varK_ext hw.varK (pushLoan_locExt s L line) rfl,
    genU_ext hw.genU (pushLoan_locExt s L line) (fun _ _ hm => hm)
      (fun j hj h => by rw [pushLoan_get, ite_eq_right (by omega)]; exact h)
      (fun _ _ h => h) (kind_push_ne rfl nofun)⟩,
    hw.stack.lex rfl rfl rfl rfl (Int.le_refl _) (pushLoan_locExt s L line) rfl rfl⟩
  · intro id hid; rw [hlv id (hw.pendSz id hid)]; exact hw.pendLe id hid
  · intro id hid; rw [hsz]; have := hw.pendSz id hid; omega
  · intro u F hF id hid hl
    rw [hlv id (hw.pendSz id hid)] at hl
    rw [pushLoan_get, ite_eq_right (by have := hw.pendSz id hid; omega)]
    exact hw.abPend u F hF id hid hl
  · intro g hg id hid; rw [hsz]; have := hw.guardIds g hg id hid; omega
  · rw [hsz]
    exact setAt_size_le _ _ _ _ _ (by have := hw.flowSz; simp at this ⊢; omega) (by omega)
  · intro id hid; rw [hsz]; have := hw.bindSz id hid; omega
  · intro id hid; rw [hlv id (hw.bindSz id hid)]; exact hw.bindLe id hid
  · intro f hf
    obtain ⟨h1, h2, h3, h4⟩ := hw.frame f hf
    refine ⟨by rw [hsz]; omega, h2, h3, h4.of_ctx (pushLoan_locExt s L line).size
      (fun _ hn => (pushLoan_locExt s L line).getD hn) rfl rfl rfl (fun t ht => .inl ht) rfl⟩

/-- T1 (`sharedEndsExclusive`) renews loans only (`qs_endLoans_renew`'s loop); handler state a
`shared` receiver's clause borrows renews none. -/
theorem qs_sharedEndsExclusive_renew {lp : Check.LoanPlace} {l n : Nat} {s : St}
    (hk : ∀ q ∈ s.ctx.loans, (s.ctx.locals.getD q.1 default).kind = .loan) :
    QS (Check.sharedEndsExclusive lp l n) s fun _ s' => RenewSt s s' := by
  unfold Check.sharedEndsExclusive
  qs_bindc; apply qs_getCtx; intro _ _
  split
  · exact qs_pure (RenewSt.refl s)
  · qs_bindc; apply qs_getFlow; intro _ _
    refine qs_bind' (by fr_tac) (fun _ => fr_pure _) (qs_mono (qs_forIn_renew (RenewSt s)
      (fun _ _ => by fr_tac) ?_ s (RenewSt.refl s)) fun _ s2 h2 _ _ => qs_pure h2)
    rintro ⟨x, ln⟩ hmem s1 h1
    dsimp only
    split
    · exact qs_pure h1
    · qs_bindc; apply qs_getFlow; intro _ _
      split
      · exact qs_pure h1
      · exact qs_bind' (fr_renewLoan x _) (fun _ => fr_pure _)
          (qs_mono (qs_renewLoan h1 (hk _ hmem)) fun _ s2 h2 _ _ => qs_pure h2)

/-- The route of a result's loan is known besides, or nothing changes (`noteResultRoute`). -/
theorem qs_noteResultRoute {p : Program} {l : Nat} {ss : List Nat} {st : Option Nat} {s : St} :
    QS (Check.noteResultRoute p l ss st) s fun _ s' => RenewSt s s' := by
  unfold Check.noteResultRoute
  qs_tac
  all_goals first | exact RenewSt.refl s | exact RenewSt.routes s _

/-- A result's loan (`resultLoan`): none, or a fresh loan local, which a refining loan's ends no
other (decision 7340): the empty `RenewSt` step from `pushLoan`. -/
theorem qs_loanResult_renew (b : Bool) (t : CTy) (os : List Nat) (l : Nat) (s : St) :
    QS (Check.loanResult b t os l) s fun os' s' => (os' = os ∧ s' = s) ∨
      ∃ L, os' = Check.uniq (os ++ [s.ctx.locals.size]) ∧ RenewSt (pushLoan s L l) s' := by
  cases b with
  | false => exact qs_pure (.inl ⟨rfl, rfl⟩)
  | true =>
    simp only [Check.loanResult, ite_true]
    unfold Check.resultLoan
    qs_bindc; apply qs_getCtx; intro _ _
    split
    · exact qs_pure (.inl ⟨rfl, rfl⟩)
    qs_bindc; apply qs_getFlow; intro _ _
    qs_bindc; apply qs_prog; intro _ _
    dsimp only
    split
    · exact qs_pure (.inl ⟨rfl, rfl⟩)
    qs_bindc; exact asg_qs_newLocal fun _ _ => by
      qs_bindc; apply qs_modifyCtx; intro _ _
      qs_bindc
      exact qs_mono qs_noteResultRoute fun _ s1 h1 _ _ => qs_pure (.inr ⟨_, rfl, h1⟩)

/-- `m` reports nothing, from every state. -/
def NR {α} (m : Check.M α) : Prop := ∀ s, Quiet s (m.run s).2

section
variable {α β : Type}

theorem nr_pure (a : α) : NR (pure a : Check.M α) := fun _ => rfl
theorem nr_bind {x : Check.M α} {f : α → Check.M β} (hx : NR x) (hf : ∀ a, NR (f a)) :
    NR (x >>= f) := fun s => (hf (x.run s).1 (x.run s).2).trans (hx s)
theorem nr_forIn {γ : Type} {xs : List γ} {init : β} {f : γ → β → Check.M (ForInStep β)}
    (h : ∀ a b, NR (f a b)) : NR (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact nr_pure _
  | cons a xs ih =>
    simp only [List.forIn_cons]
    refine nr_bind (h a init) fun r => ?_
    cases r with
    | done b => exact nr_pure _
    | yield b => exact ih
end

/-- `NR` of a `do` block over state reads and writes that report nothing, and the atom `h`. -/
syntax "nr_tac" term : tactic
macro_rules
  | `(tactic| nr_tac $h) => `(tactic| repeat (first | (with_reducible intro) | with_reducible apply nr_bind | with_reducible exact nr_pure _ | with_reducible apply nr_forIn | exact $h | (exact fun _ => rfl) | split | (dsimp only)))

theorem nr_noteResultRoute (p : Program) (l : Nat) (ss : List Nat) (st : Option Nat) :
    NR (Check.noteResultRoute p l ss st) := by
  unfold Check.noteResultRoute; nr_tac (nr_pure ())

/-- A result's loan reports nothing. -/
theorem nr_loanResult (b : Bool) (t : CTy) (os : List Nat) (l : Nat) :
    NR (Check.loanResult b t os l) := by
  unfold Check.loanResult Check.resultLoan; nr_tac (nr_noteResultRoute _ _ _ _)

/-- A result's loan, as a run: it reports nothing (`nr_loanResult`), so `qs_loanResult_renew`
holds of it. -/
theorem run_loanResult_any (b : Bool) (t : CTy) (os : List Nat) (l : Nat) (s : St) :
    (Check.loanResult b t os l).run s = (os, s) ∨
      ∃ L, ((Check.loanResult b t os l).run s).1 = Check.uniq (os ++ [s.ctx.locals.size]) ∧
        RenewSt (pushLoan s L l) ((Check.loanResult b t os l).run s).2 := by
  rcases qs_loanResult_renew b t os l s (nr_loanResult b t os l s) with ⟨h1, h2⟩ | h
  · exact .inl (Prod.ext h1 h2)
  · exact .inr h

/-- A result's loan: none, or a fresh loan local and a `RenewSt` step (`resultLoan`, S1b; T1's
renewal until decision 7340). -/
theorem qs_loanResult_any {β} {s : St} {b : Bool} {t : CTy} {os : List Nat}
    {l : Nat} {f : List Nat → Check.M β} {P : β → St → Prop}
    (k : ∀ os' s', (os' = os ∧ s' = s) ∨
        (∃ L, os' = Check.uniq (os ++ [s.ctx.locals.size]) ∧ RenewSt (pushLoan s L l) s') →
        QS (f os') s' P) :
    QS (Check.loanResult b t os l >>= f) s P := by
  unfold QS at *
  simp only [StateT.run_bind]
  rcases run_loanResult_any b t os l s with h | ⟨L, h1, h2⟩
  · rw [h]; exact k _ _ (.inl ⟨rfl, rfl⟩)
  · intro hq
    have hd : ((Check.loanResult b t os l).run s).2.diags = s.diags := by
      obtain ⟨_, _, _, _, _, e⟩ := h2.st; rw [e]; rfl
    exact k _ _ (.inr ⟨L, h1, h2⟩) (hq.trans hd.symm)


/-- What a result's loan leaves (`resultLoan`, S1b): the state, or a loan local pushed onto it and
a `RenewSt` step after it, the empty one since decision 7340 (T1's renewal, decision 7220). -/
def LoanRes (s s' : St) : Prop := s' = s ∨ ∃ L l, RenewSt (pushLoan s L l) s'

theorem LoanRes.of_any {s s' : St} {os os' : List Nat} {l : Nat}
    (h : (os' = os ∧ s' = s) ∨
      ∃ L, os' = Check.uniq (os ++ [s.ctx.locals.size]) ∧ RenewSt (pushLoan s L l) s') :
    LoanRes s s' ∧ ∀ x ∈ os, x ∈ os' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨L, rfl, hr⟩
  · exact ⟨.inl rfl, fun _ h => h⟩
  · exact ⟨.inr ⟨L, l, hr⟩, fun x hx => by
      unfold Check.uniq; exact List.mem_eraseDups.mpr (List.mem_append_left _ hx)⟩

theorem LoanRes.ctl {p : Program} {s s' : St} (h : LoanRes s s') (hw : WInv p s) : Ctl p s s' := by
  rcases h with rfl | ⟨L, l, hr⟩
  · exact Ctl.refl p _
  · exact (pushLoan_ctl L l hw).trans (hr.ctl (pushLoan_winv L l hw))

theorem LoanRes.winv {p : Program} {s s' : St} (h : LoanRes s s') (hw : WInv p s) : WInv p s' := by
  rcases h with rfl | ⟨L, l, hr⟩
  · exact hw
  · exact hr.winv (pushLoan_winv L l hw)

/-- A renewal keeps the dead frame node in older locals' origins (it is no loan or variant
node). -/
theorem RenewSt.stk {p : Program} {s s' : St} (hw : WInv p s) (h : RenewSt s s') : StaleK s s' :=
  fun f id hf hid hs => by
    have hfs := (hw.frame f hf).1
    refine ⟨⟨by rw [h.own f hfs]; exact hs.1.1, h.frOrig hw hf hid hs.1.2⟩, ?_⟩
    rw [h.aborted]; exact hs.2

theorem LoanRes.stk {p : Program} {s s' : St} (h : LoanRes s s') (hw : WInv p s) : StaleK s s' := by
  rcases h with rfl | ⟨L, l, hr⟩
  · exact StaleK.refl _
  · exact (pushLoan_stk L l hw).trans (pushLoan_ctl L l hw) (hr.stk (pushLoan_winv L l hw))

theorem LoanRes.frLive {p : Program} {s s' : St} (h : LoanRes s s') (hw : WInv p s) (hf : FrLive s) :
    FrLive s' := by
  rcases h with rfl | ⟨L, l, hr⟩
  · exact hf
  · exact hr.frLive (pushLoan_winv L l hw) (pushLoan_frLive L l hw hf)

theorem LoanRes.get {s s' : St} (h : LoanRes s s') {id : Nat} (hid : id < s.ctx.locals.size) :
    s'.flow.get id = s.flow.get id := by
  rcases h with rfl | ⟨L, l, hr⟩
  · rfl
  · rw [hr.own id (by simp [pushLoan]; omega), pushLoan_get, ite_eq_right (by omega)]

theorem LoanRes.aborted {s s' : St} (h : LoanRes s s') : s'.aborted = s.aborted := by
  rcases h with rfl | ⟨L, l, hr⟩
  · rfl
  · exact hr.aborted

theorem LoanRes.dead {s s' : St} (h : LoanRes s s') : s'.flow.dead = s.flow.dead := by
  rcases h with rfl | ⟨L, l, hr⟩
  · rfl
  · exact hr.dead

theorem LoanRes.keep {s s' : St} (h : LoanRes s s') {p : Program} (hw : WInv p s) (N : List String) :
    Keep N s s' :=
  call_keep_flow (Keep.refl N s) (fun id hid => h.get (hw.bindSz id hid)) h.aborted


/-- `Post` carried past a result's loan, whose origins hold the value's (S1b), and a renewal after
it (none since decision 7340), which renames exclusive loans only: `Corr` across the loan local
as before, then across the renewal by `renew_corr` (φ reads the frame node and bound locals, no
loans). -/
theorem Post.loanRes {p : Program} {C : W2.Cert} {s s5 s6 : St} {Γ : W2.Ctx} {cm : Int}
    {mk : List Bool} {o : W2.Out} {i : Check.Info} {os' : List Nat}
    (h : Post p C s Γ cm mk o i s5) (hl : LoanRes s5 s6) (hos : ∀ x ∈ i.origins, x ∈ os') :
    Post p C s Γ cm mk o { i with origins := os' } s6 := by
  have hw5 := h.winv
  have hc := hl.ctl hw5
  refine ⟨h.ctl.trans hc, hl.winv hw5, fun hn => ?_, h.eff, fun r hr t h1 h2 h3 => ?_, h.pend,
    h.crossOk, h.selfOk, h.cause, h.escEff, h.afT, fun r hr t h1 h2 => (h.abX r hr t h1 h2).ctl hc⟩
  · obtain ⟨hcorr, hd, hty, hv, hφ⟩ := h.ok hn
    refine ⟨?_, by rw [hl.dead]; exact hd, hty, hv, (hφ.mono hos).of_ctx hc.clause hc.frame⟩
    have hcorr' : Corr p s5 s5.flow (Guarded s5) cm (binds s.ctx) o.ctx mk := call_corrX_nil hcorr
    have hbs : ∀ id ∈ locIds (binds s.ctx), id < s5.ctx.locals.size := fun id hid =>
      hw5.bindSz id (by rw [call_binds_eq h.ctl.scopes]; exact hid)
    have hk6 : Corr p s6 s6.flow (Guarded s5) cm (binds s.ctx) o.ctx mk := by
      rcases hl with rfl | ⟨L, l, hr⟩
      · exact hcorr'
      -- the loan local first (a fresh local, every origin kept), then the renewal
      have hl' : LoanRes s5 (pushLoan s5 L l) := .inr ⟨L, l, RenewSt.refl _⟩
      have hof := pushLoan_ofix s5 L l
      have hk5 : Corr p s5 (pushLoan s5 L l).flow (Guarded s5) cm (binds s.ctx) o.ctx mk :=
        CorrN.X_mono_loc (fun i hi hd => hd.keep
            (fun k hk j hj => by rw [hof.2 k (hk.elim (fun e => e ▸ hbs i hi) id)]; exact hj)
            (fun j hj h0 => by rw [hl'.get hj]; exact h0))
          (corr_flow_other hcorr' (fun id hid => hl'.get (hbs id hid))
            (fun id j hid hj => by rw [hof.2 id hid]; exact hj)
            fun _ _ h => h.flow (FieldOwnKeep.of_lt fun _ hj => hl'.get hj))
      have hc1 := pushLoan_ctl L l hw5
      exact renew_corr (pushLoan_winv L l hw5) hr
        (fun j hj => Nat.lt_of_lt_of_le (hbs j hj) hc1.locals.size)
        (corr_ext hc1.locals hc1.clause hc1.frame hk5 (call_hb hc1.scopes) hc1.hdr)
    exact CorrN.X_mono (fun _ h => .inr h) (corr_G (fun id h => by rwa [Guarded, hc.guards] at h) hk6)
  · obtain ⟨F, hF, hd, hcF⟩ := h.ab r hr t h1 h2 h3
    exact ⟨F, by rw [hl.aborted]; exact hF, hd, hcF.ext hc.locals hc.clause hc.frame (call_hb hc.scopes) hc.hdr⟩

/-- A call's or perform's `Post` carried past its result's loan (S1b). -/
theorem call_loan_post {p : Program} {C : W2.Cert} {s s5 s6 : St} {Γ : W2.Ctx} {cm : Int}
    {mk : List Bool} {e : Expr} {ty : CTy} {eff : Check.Eff} {os os' : List Nat} {ow : Check.Owner}
    {l : Nat} {R : W2.Out → Prop}
    (h6 : (os' = os ∧ s6 = s5) ∨
      ∃ L, os' = Check.uniq (os ++ [s5.ctx.locals.size]) ∧ RenewSt (pushLoan s5 L l) s6)
    (h : ∃ o, W2.chk p C Γ e = some o ∧ Post p C s Γ cm mk o ⟨ty, eff, os, ow⟩ s5 ∧ R o) :
    ∃ o, W2.chk p C Γ e = some o ∧ Post p C s Γ cm mk o ⟨ty, eff, os', ow⟩ s6 ∧ R o := by
  obtain ⟨o, h1, hP, h3⟩ := h
  obtain ⟨hl, hsub⟩ := LoanRes.of_any h6
  exact ⟨o, h1, hP.loanRes hl hsub, h3⟩

/-! ## A loop of steps that keep the state at mute 0 -/

theorem call_qs_forIn_id {γ : Type} {f : γ → PUnit → Check.M (ForInStep PUnit)} (Q : γ → Prop)
    (hfr : ∀ a b, Fr (f a b)) :
    ∀ (xs : List γ) (s : St), s.mute = 0 →
      (∀ a ∈ xs, ∀ s1 : St, s1.mute = 0 → QS (f a ⟨⟩) s1 fun r s2 => s2 = s1 ∧ r = .yield ⟨⟩ ∧ Q a) →
      QS (forIn xs ⟨⟩ f) s fun _ s' => s' = s ∧ ∀ a ∈ xs, Q a
  | [], s, _, _ => qs_pure ⟨rfl, by simp⟩
  | a :: xs, s, hm, h => by
    rw [List.forIn_cons]
    refine qs_bind' (hfr a ⟨⟩) (fun r => ?_) (qs_mono (h a List.mem_cons_self s hm)
      fun r s1 ⟨hs, hr, hQ⟩ _ _ => ?_)
    · cases r
      · exact fr_pure _
      · exact fr_forIn fun a b => hfr a b
    subst hr
    rw [hs]
    exact qs_mono (call_qs_forIn_id Q hfr xs s hm fun b hb => h b (List.mem_cons_of_mem _ hb))
      fun _ _ ⟨h1, h2⟩ => ⟨h1, fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hQ
        · exact h2 b hb⟩

/-! ## `resolveCaps`, `matchCapParams` -/

theorem call_qs_resolve_loop {l : Nat} {s : St} (hm : s.mute = 0) :
    ∀ (names : List String) (out : List CapInfo),
      QS (forIn names ((none : Option (Option (List CapInfo))), out) fun x (r : Option (Option (List CapInfo)) × List CapInfo) =>
        have out := r.snd
        do
        let __do_lift ← Check.lookup x
        match __do_lift with
          | some (Binding.cap c) =>
            have out := out ++ [c]
            pure (ForInStep.yield (none, out))
          | some _ => do
            Check.err "W-Cap" l
            pure (ForInStep.done (some none, out))
          | none => do
            Check.err "W-Name" l
            pure (ForInStep.done (some none, out))) s
        fun r s' => s' = s ∧ r.1 = none ∧ ∃ got, r.2 = out ++ got ∧ got.length = names.length ∧
          ∀ x c, (x, c) ∈ names.zip got → ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.cap c)
  | [], out => qs_pure ⟨rfl, rfl, [], by simp, rfl, by simp⟩
  | x :: names, out => by
    rw [List.forIn_cons]
    qs_bind0
    · fr_tac
    · intro r; cases r
      · exact fr_pure _
      · exact fr_forIn fun a b => by fr_tac
    dsimp only
    qs_bindc
    apply qs_lookup
    intro _ _
    split
    · rename_i c hc
      refine qs_pure fun _ _ => ?_
      refine qs_mono (call_qs_resolve_loop hm names (out ++ [c])) fun r s' ⟨h1, h2, got, h3, h4, h5⟩ =>
        ⟨h1, h2, c :: got, by simp [h3], by simp [h4], fun y d hyd => ?_⟩
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hyd
      rcases hyd with ⟨rfl, rfl⟩ | hyd
      · exact hc
      · exact h5 y d hyd
    · exact qs_bind (fr_err _ _) (fun _ => by fr_tac) (qs_err hm)
    · exact qs_bind (fr_err _ _) (fun _ => by fr_tac) (qs_err hm)

theorem call_qs_resolveCaps {names : List String} {l : Nat} {s : St} (hm : s.mute = 0) :
    QS (Check.resolveCaps names l) s fun r s' => s' = s ∧ ∃ got, r = some got ∧
      got.length = names.length ∧
      ∀ x c, (x, c) ∈ names.zip got → ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.cap c) := by
  unfold Check.resolveCaps
  refine qs_bind' (fr_forIn fun a b => by fr_tac) (fun _ => by fr_tac)
    (qs_mono (call_qs_resolve_loop hm names []) fun r s1 ⟨h1, h2, got, h3, h4, h5⟩ _ _ => ?_)
  dsimp only
  rw [h2]
  exact qs_pure ⟨h1, got, by simp [h3], h4, h5⟩

theorem call_qs_match_loop {l : Nat} {s : St} (hm : s.mute = 0) :
    ∀ (xs : List (CapParam × CapInfo)),
      QS (forIn xs ((none : Option Bool), ()) fun x (_ : Option Bool × Unit) =>
        match x with
        | (cp, c) =>
          if (cp.effect != c.sig.effect) = true then do
            Check.err "W-Cap" l
            pure (ForInStep.done (some false, ()))
          else pure (ForInStep.yield (none, ()))) s
        fun r s' => s' = s ∧ r.1 = none ∧ ∀ cp c, (cp, c) ∈ xs → cp.effect = c.sig.effect
  | [] => qs_pure ⟨rfl, rfl, by simp⟩
  | (cp, c) :: xs => by
    rw [List.forIn_cons]
    qs_bind0
    · fr_tac
    · intro r; cases r
      · exact fr_pure _
      · exact fr_forIn fun a b => by fr_tac
    dsimp only
    split
    · exact qs_bind (fr_err _ _) (fun _ => by fr_tac) (qs_err hm)
    · rename_i hne
      refine qs_pure fun _ _ => ?_
      refine qs_mono (call_qs_match_loop hm xs) fun r s' ⟨h1, h2, h3⟩ => ⟨h1, h2, fun cp' c' h => ?_⟩
      rcases List.mem_cons.mp h with h | h
      · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simpa using hne
      · exact h3 cp' c' h

theorem call_qs_matchCapParams {ps : List CapParam} {got : List CapInfo} {l : Nat} {s : St}
    (hm : s.mute = 0) :
    QS (Check.matchCapParams ps got l) s fun b s' => s' = s ∧ b = true ∧ ps.length = got.length ∧
      ∀ cp c, (cp, c) ∈ ps.zip got → cp.effect = c.sig.effect := by
  unfold Check.matchCapParams
  split
  · exact qs_bind (fr_err _ _) (fun _ => by fr_tac) (qs_err hm)
  rename_i hlen
  refine qs_bind' (fr_forIn fun a b => by fr_tac) (fun _ => by fr_tac)
    (qs_mono (call_qs_match_loop hm (ps.zip got)) fun r s1 ⟨h1, h2, h3⟩ _ _ => ?_)
  dsimp only
  rw [h2]
  exact qs_pure ⟨h1, rfl, by simpa using hlen, h3⟩

/-! ## `expectTy` -/

theorem call_qs_expectTy {want got : CTy} {line : Nat} {s : St} (hm : s.mute = 0) :
    QS (Check.expectTy want got line) s fun _ s' => s' = s ∧
      ((∀ t k, want ≠ .queue t k) → want.hasErr = false →
        got = .never ∨ got.hasErr = true ∨ want.same got = true) := by
  unfold Check.expectTy
  dsimp only
  refine qs_ite (fun _ => ?_) (fun h => ?_)
  · exact qs_bind (fr_answerMeets _ _) (fun _ => fr_err _ _)
      (qs_of fun hk => qs_err (by rw [hk.mute]; exact hm))
  · refine qs_pure ⟨rfl, fun hq hw => ?_⟩
    split at h
    · exact absurd rfl (hq _ _)
    simp only [hw, Bool.not_false, Bool.and_true, Bool.and_false] at h
    cases hn : got == .never <;> cases he : got.hasErr <;> cases hs : want.same got <;> simp_all

theorem call_of_noErr {t : Ty} (ht : W4.tyW4 t = true) :
    (∀ u k, CTy.of t ≠ .queue u k) ∧ (CTy.of t).hasErr = false :=
  ⟨fun u k h => by cases t <;> simp_all [W4.tyW4, W2.tyW2, CTy.of], CTy.of_hasErr t⟩

/-! ## `calleeSummary` -/

theorem call_run_instSummary (u : Check.Inst) (s : St) :
    (Check.instSummary u).run s = ((s.known.lookup u).getD {},
      if (s.mute == 0 && !s.reached.contains u) = true then { s with reached := s.reached ++ [u] } else s) := by
  unfold Check.instSummary
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
    MonadStateOf.set, pure]
  split <;> rfl

theorem call_qs_instSummary {u : Check.Inst} {s : St} :
    QS (Check.instSummary u) s fun r s' => Same s s' ∧ r = (s.known.lookup u).getD {} := by
  intro _
  rw [call_run_instSummary]
  refine ⟨?_, rfl⟩
  split
  · exact ⟨⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_append _ _⟩,
      rfl, rfl, rfl⟩
  · exact Same.refl s

/-- The callee's summary pauses through what the known one does. -/
theorem call_qs_calleePauses {fd : FnDecl} {s : St} :
    QS (Check.calleeSummary fd) s fun sm _ =>
      ∀ smk, s.known.lookup (.body fd.name) = some smk →
        sm.bounds = smk.bounds ∧ sm.pauses = smk.pauses := by
  unfold Check.calleeSummary
  refine qs_bind' (fr_instSummary _) (fun _ => by fr_tac)
    (qs_mono call_qs_instSummary fun body s1 ⟨hs1, hb⟩ _ _ => ?_)
  qs_bindc
  apply qs_prog
  intro _ _
  qs_bindc
  apply qs_get
  intro _ _
  dsimp only
  have hk : s1.known = s.known := hs1.keeps.known
  refine qs_pure fun smk hsk => ⟨?_, ?_⟩
  · simp only [hk, hsk, Option.isSome_some, ite_true]; rw [hb, hsk]; rfl
  · show body.pauses = smk.pauses
    rw [hb, hsk]; rfl

theorem call_qs_calleeSummary {fd : FnDecl} {s : St} :
    QS (Check.calleeSummary fd) s fun sm s' => Same s s' ∧
      ∀ smk, s.known.lookup (.body fd.name) = some smk → sm.bounds = smk.bounds ∧ sm.aborts = smk.aborts := by
  unfold Check.calleeSummary
  refine qs_bind' (fr_instSummary _) (fun _ => by fr_tac)
    (qs_mono call_qs_instSummary fun body s1 ⟨hs1, hb⟩ _ _ => ?_)
  qs_bindc
  apply qs_prog
  intro _ _
  qs_bindc
  apply qs_get
  intro _ _
  dsimp only
  have hk : s1.known = s.known := hs1.keeps.known
  refine qs_pure ⟨hs1, fun smk hsk => ⟨?_, ?_⟩⟩
  · simp only [hk, hsk, Option.isSome_some, ite_true]; rw [hb, hsk]; rfl
  · show body.aborts = smk.aborts
    rw [hb, hsk]; rfl

theorem call_qs_violations {l : Nat} {f : Check.Narrowing → String} {g : Check.Narrowing → Check.Blame}
    {s : St} (hm : s.mute = 0) :
    ∀ (vs : List Check.Narrowing), QS (forIn vs PUnit.unit fun need (_ : PUnit) => do
        Check.errBlamed "R-Bound" l (f need) (g need)
        pure (ForInStep.yield PUnit.unit)) s fun _ s' => s' = s ∧ vs = []
  | [] => qs_pure ⟨rfl, rfl⟩
  | v :: vs => by
    rw [List.forIn_cons]
    exact qs_bind (by fr_tac) (fun r => by cases r <;> fr_tac)
      (qs_bind (fr_errBlamed _ _ _ _) (fun _ => fr_pure _) (qs_errBlamed hm))

/-- R-FrameAlloc's call check reports or changes nothing. -/
theorem call_qs_frameAllocCall {fd : FnDecl} {f : String} {e : Check.Eff} {l : Nat} {s : St}
    (hm : s.mute = 0) : QS (Check.frameAllocCall fd f e l) s fun _ s' => s' = s := by
  unfold Check.frameAllocCall
  refine qs_ite (fun _ => ?_) (fun _ => qs_pure rfl)
  refine qs_bind fr_get (fun _ => by fr_tac) (qs_get fun _ => ?_)
  dsimp only
  exact qs_ite (fun _ => qs_errBlamed hm) (fun _ => qs_pure rfl)

theorem call_qs_supplyCheck {w : String} {ps : List CapParam} {got : List CapInfo} {bs : List Check.Bound}
    {l : Nat} {s : St} (hm : s.mute = 0) :
    QS (Check.supplyCheck w ps got bs l) s fun _ s' => s' = s ∧
      ∀ x ∈ (ps.zip got).zip bs, x.2.violations x.1.2.sig true = [] := by
  unfold Check.supplyCheck
  refine qs_bind' (fr_forIn fun a b => by fr_tac) (fun _ => by fr_tac)
    (qs_mono (call_qs_forIn_id (fun x : (CapParam × CapInfo) × Check.Bound =>
      x.2.violations x.1.2.sig true = []) (fun a b => by fr_tac) _ s hm ?_)
      fun _ s1 ⟨h1, h2⟩ _ _ => qs_pure ⟨h1, h2⟩)
  intro x _ s1 hm1
  obtain ⟨⟨p, c⟩, b⟩ := x
  dsimp only
  refine qs_bind' (fr_forIn fun a b => by fr_tac) (fun _ => by fr_tac)
    (qs_mono (call_qs_violations hm1 _) fun _ s2 ⟨h1, h2⟩ _ _ => qs_pure ⟨h1, rfl, h2⟩)

/-! ## Edges -/

theorem kindEdges_ab {k : Kind} (h : W2.kindAb k = true) : (Check.kindEdges k).a = true := by
  cases k <;> simp_all [W2.kindAb, Check.kindEdges]

theorem call_kindConforms (d c : Kind) : Check.kindConforms d c = W2.kindLe d c := by
  cases d <;> cases c <;> rfl

/-! ## The relation at an abort point -/

theorem call_corr_find_loc {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {x : String}
    (h : Corr p s f G cm bs Γ mk)
    (hf : (∃ t o, Γ.find x = some (.loc t o)) ∨ (∃ t, Γ.find x = some (.held t)) ∨
      ∃ r, Γ.find x = some (.ref r)) :
    ∃ id, (bs.find? (·.1 == x)).map (·.2) = some (.loc id) := by
  replace h : CorrN p s f G (DeadH p s f) (nuOf bs Γ) cm bs Γ mk := h
  generalize nuOf bs Γ = ν at h
  induction h with
  | nil => simp [W2.Ctx.find] at hf
  | @loc _ y id _ _ _ _ _ _ _ _ _ _ _ ih | @masked _ y id _ _ _ _ _ _ _ ih
  | @held _ y id _ _ _ _ _ _ _ _ ih | @ref _ y id _ _ _ _ _ _ _ _ _ _ ih =>
    by_cases hy : (y == x) = true
    · exact ⟨id, by simp [hy]⟩
    · simp only [Bool.not_eq_true] at hy
      simp only [List.find?_cons, hy]
      exact ih (by simpa [W2.Ctx.find, hy] using hf)
  | @cap _ _ y _ _ _ _ _ _ _ _ _ ih | @inst _ _ y _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    by_cases hy : (y == x) = true
    · simp [W2.Ctx.find, hy] at hf
    · simp only [Bool.not_eq_true] at hy
      simp only [List.find?_cons, hy]
      exact ih (by simpa [W2.Ctx.find, hy] using hf)
  | self _ _ _ ih =>
    by_cases hy : ("self" == x) = true
    · simp [W2.Ctx.find, hy] at hf
    · simp only [Bool.not_eq_true] at hy
      exact ih (by simpa [W2.Ctx.find, hy] using hf)
  | selfS _ _ _ _ ih =>
    by_cases hy : ("self" == x) = true
    · simp [W2.Ctx.find, hy] at hf
    · simp only [Bool.not_eq_true] at hy
      exact ih (by simpa [W2.Ctx.find, hy] using hf)

theorem call_corr_held {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} (h : Corr p s f G cm bs Γ mk)
    {id : Nat} (hid : id ∈ heldIds bs Γ mk)
    (hmd : Check.mustDestroy p (s.ctx.locals.getD id default).ty = true) : f.get id = true := by
  replace h : CorrN p s f G (DeadH p s f) (nuOf bs Γ) cm bs Γ mk := h
  generalize nuOf bs Γ = ν at h
  induction h with
  | nil => simp [heldIds] at hid
  | loc _ _ _ _ _ _ ih | masked _ _ _ ih | ref _ _ _ _ _ ih => simp only [heldIds] at hid; exact ih hid
  | @held _ _ id' t _ _ _ hl _ hf _ ih =>
    simp only [heldIds, List.mem_cons] at hid
    rcases hid with rfl | hid
    · obtain ⟨hlt, _⟩ := LocOK.getD hl
      rw [hlt, ← md_of p t hl.choose_spec.2.2.2] at hmd
      exact hf hmd
    · exact ih hid
  | cap _ _ _ _ ih | inst _ _ _ _ _ _ _ ih => simp only [heldIds] at hid; exact ih hid
  | self _ _ _ ih | selfS _ _ _ _ ih => simp only [heldIds] at hid; exact ih hid

end KW.Refine
