/-
Actions that only read the state and report (`Inert`): they keep `Keeps`' fields and leave the
context, the flow and the abort paths exactly as they were, whether they report or not.
-/
module

public import KW.Refine.Frame

@[expose] public section

namespace KW.Refine
open KW.Check

/-- `s'` differs from `s` only by reports and bookkeeping no rule reads back. -/
structure Same (s s' : St) : Prop where
  keeps : Keeps s s'
  ctx : s'.ctx = s.ctx
  flow : s'.flow = s.flow
  aborted : s'.aborted = s.aborted

theorem Same.refl (s : St) : Same s s := ⟨Keeps.refl s, rfl, rfl, rfl⟩

theorem Same.trans {a b c : St} (h1 : Same a b) (h2 : Same b c) : Same a c :=
  ⟨h1.keeps.trans h2.keeps, h2.ctx.trans h1.ctx, h2.flow.trans h1.flow, h2.aborted.trans h1.aborted⟩

def Inert {α} (m : M α) : Prop := ∀ s, Same s (m.run s).2

theorem Inert.fr {α} {m : M α} (h : Inert m) : Fr m := fun s => (h s).keeps

section
variable {α β : Type}

theorem inert_pure (a : α) : Inert (pure a : M α) := fun s => Same.refl s
theorem inert_bind {x : M α} {f : α → M β} (hx : Inert x) (hf : ∀ a, Inert (f a)) :
    Inert (x >>= f) := fun s => (hx s).trans (hf (x.run s).1 (x.run s).2)
theorem inert_get : Inert (get : M St) := fun s => Same.refl s
theorem inert_forIn {γ : Type} {xs : List γ} {init : β} {f : γ → β → M (ForInStep β)}
    (h : ∀ a b, Inert (f a b)) : Inert (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact inert_pure _
  | cons a xs ih =>
    simp only [List.forIn_cons]
    refine inert_bind (h a init) fun r => ?_
    cases r with
    | done b => exact inert_pure _
    | yield b => exact ih

theorem same_errBlamed (s : St) (r : String) (l : Nat) (m : String) (b : Blame) :
    Same s (if s.mute == 0 then { s with diags := s.diags ++ [⟨r, l, m, [b ++ s.under], none⟩] } else s) := by
  split
  · exact ⟨keeps_errBlamed s r l m b |> fun k => by simpa [*] using k, rfl, rfl, rfl⟩
  · exact Same.refl s

theorem inert_errBlamed (r : String) (l : Nat) (m : String) (b : Blame) :
    Inert (errBlamed r l m b) := fun s => same_errBlamed s r l m b
theorem inert_errMsg (r : String) (l : Nat) (m : String) : Inert (errMsg r l m) :=
  inert_errBlamed r l m []
theorem inert_err (r : String) (l : Nat) : Inert (err r l) := inert_errMsg r l ""
theorem inert_errLoan (l : Nat) (k : Option LoanKey) : Inert (errLoan l k) := fun s => by
  change Same s (if s.mute == 0 then
    { s with diags := s.diags ++ [{ rule := "R-Loan", line := l, blame := [s.under], loan := k }] }
    else s)
  split
  · exact ⟨keeps_errLoan s l k |> fun k => by simpa [*] using k, rfl, rfl, rfl⟩
  · exact Same.refl s

theorem same_triv {s s' : St} (h1 : s'.diags = s.diags) (h2 : s'.mute = s.mute)
    (h3 : s'.prog = s.prog) (h4 : s'.known = s.known) (h5 : s'.diverging = s.diverging)
    (h6 : s'.nextUid = s.nextUid) (h7 : s'.reached = s.reached) (h8 : s'.ctx = s.ctx)
    (h9 : s'.flow = s.flow) (h10 : s'.aborted = s.aborted) :
    Same s s' :=
  ⟨keeps_triv h1 h2 h3 h4 h5 h6 h7, h8, h9, h10⟩

end

/-- `Inert` of a `do` block, through binds, branches, loops and the `inert` atom table. -/
syntax "in_tac" : tactic
atom_register inert inert_err
atom_register inert inert_errMsg
atom_register inert inert_errBlamed
atom_register inert inert_errLoan
macro_rules
  | `(tactic| in_tac) => `(tactic| repeat (first | (with_reducible intro) | with_reducible apply inert_bind | with_reducible exact inert_pure _ | with_reducible exact inert_get | with_reducible apply inert_forIn | assumption | with_reducible atom inert | split | (dsimp only)))

macro "in_register " n:ident : command => `(atom_register inert $n)

theorem inert_prog : Inert prog := by unfold prog; in_tac
in_register inert_prog
theorem inert_getCtx : Inert getCtx := by unfold getCtx; in_tac
in_register inert_getCtx
theorem inert_getFlow : Inert getFlow := by unfold getFlow; in_tac
in_register inert_getFlow
theorem inert_owned (i) : Inert (owned i) := by unfold owned; in_tac
in_register inert_owned
theorem inert_origins (i) : Inert (origins i) := by unfold origins; in_tac
in_register inert_origins
theorem inert_reach (i) : Inert (reach i) := by unfold reach; in_tac
in_register inert_reach
theorem inert_local (i) : Inert (local_ i) := by unfold local_; in_tac
in_register inert_local
theorem inert_lookup (x) : Inert (lookup x) := by unfold lookup; in_tac
in_register inert_lookup
theorem inert_inScope : Inert inScope := by unfold inScope; in_tac
in_register inert_inScope
theorem inert_scopeCaps : Inert scopeCaps := by unfold scopeCaps; in_tac
in_register inert_scopeCaps
theorem inert_owes (l) : Inert (owes l) := by unfold owes; in_tac
in_register inert_owes
theorem inert_liveLater (l) : Inert (liveLater l) := by unfold liveLater; in_tac
in_register inert_liveLater
theorem inert_live : Inert live := by unfold live; in_tac
in_register inert_live
theorem inert_isDead (o) : Inert (isDead o) := by unfold isDead; in_tac
in_register inert_isDead
theorem inert_lossErr (r l) : Inert (lossErr r l) := by unfold lossErr; in_tac
in_register inert_lossErr
theorem inert_valueDeps (os s l) : Inert (valueDeps os s l) := by unfold valueDeps; in_tac
in_register inert_valueDeps
theorem inert_regionDeps (t os o l b) : Inert (regionDeps t os o l b) := by unfold regionDeps; in_tac
in_register inert_regionDeps
theorem inert_localDeps (i l) : Inert (localDeps i l) := by unfold localDeps; in_tac
in_register inert_localDeps
theorem inert_selfHeld (l) : Inert (selfHeld l) := by unfold selfHeld; in_tac
in_register inert_selfHeld
theorem inert_pathDiesOwed (p l) : Inert (pathDiesOwed p l) := by unfold pathDiesOwed; in_tac
in_register inert_pathDiesOwed
theorem inert_handedRegions (p b os t l) : Inert (handedRegions p b os t l) := by
  unfold handedRegions; in_tac
in_register inert_handedRegions
theorem inert_referentEnd (m st ns es l) : Inert (referentEnd m st ns es l) := by
  unfold referentEnd; in_tac
in_register inert_referentEnd
theorem inert_capUse (c l) : Inert (capUse c l) := by unfold capUse; in_tac
in_register inert_capUse
theorem inert_statesOf (u) : Inert (statesOf u) := by unfold statesOf; in_tac
in_register inert_statesOf
theorem inert_resolveCaps (n l) : Inert (resolveCaps n l) := by unfold resolveCaps; in_tac
in_register inert_resolveCaps
theorem inert_matchCapParams (ps g l) : Inert (matchCapParams ps g l) := by
  unfold matchCapParams; in_tac
in_register inert_matchCapParams
theorem inert_reportLoan (c e m l) : Inert (reportLoan c e m l) := by unfold reportLoan; in_tac
in_register inert_reportLoan
theorem inert_siteLoans (a g l) : Inert (siteLoans a g l) := by unfold siteLoans; in_tac
in_register inert_siteLoans
theorem cons_inert_get_bind {α} {f : St → Check.M α} (h : ∀ s, Same s ((f s).run s).2) :
    Inert (get >>= f) := h

theorem inert_instSummary (u) : Inert (Check.instSummary u) := by
  unfold Check.instSummary
  apply cons_inert_get_bind
  intro s
  dsimp only
  split
  · exact ⟨⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_append _ _⟩,
      rfl, rfl, rfl⟩
  · exact Same.refl s
in_register inert_instSummary
theorem inert_glueSummary (sd) : Inert (Check.glueSummary sd) := by unfold Check.glueSummary; in_tac
in_register inert_glueSummary
theorem inert_answerLoud (t) : Inert (answerLoud t) := by unfold answerLoud; in_tac
in_register inert_answerLoud
theorem inert_answerLacks (t) : Inert (answerLacks t) := by unfold answerLacks; in_tac
in_register inert_answerLacks
theorem inert_supplyCheck (w ps g b l) : Inert (supplyCheck w ps g b l) := by
  unfold supplyCheck; in_tac
in_register inert_supplyCheck
theorem inert_diverges (u) : Inert (diverges u) := by unfold diverges; in_tac
in_register inert_diverges
theorem inert_entryLoans (h a l) : Inert (entryLoans h a l) := by unfold entryLoans; in_tac
in_register inert_entryLoans

/-! ## Actions that change nothing unless they report -/

/-- A quiet run of `m` leaves the state exactly as it was. -/
def NoOp {α} (m : M α) : Prop := ∀ s, Fr m ∧ (Quiet s (m.run s).2 → (m.run s).2 = s)

section
variable {α β : Type}

theorem noop_pure (a : α) : NoOp (pure a : M α) := fun _ => ⟨fr_pure a, fun _ => rfl⟩
theorem noop_get : NoOp (get : M St) := fun _ => ⟨fr_get, fun _ => rfl⟩
theorem noop_bind {x : M α} {f : α → M β} (hx : NoOp x) (hf : ∀ a, NoOp (f a)) :
    NoOp (x >>= f) := by
  intro s
  have frx : Fr x := (hx s).1
  have frf : ∀ a, Fr (f a) := fun a => (hf a s).1
  refine ⟨fr_bind frx frf, fun hq => ?_⟩
  have k1 := frx s
  have k2 := frf (x.run s).1 (x.run s).2
  have e1 : (x.run s).2.diags = s.diags := prefix_eq_of k1.diags k2.diags hq
  have hs : (x.run s).2 = s := (hx s).2 e1
  change ((f (x.run s).1).run (x.run s).2).2 = s
  have hq' : Quiet (x.run s).2 ((f (x.run s).1).run (x.run s).2).2 := by
    show _ = _
    rw [e1]; exact hq
  rw [(hf (x.run s).1 (x.run s).2).2 hq', hs]
theorem noop_forIn {γ : Type} {xs : List γ} {init : β} {f : γ → β → M (ForInStep β)}
    (h : ∀ a b, NoOp (f a b)) : NoOp (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact noop_pure _
  | cons a xs ih =>
    simp only [List.forIn_cons]
    refine noop_bind (h a init) fun r => ?_
    cases r with
    | done b => exact noop_pure _
    | yield b => exact ih
theorem noop_errBlamed (r : String) (l : Nat) (m : String) (b : Blame) :
    NoOp (errBlamed r l m b) := by
  intro s
  refine ⟨fr_errBlamed r l m b, fun hq => ?_⟩
  have h := hq
  change (if s.mute == 0 then { s with diags := s.diags ++ [⟨r, l, m, [b ++ s.under], none⟩] } else s) = s
  change (if s.mute == 0 then { s with diags := s.diags ++ [⟨r, l, m, [b ++ s.under], none⟩] } else s).diags =
    s.diags at h
  split at h
  · simp at h
  · simp_all
theorem noop_errMsg (r : String) (l : Nat) (m : String) : NoOp (errMsg r l m) :=
  noop_errBlamed r l m []
theorem noop_err (r : String) (l : Nat) : NoOp (err r l) := noop_errMsg r l ""
theorem noop_errLoan (l : Nat) (k : Option LoanKey) : NoOp (errLoan l k) := by
  intro s
  refine ⟨fr_errLoan l k, fun hq => ?_⟩
  have h := hq
  change (if s.mute == 0 then
    { s with diags := s.diags ++ [{ rule := "R-Loan", line := l, blame := [s.under], loan := k }] }
    else s) = s
  change (if s.mute == 0 then
    { s with diags := s.diags ++ [{ rule := "R-Loan", line := l, blame := [s.under], loan := k }] }
    else s).diags = s.diags at h
  split at h
  · simp at h
  · simp_all
end

/-- A `NoOp` step a lemma gives only with a side goal; the plain ones are in the `noop` table. -/
syntax "no_atom" : tactic
/-- `NoOp` of a `do` block, through binds, branches, loops, the atom table and `no_atom`. -/
syntax "no_tac" : tactic
atom_register noop noop_err
atom_register noop noop_errMsg
atom_register noop noop_errBlamed
atom_register noop noop_errLoan
macro_rules
  | `(tactic| no_tac) => `(tactic| repeat (first | (with_reducible intro) | with_reducible apply noop_bind | with_reducible exact noop_pure _ | with_reducible exact noop_get | with_reducible apply noop_forIn | assumption | with_reducible (first | atom noop | no_atom) | split | (dsimp only)))

macro "no_register " n:ident : command => `(atom_register noop $n)

theorem noop_prog : NoOp prog := by unfold prog; no_tac
no_register noop_prog
theorem noop_getCtx : NoOp getCtx := by unfold getCtx; no_tac
no_register noop_getCtx
theorem noop_getFlow : NoOp getFlow := by unfold getFlow; no_tac
no_register noop_getFlow
theorem noop_ambientId : NoOp ambientId := by unfold ambientId; no_tac
no_register noop_ambientId
theorem noop_unitRegions : NoOp unitRegions := by unfold unitRegions; no_tac
no_register noop_unitRegions
theorem noop_owned (i) : NoOp (owned i) := by unfold owned; no_tac
no_register noop_owned
theorem noop_origins (i) : NoOp (origins i) := by unfold origins; no_tac
no_register noop_origins
theorem noop_reach (i) : NoOp (reach i) := by unfold reach; no_tac
no_register noop_reach
theorem noop_local (i) : NoOp (local_ i) := by unfold local_; no_tac
no_register noop_local
theorem noop_lookup (x) : NoOp (lookup x) := by unfold lookup; no_tac
no_register noop_lookup
theorem noop_lookupLocal (x) : NoOp (lookupLocal x) := by unfold lookupLocal; no_tac
no_register noop_lookupLocal
theorem noop_inScope : NoOp inScope := by unfold inScope; no_tac
no_register noop_inScope
theorem noop_scopeCaps : NoOp scopeCaps := by unfold scopeCaps; no_tac
no_register noop_scopeCaps
theorem noop_owes (l) : NoOp (owes l) := by unfold owes; no_tac
no_register noop_owes
theorem noop_liveLater (l) : NoOp (liveLater l) := by unfold liveLater; no_tac
no_register noop_liveLater
theorem noop_live : NoOp live := by unfold live; no_tac
no_register noop_live
theorem noop_isDead (o) : NoOp (isDead o) := by unfold isDead; no_tac
no_register noop_isDead
theorem noop_lossErr (r l) : NoOp (lossErr r l) := by unfold lossErr; no_tac
no_register noop_lossErr
theorem noop_valueDeps (os s l) : NoOp (valueDeps os s l) := by unfold valueDeps; no_tac
no_register noop_valueDeps
theorem noop_resultLoans (p r l) : NoOp (resultLoans p r l) := by unfold resultLoans; no_tac
no_register noop_resultLoans
theorem noop_regionDeps (t os o l b) : NoOp (regionDeps t os o l b) := by unfold regionDeps; no_tac
no_register noop_regionDeps
theorem noop_pathDiesOwed (p l) : NoOp (pathDiesOwed p l) := by unfold pathDiesOwed; no_tac
no_register noop_pathDiesOwed
theorem noop_handedRegions (p b os t l) : NoOp (handedRegions p b os t l) := by
  unfold handedRegions; no_tac
no_register noop_handedRegions
theorem noop_checkDeps (i l) : NoOp (checkDeps i l) := by unfold checkDeps; no_tac
no_register noop_checkDeps
theorem noop_localDeps (i l) : NoOp (localDeps i l) := by unfold localDeps; no_tac
no_register noop_localDeps
theorem noop_selfHeld (l) : NoOp (selfHeld l) := by unfold selfHeld; no_tac
no_register noop_selfHeld
theorem noop_releaseDeps (i l) : NoOp (releaseDeps i l) := by unfold releaseDeps; no_tac
no_register noop_releaseDeps
theorem noop_releaseCheck (p i t l) : NoOp (releaseCheck p i t l) := by unfold releaseCheck; no_tac
no_register noop_releaseCheck
theorem noop_capUse (c l) : NoOp (capUse c l) := by unfold capUse; no_tac
no_register noop_capUse
theorem noop_lostDep (st i) : NoOp (lostDep st i) := by unfold lostDep; no_tac
no_register noop_lostDep
theorem noop_guardBlockCheck (gi g) : NoOp (guardBlockCheck gi g) := by
  unfold guardBlockCheck; no_tac
no_register noop_guardBlockCheck
theorem noop_lostRule (o) : NoOp (lostRule o) := by unfold lostRule; no_tac
no_register noop_lostRule
/-- A probe changes nothing it does not report. -/
theorem noop_probe {α} (m : M α) (hm : Fr m) : NoOp (probe m) := fun s =>
  ⟨fr_probe m hm, fun hq => by
    change ({ s with diags := (m.run s).2.diags } : St).diags = s.diags at hq
    change ({ s with diags := (m.run s).2.diags } : St) = s
    rw [hq]⟩
macro_rules | `(tactic| no_atom) => `(tactic| (apply noop_probe; fr_tac))
theorem noop_selfConflict (sh b s l) : NoOp (selfConflict sh b s l) := by unfold selfConflict; no_tac
no_register noop_selfConflict
theorem noop_handedConflict (e h s l) : NoOp (handedConflict e h s l) := by
  unfold handedConflict; no_tac
no_register noop_handedConflict
theorem noop_reentryCheck (l) : NoOp (reentryCheck l) := by unfold reentryCheck; no_tac
no_register noop_reentryCheck
theorem noop_statesOf (u) : NoOp (statesOf u) := by unfold statesOf; no_tac
no_register noop_statesOf
theorem noop_opDeps (c o) : NoOp (opDeps c o) := by unfold opDeps; no_tac
no_register noop_opDeps
theorem noop_opDepsOf (ci r) : NoOp (opDepsOf ci r) := by unfold opDepsOf; no_tac
no_register noop_opDepsOf
theorem noop_instanceLends (p ci) : NoOp (instanceLends p ci) := by unfold instanceLends; no_tac
no_register noop_instanceLends
theorem noop_matchCapParams (ps g l) : NoOp (matchCapParams ps g l) := by
  unfold matchCapParams; no_tac
no_register noop_matchCapParams
theorem noop_reportLoan (c e m l) : NoOp (reportLoan c e m l) := by unfold reportLoan; no_tac
no_register noop_reportLoan
theorem noop_summaryLoans (a g l) : NoOp (summaryLoans a g l) := by unfold summaryLoans; no_tac
no_register noop_summaryLoans
theorem noop_diverges (u) : NoOp (diverges u) := by unfold diverges; no_tac
no_register noop_diverges
theorem noop_capForEffect (e) : NoOp (capForEffect e) := by unfold capForEffect; no_tac
no_register noop_capForEffect
theorem noop_referentEnd (m st ns es l) : NoOp (referentEnd m st ns es l) := by
  unfold referentEnd; no_tac
no_register noop_referentEnd
theorem noop_unwoundHolders (st t l) : NoOp (unwoundHolders st t l) := by
  unfold unwoundHolders; no_tac
no_register noop_unwoundHolders
theorem noop_entryLoans (h a l) : NoOp (entryLoans h a l) := by unfold entryLoans; no_tac
no_register noop_entryLoans
theorem noop_ownedOut (t o l) : NoOp (ownedOut t o l) := by unfold ownedOut; no_tac
no_register noop_ownedOut
theorem noop_mergePaths (a b : Flow) (line : Nat) : NoOp (mergePaths a b line) := by
  unfold mergePaths; no_tac
no_register noop_mergePaths

theorem noop_shapeNode (x) : NoOp (shapeNode x) := by unfold shapeNode; no_tac
no_register noop_shapeNode
theorem noop_shapeExit (t r l) : NoOp (shapeExit t r l) := by unfold shapeExit; no_tac
no_register noop_shapeExit
theorem noop_argShape (i l) : NoOp (argShape i l) := by unfold argShape; no_tac
no_register noop_argShape

/-! ## Actions that change only the crossing paths (decision 3751) -/

/-- `s` with the abort paths stopped at the `with`s they cross replaced by `X` (`St.crossing`), a
field no invariant reads. -/
def crossSt (s : St) (X : List (Int × Flow × Nat)) : St := { s with crossing := X }

/-- `m` changes nothing but the report and the crossing paths. -/
def XD {α} (m : M α) : Prop := ∀ s, ∃ D X, (m.run s).2 = { s with diags := D, crossing := X }

section
variable {α β : Type}

theorem xd_pure (a : α) : XD (pure a : M α) := fun s => ⟨s.diags, s.crossing, rfl⟩
theorem xd_get : XD (get : M St) := fun s => ⟨s.diags, s.crossing, rfl⟩
theorem xd_getCtx : XD getCtx := fun s => ⟨s.diags, s.crossing, rfl⟩
theorem xd_bind {x : M α} {f : α → M β} (hx : XD x) (hf : ∀ a, XD (f a)) : XD (x >>= f) := by
  intro s
  obtain ⟨D, X, h⟩ := hx s
  obtain ⟨D', X', h'⟩ := hf (x.run s).1 (x.run s).2
  refine ⟨D', X', ?_⟩
  change ((f (x.run s).1).run (x.run s).2).2 = _
  rw [h', h]
theorem xd_forIn {γ : Type} {xs : List γ} {init : β} {f : γ → β → M (ForInStep β)}
    (h : ∀ a b, XD (f a b)) : XD (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact xd_pure _
  | cons a xs ih =>
    simp only [List.forIn_cons]
    refine xd_bind (h a init) fun r => ?_
    cases r with
    | done b => exact xd_pure _
    | yield b => exact ih
theorem xd_modify {g : St → St}
    (h : ∀ s, g s = { s with diags := s.diags, crossing := (g s).crossing }) :
    XD (modify g : M Unit) := fun s => ⟨s.diags, (g s).crossing, h s⟩
theorem xd_probe (m : M α) : XD (probe m) := fun s => ⟨(m.run s).2.diags, s.crossing, rfl⟩

theorem inert_of_xd {m : M α} (hf : Fr m) (hx : XD m) : Inert m := fun s => by
  obtain ⟨D, X, e⟩ := hx s
  exact ⟨hf s, by rw [e], by rw [e], by rw [e]⟩

/-- A quiet step that changes only the crossing paths, then `f`: `f` from the start with some
crossing paths. -/
theorem qs_xd {m : M Unit} {f : Unit → M β} {s : St} {P : β → St → Prop} (hm : Fr m)
    (hx : XD m) (hf : ∀ a, Fr (f a)) (h : ∀ X, QS (f ()) (crossSt s X) P) :
    QS (m >>= f) s P := by
  refine qs_bind hm hf fun hq _ => ?_
  obtain ⟨D, X, e⟩ := hx s
  have hD : D = s.diags := by rw [e] at hq; exact hq
  rw [e, hD]
  exact h X

end

syntax "xd_tac" : tactic
macro_rules
  | `(tactic| xd_tac) => `(tactic| repeat (first | (with_reducible intro) | with_reducible apply xd_bind | with_reducible exact xd_pure _ | with_reducible exact xd_get | with_reducible exact xd_getCtx | with_reducible apply xd_forIn | with_reducible exact xd_probe _ | exact xd_modify fun _ => rfl | split | (dsimp only)))

theorem xd_recordCrossing (blk : Expr → M Info) (t l) : XD (recordCrossing blk t l) := by
  unfold recordCrossing; xd_tac
theorem xd_crossFinally (blk : Expr → M Info) (f u w e l) : XD (crossFinally blk f u w e l) := by
  unfold crossFinally; xd_tac
theorem inert_crossFinally (blk : Expr → M Info) (fr_blk : ∀ e, Fr (blk e)) (f u w e l) :
    Inert (crossFinally blk f u w e l) :=
  inert_of_xd (fr_crossFinally blk fr_blk f u w e l) (xd_crossFinally blk f u w e l)
theorem inert_recordCrossing (blk : Expr → M Info) (fr_blk : ∀ e, Fr (blk e)) (t l) :
    Inert (recordCrossing blk t l) :=
  inert_of_xd (fr_recordCrossing blk fr_blk t l) (xd_recordCrossing blk t l)

end KW.Refine
