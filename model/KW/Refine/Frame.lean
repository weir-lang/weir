/-
Every action of `KW.Check` only grows the report and the instances reached, and keeps the mute
depth, the program, the known summaries and the divergence list (`Fr`), by `fr_tac` over its
definition.
-/
module

public import KW.Refine.Atom
public import KW.Refine.Monad

@[expose] public section

namespace KW.Refine
open KW.Check

theorem keeps_triv {s s' : St} (h1 : s'.diags = s.diags) (h2 : s'.mute = s.mute)
    (h3 : s'.prog = s.prog) (h4 : s'.known = s.known) (h5 : s'.diverging = s.diverging)
    (h6 : s'.nextUid = s.nextUid) (h7 : s'.reached = s.reached) :
    Keeps s s' :=
  ⟨by rw [h1]; exact List.prefix_refl _, by rw [h6]; exact Nat.le_refl _, h2, h3, h4, h5,
   by rw [h7]; exact List.prefix_refl _⟩

/-- An action whose `Fr` a local hypothesis gives (join points, induction hypotheses); helpers'
lemmas are in the `fr` atom table (`fr_register`). -/
syntax "fr_atom" : tactic
syntax "fr_mod" : tactic
/-- `Fr` of a `do` block, through binds, branches, loops, the atom table and `fr_atom`. -/
syntax "fr_tac" : tactic
atom_register fr fr_err
atom_register fr fr_errMsg
atom_register fr fr_errBlamed
atom_register fr fr_errLoan
macro_rules
  | `(tactic| fr_mod) => `(tactic| (apply fr_modifyGet; intro _; exact keeps_triv rfl rfl rfl rfl rfl rfl rfl))

open Lean Meta Elab Tactic in
/-- A `do` block's `have x := v; b` heading an `Fr` goal: `b` with `x` opaque. An action, or a join
point (`have jp := fun rs => m; b`), is proved once: `b` has `fr_hjp : ∀ rs, Fr (jp rs)`, and `m`
is a goal of its own, where inlining it would copy the rest of the block into every jump (`mut_jp`
is the same step for `PS`). A `have` left in place would have `split` split what lies below it,
each time with a copy of the whole block. -/
elab "fr_have" : tactic => liftMetaTactic fun g => do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``Fr 2 do throwError "fr_have: not Fr"
  let .letE nm t v b _ := (ty.getArg! 1).headBeta.consumeMData | throwError "fr_have: no have"
  let fr := ty.appFn!
  let jump (f : Lean.Expr) : MetaM (Option Lean.Expr) := forallTelescope t fun rs cod => do
    unless (← whnfR cod).isAppOf ``StateT do return none
    mkForallFVars rs (← mkAppM ``Fr #[f.beta rs])
  let rest ← withLocalDeclD nm t fun x => do
    let body := .app fr (b.instantiate1 x)
    match ← jump x with
    | some hj => withLocalDeclD `fr_hjp hj fun h => mkForallFVars #[x, h] body
    | none => mkForallFVars #[x] body
  let h ← mkFreshExprSyntheticOpaqueMVar rest
  let some hv ← jump v | do
    g.assign (.app h v)
    return [(← h.mvarId!.intro nm).2]
  let hv ← mkFreshExprSyntheticOpaqueMVar hv
  g.assign (mkApp2 h v hv)
  let (_, g1) ← h.mvarId!.introN 2 [nm, `fr_hjp]
  return [g1, hv.mvarId!]

-- `fr_mod` unfolds at default transparency: atoms and `split` are tried first.
macro_rules
  | `(tactic| fr_tac) => `(tactic| repeat (first | fr_have | (with_reducible intro) | with_reducible apply fr_bind | with_reducible exact fr_pure _ | with_reducible exact fr_get | with_reducible apply fr_forIn | assumption | with_reducible (first | atom fr | fr_atom) | split | fr_mod | (dsimp only)))

open Lean Meta Elab Tactic in
/-- A jump, by the fact `fr_have` left of its join point, an outer one's too, or an induction
hypothesis about the goal's function. -/
elab "fr_jump" : tactic => liftMetaTactic fun g => g.withContext do
  let f := (← instantiateMVars (← g.getType)).getAppArgs.back!.consumeMData.getAppFn
  for h in (← getLCtx).decls.toList.reverse.reduceOption do
    -- The theorem being proved is in its own context: `termination_by` could not follow it here.
    if h.isImplementationDetail then continue
    if ← forallTelescope (← instantiateMVars h.type) fun _ p =>
        return p.isAppOfArity ``Fr 2 && p.appArg!.getAppFn == f then
      return ← g.apply h.toExpr
  throwError "fr_jump: no fact"
macro_rules | `(tactic| fr_atom) => `(tactic| fr_jump)

/-- Registers `fr_<name>` as an atom. -/
macro "fr_register " n:ident : command => `(atom_register fr $n)

set_option hygiene false in
/-- The checker an action runs guards with (`unwind`'s `blk`), by its hypothesis `fr_blk`. -/
macro_rules | `(tactic| fr_atom) => `(tactic| apply fr_blk)

theorem fr_prog : Fr prog := by unfold prog; fr_tac
fr_register fr_prog
theorem fr_getCtx : Fr getCtx := by unfold getCtx; fr_tac
fr_register fr_getCtx
theorem fr_modifyCtx (f) : Fr (modifyCtx f) := by unfold modifyCtx; fr_tac
fr_register fr_modifyCtx
theorem fr_getFlow : Fr getFlow := by unfold getFlow; fr_tac
fr_register fr_getFlow
theorem fr_modifyFlow (f) : Fr (modifyFlow f) := by unfold modifyFlow; fr_tac
fr_register fr_modifyFlow
theorem fr_owned (i) : Fr (owned i) := by unfold owned; fr_tac
fr_register fr_owned
theorem fr_setOwned (i b) : Fr (setOwned i b) := by unfold setOwned; fr_tac
fr_register fr_setOwned
theorem fr_origins (i) : Fr (origins i) := by unfold origins; fr_tac
fr_register fr_origins
theorem fr_reach (i) : Fr (reach i) := by unfold reach; fr_tac
fr_register fr_reach
theorem fr_local (i) : Fr (local_ i) := by unfold local_; fr_tac
fr_register fr_local
theorem fr_freshUid : Fr freshUid := fun _ =>
  ⟨List.prefix_refl _, Nat.le_succ _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩
fr_register fr_freshUid
theorem fr_movedUse (x t l) : Fr (movedUse x t l) := by unfold movedUse; fr_tac
fr_register fr_movedUse

theorem fr_withMute {α} {m : M α} (h : Fr m) : Fr (withMute m) := by
  intro s
  unfold withMute
  let s1 : St := { s with mute := s.mute + 1 }
  have k := h s1
  refine ⟨k.diags, k.uid, ?_, k.prog, k.known, k.diverging, k.reached⟩
  change (m.run s1).2.mute - 1 = s.mute
  rw [k.mute]; simp [s1]
fr_register fr_withMute

theorem fr_withLater {α} {m : M α} (names) (h : Fr m) : Fr (withLater names m) := by
  unfold withLater; fr_tac
fr_register fr_withLater

theorem fr_withUnder {α} {m : M α} (f) (h : Fr m) : Fr (withUnder f m) := by
  unfold withUnder; fr_tac
fr_register fr_withUnder

theorem fr_discard {α} {x : M α} (h : Fr x) : Fr (discard x) := h
fr_register fr_discard

theorem fr_newLocal (l o os) : Fr (newLocal l o os) := by unfold newLocal; fr_tac
fr_register fr_newLocal
theorem fr_pushScope (sc) : Fr (pushScope sc) := by unfold pushScope; fr_tac
fr_register fr_pushScope
theorem fr_popScope : Fr popScope := by unfold popScope; fr_tac
fr_register fr_popScope
theorem fr_declare (x t l) : Fr (declare x t l) := by unfold declare; fr_tac
fr_register fr_declare
theorem fr_lookup (x) : Fr (lookup x) := by unfold lookup; fr_tac
fr_register fr_lookup
theorem fr_lookupLocal (x) : Fr (lookupLocal x) := by unfold lookupLocal; fr_tac
fr_register fr_lookupLocal
theorem fr_inScope : Fr inScope := by unfold inScope; fr_tac
fr_register fr_inScope
theorem fr_scopeCaps : Fr scopeCaps := by unfold scopeCaps; fr_tac
fr_register fr_scopeCaps
theorem fr_owes (l) : Fr (owes l) := by unfold owes; fr_tac
fr_register fr_owes
theorem fr_liveLater (l) : Fr (liveLater l) := by unfold liveLater; fr_tac
fr_register fr_liveLater
theorem fr_live : Fr live := by unfold live; fr_tac
fr_register fr_live
theorem fr_isDead (o) : Fr (isDead o) := by unfold isDead; fr_tac
fr_register fr_isDead
theorem fr_lossErr (r l) : Fr (lossErr r l) := by unfold lossErr; fr_tac
fr_register fr_lossErr
theorem fr_valueDeps (os s l) : Fr (valueDeps os s l) := by unfold valueDeps; fr_tac
fr_register fr_valueDeps
theorem fr_regionDeps (t os o l b) : Fr (regionDeps t os o l b) := by unfold regionDeps; fr_tac
fr_register fr_regionDeps
theorem fr_localDeps (i l) : Fr (localDeps i l) := by unfold localDeps; fr_tac
fr_register fr_localDeps
theorem fr_checkDeps (i l) : Fr (checkDeps i l) := by unfold checkDeps; fr_tac
fr_register fr_checkDeps
theorem fr_capUse (c l) : Fr (capUse c l) := by unfold capUse; fr_tac
fr_register fr_capUse
theorem fr_answerMeets (a b) : Fr (answerMeets a b) := by unfold answerMeets; fr_tac
fr_register fr_answerMeets
theorem fr_expectTy (a b l) : Fr (expectTy a b l) := by unfold expectTy; fr_tac
fr_register fr_expectTy
theorem fr_droppedValue (t l) : Fr (droppedValue t l) := by unfold droppedValue; fr_tac
fr_register fr_droppedValue
theorem fr_mergePaths (a b l) : Fr (mergePaths a b l) := by unfold mergePaths; fr_tac
fr_register fr_mergePaths
theorem fr_mergeAborted (a b l) : Fr (mergeAborted a b l) := by unfold mergeAborted; fr_tac
fr_register fr_mergeAborted
theorem fr_referentEnd (m st ns es l) : Fr (referentEnd m st ns es l) := by unfold referentEnd; fr_tac
fr_register fr_referentEnd
theorem fr_unwoundHolders (st t l) : Fr (unwoundHolders st t l) := by unfold unwoundHolders; fr_tac
fr_register fr_unwoundHolders
theorem fr_lostDep (st i) : Fr (lostDep st i) := by unfold lostDep; fr_tac
fr_register fr_lostDep
theorem fr_guardBlockCheck (gi g) : Fr (guardBlockCheck gi g) := by unfold guardBlockCheck; fr_tac
fr_register fr_guardBlockCheck
theorem fr_lostRule (o) : Fr (lostRule o) := by unfold lostRule; fr_tac
fr_register fr_lostRule
theorem fr_probe {α} (m : M α) (fr_blk : Fr m) : Fr (probe m) := fun s =>
  ⟨(fr_blk s).diags, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩
fr_register fr_probe
theorem fr_markRun (g n) : Fr (markRun g n) := by unfold markRun; fr_tac
fr_register fr_markRun
theorem fr_heldStart {α β} (sh n) {first : M α} {rest : α → M β} (h1 : Fr first)
    (h2 : ∀ a, Fr (rest a)) : Fr (heldStart sh n first rest) := by
  unfold heldStart
  split
  · intro s
    have k1 := h1 s
    have k2 := h2 (first.run s).1 { (first.run s).2 with diags := s.diags }
    exact ⟨List.prefix_append _ _, Nat.le_trans k1.uid k2.uid, k2.mute.trans k1.mute,
      k2.prog.trans k1.prog, k2.known.trans k1.known, k2.diverging.trans k1.diverging,
      k1.reached.trans k2.reached⟩
  · exact fr_bind h1 h2
fr_register fr_heldStart
set_option hygiene false in
theorem fr_runGuard (blk : Expr → M Info) (fr_blk : ∀ e, Fr (blk e)) (g o st) :
    Fr (runGuard blk g o st) := by
  unfold runGuard; fr_tac
fr_register fr_runGuard
set_option hygiene false in
set_option maxHeartbeats 2000000 in
theorem fr_unwind (blk : Expr → M Info) (fr_blk : ∀ e, Fr (blk e)) (t) : Fr (unwind blk t) := by
  unfold unwind; fr_tac
fr_register fr_unwind
theorem fr_visit (k l) : Fr (visit k l) := by unfold visit; fr_tac
fr_register fr_visit
theorem fr_releasedOwner (i) : Fr (releasedOwner i) := by unfold releasedOwner; fr_tac
fr_register fr_releasedOwner
theorem fr_unwindRelease (p t st l) : Fr (unwindRelease p t st l) := by unfold unwindRelease; fr_tac
fr_register fr_unwindRelease
set_option hygiene false in
theorem fr_recordCrossing (blk : Expr → M Info) (fr_blk : ∀ e, Fr (blk e)) (t l) :
    Fr (recordCrossing blk t l) := by
  unfold recordCrossing; fr_tac
fr_register fr_recordCrossing
set_option hygiene false in
theorem fr_edgeCheck (blk : Expr → M Info) (fr_blk : ∀ e, Fr (blk e)) (a s l) :
    Fr (edgeCheck blk a s l) := by
  unfold edgeCheck; fr_tac
fr_register fr_edgeCheck
theorem fr_selfConflict (sh b s l) : Fr (selfConflict sh b s l) := by unfold selfConflict; fr_tac
fr_register fr_selfConflict
theorem fr_reentryCheck (l) : Fr (reentryCheck l) := by unfold reentryCheck; fr_tac
fr_register fr_reentryCheck
theorem fr_replacedNode (v) : Fr (replacedNode v) := by unfold replacedNode; fr_tac
fr_register fr_replacedNode
theorem fr_noteShapeWrite (ts) : Fr (noteShapeWrite ts) := by unfold noteShapeWrite; fr_tac
fr_register fr_noteShapeWrite
theorem fr_retireVariants (ts) : Fr (retireVariants ts) := by unfold retireVariants; fr_tac
fr_register fr_retireVariants
theorem fr_freesEnter (fs l) : Fr (freesEnter fs l) := by unfold freesEnter; fr_tac
fr_register fr_freesEnter
set_option hygiene false in
set_option maxHeartbeats 2000000 in
theorem fr_pointCheck (blk : Expr → M Info) (fr_blk : ∀ e, Fr (blk e)) (h s l) :
    Fr (pointCheck blk h s l) := by
  unfold pointCheck; fr_tac
fr_register fr_pointCheck
theorem fr_handedConflict (e h s l) : Fr (handedConflict e h s l) := by
  unfold handedConflict; fr_tac
fr_register fr_handedConflict
theorem fr_reportLoan (c e m l) : Fr (reportLoan c e m l) := by unfold reportLoan; fr_tac
fr_register fr_reportLoan
theorem fr_keepEntered (h) : Fr (keepEntered h) := by unfold keepEntered; fr_tac
fr_register fr_keepEntered
theorem fr_entryLoans (h a l) : Fr (entryLoans h a l) := by unfold entryLoans; fr_tac
fr_register fr_entryLoans
theorem fr_entryCheck (h a l) : Fr (entryCheck h a l) := by unfold entryCheck; fr_tac
fr_register fr_entryCheck
set_option hygiene false in
theorem fr_crossFinally (blk : Expr → M Info) (fr_blk : ∀ e, Fr (blk e)) (f u w e l) :
    Fr (crossFinally blk f u w e l) := by
  unfold crossFinally; fr_tac
fr_register fr_crossFinally
theorem fr_lendCheck (w l) : Fr (lendCheck w l) := by
  unfold lendCheck
  refine fr_bind fr_getCtx fun c => ?_
  dsimp only
  split
  · exact fr_bind (fr_selfConflict _ _ _ _) fun _ => fr_bind fr_scopeCaps fun _ => fr_entryCheck _ _ _
  · exact fr_bind fr_scopeCaps fun _ => fr_entryCheck _ _ _
fr_register fr_lendCheck
theorem fr_hold (t os l) : Fr (hold t os l) := by unfold hold; fr_tac
fr_register fr_hold
theorem fr_release (m) : Fr (release m) := by unfold release; fr_tac
fr_register fr_release
theorem fr_selfFieldsHere (l fs) : Fr (selfFieldsHere l fs) := by
  induction fs with
  | nil => rw [selfFieldsHere]; fr_tac
  | cons _ _ ih => rw [selfFieldsHere]; fr_tac
fr_register fr_selfFieldsHere
theorem fr_selfHeld (l) : Fr (selfHeld l) := by unfold selfHeld; fr_tac
fr_register fr_selfHeld
set_option maxHeartbeats 2000000 in
theorem fr_placeTy (q l) : Fr (placeTy q l) := by
  induction q with
  | deref r ih => rw [placeTy]; fr_tac
  | field r f ih => rw [placeTy]; fr_tac
  | _ => rw [placeTy]; fr_tac <;> (exfalso; injections)
fr_register fr_placeTy
theorem fr_placeDeclTy (q) : Fr (placeDeclTy q) := by
  induction q with
  | deref r ih => rw [placeDeclTy]; fr_tac
  | field r f ih => rw [placeDeclTy]; fr_tac
  | _ => rw [placeDeclTy]; fr_tac
fr_register fr_placeDeclTy
theorem fr_placeShared (q) : Fr (placeShared q) := by
  induction q with
  | deref r ih => rw [placeShared]; fr_tac
  | field r f ih => rw [placeShared]; fr_tac
  | _ => rw [placeShared]; fr_tac
fr_register fr_placeShared
theorem fr_placeK (q) : Fr (placeK q) := by
  induction q with
  | deref r ih => rw [placeK]; fr_tac
  | field r f ih => rw [placeK]; fr_tac
  | gen pa g ih => rw [placeK]; fr_tac
  | _ => rw [placeK]; fr_tac
fr_register fr_placeK
theorem fr_handleFrozen (p q) : Fr (handleFrozen p q) := by unfold handleFrozen; fr_tac
fr_register fr_handleFrozen
theorem fr_handleCrossed (p q) : Fr (handleCrossed p q) := by unfold handleCrossed; fr_tac
fr_register fr_handleCrossed
theorem fr_derefFrozen (r) : Fr (derefFrozen r) := by unfold derefFrozen; fr_tac
fr_register fr_derefFrozen
theorem fr_sharedWrite (q l) : Fr (sharedWrite q l) := by unfold sharedWrite; fr_tac
fr_register fr_sharedWrite
theorem fr_soleSlotHolder (p q) : Fr (soleSlotHolder p q) := by unfold soleSlotHolder; fr_tac
fr_register fr_soleSlotHolder
theorem fr_slotPointedAt (p q) : Fr (slotPointedAt p q) := by unfold slotPointedAt; fr_tac
fr_register fr_slotPointedAt
theorem fr_dropEnded (s) : Fr (dropEnded s) := by unfold dropEnded; fr_tac
fr_register fr_dropEnded
theorem fr_frozenCopy (q t l) : Fr (frozenCopy q t l) := by unfold frozenCopy; fr_tac
fr_register fr_frozenCopy
theorem fr_nodeCopy (t l) : Fr (nodeCopy t l) := by unfold nodeCopy; fr_tac
fr_register fr_nodeCopy
theorem fr_ownedValue (x l) : Fr (ownedValue x l) := by unfold ownedValue; fr_tac
fr_register fr_ownedValue
theorem fr_ownedLocal (x l) : Fr (ownedLocal x l) := by unfold ownedLocal; fr_tac
fr_register fr_ownedLocal
theorem fr_releaseDeps (i l) : Fr (releaseDeps i l) := by unfold releaseDeps; fr_tac
fr_register fr_releaseDeps
theorem fr_releaseCheck (p i t l) : Fr (releaseCheck p i t l) := by unfold releaseCheck; fr_tac
fr_register fr_releaseCheck
theorem fr_checkVar (x l) : Fr (checkVar x l) := by unfold checkVar; fr_tac
fr_register fr_checkVar
theorem fr_placeOrigins (q) : Fr (placeOrigins q) := by unfold placeOrigins; fr_tac
fr_register fr_placeOrigins
theorem fr_storedIn (r t) : Fr (storedIn r t) := by unfold storedIn; fr_tac
fr_register fr_storedIn
theorem fr_storageCells (q) : Fr (storageCells q) := by
  induction q with
  | deref r ih => rw [storageCells]; fr_tac
  | field r f ih => rw [storageCells]; fr_tac
  | gen pa g ih => rw [storageCells]; fr_tac
  | _ => rw [storageCells] <;> first | (intro _ h; cases h; done) | (intro _ _ h; cases h; done) | fr_tac
fr_register fr_storageCells
theorem fr_borrowsNode (q) : Fr (borrowsNode q) := by
  induction q with
  | deref r ih => rw [borrowsNode]; fr_tac
  | field r f ih => rw [borrowsNode]; fr_tac
  | gen pa g ih => rw [borrowsNode]; fr_tac
  | _ => rw [borrowsNode] <;> first | (intro _ h; cases h; done) | (intro _ _ h; cases h; done) | fr_tac
fr_register fr_borrowsNode
theorem fr_storedInAll (t) (rs : List String) : Fr (storedInAll t rs) := by
  induction rs with
  | nil => rw [storedInAll]; fr_tac
  | cons r rs ih => rw [storedInAll]; fr_tac
fr_register fr_storedInAll
theorem fr_cellTarget (q) : Fr (cellTarget q) := by
  induction q with
  | deref r ih => rw [cellTarget]; fr_tac
  | field r f ih => rw [cellTarget]; fr_tac
  | _ => rw [cellTarget] <;> first | (intro _ h; cases h; done) | (intro _ _ h; cases h; done) | fr_tac
fr_register fr_cellTarget
theorem fr_regionOwnStore (r i t os l) : Fr (regionOwnStore r i t os l) := by
  unfold regionOwnStore; fr_tac
fr_register fr_regionOwnStore
theorem fr_valueRead (q os) : Fr (valueRead q os) := by unfold valueRead; fr_tac
fr_register fr_valueRead
theorem fr_readOrigins (q) : Fr (readOrigins q) := by unfold readOrigins; fr_tac
fr_register fr_readOrigins
theorem fr_ownCheck (o l) : Fr (ownCheck o l) := by unfold ownCheck; fr_tac
fr_register fr_ownCheck
theorem fr_ownedOut (t o l) : Fr (ownedOut t o l) := by unfold ownedOut; fr_tac
fr_register fr_ownedOut
theorem fr_consumeCont (k l) : Fr (consumeCont k l) := by unfold consumeCont; fr_tac
fr_register fr_consumeCont
theorem fr_shapeNode (x) : Fr (shapeNode x) := by unfold shapeNode; fr_tac
fr_register fr_shapeNode
theorem fr_placeStorage (q) : Fr (placeStorage q) := by unfold placeStorage; fr_tac
fr_register fr_placeStorage
theorem fr_variantStorage (s) : Fr (variantStorage s) := by unfold variantStorage; fr_tac
fr_register fr_variantStorage
theorem fr_variantNode (s) : Fr (variantNode s) := by unfold variantNode; fr_tac
fr_register fr_variantNode
theorem fr_sharedNode : Fr sharedNode := by unfold sharedNode; fr_tac
fr_register fr_sharedNode
theorem fr_shapeOf (ss b) : Fr (shapeOf ss b) := by unfold shapeOf; fr_tac
fr_register fr_shapeOf
theorem fr_retireVariantsBut (ts k a) : Fr (retireVariantsBut ts k a) := by
  unfold retireVariantsBut; fr_tac
fr_register fr_retireVariantsBut
theorem fr_retireVariantsBy (ts k w q) : Fr (retireVariantsBy ts k w q) := by
  unfold retireVariantsBy; fr_tac
fr_register fr_retireVariantsBy
theorem fr_placeWriter (r) : Fr (placeWriter r) := by unfold placeWriter; fr_tac
fr_register fr_placeWriter
theorem fr_renewLoan (l n) : Fr (renewLoan l n) := by unfold renewLoan; fr_tac
fr_register fr_renewLoan
theorem fr_loseRoutes (w) : Fr (loseRoutes w) := by unfold loseRoutes; fr_tac
fr_register fr_loseRoutes
theorem fr_endLoans (lp k n) : Fr (endLoans lp k n) := by unfold endLoans; fr_tac
fr_register fr_endLoans
theorem fr_gainOrigins (p h w k l) : Fr (gainOrigins p h w k l) := by
  unfold gainOrigins; fr_tac
fr_register fr_gainOrigins
theorem fr_regionStore (r t os f l) : Fr (regionStore r t os f l) := by unfold regionStore; fr_tac
fr_register fr_regionStore
theorem fr_gainAll (p g w l) : Fr (gainAll p g w l) := by unfold gainAll; fr_tac
fr_register fr_gainAll
theorem fr_literalApart (p i l) : Fr (literalApart p i l) := by unfold literalApart; fr_tac
fr_register fr_literalApart
theorem fr_sharedEndsExclusive (lp l n) : Fr (sharedEndsExclusive lp l n) := by
  unfold sharedEndsExclusive; fr_tac
fr_register fr_sharedEndsExclusive
theorem fr_writerEndsLoansAs (e w k n) : Fr (writerEndsLoansAs e w k n) := by
  unfold writerEndsLoansAs; fr_tac
fr_register fr_writerEndsLoansAs
theorem fr_heldMutEndsLoans (lp k s n) : Fr (heldMutEndsLoans lp k s n) := by
  unfold heldMutEndsLoans; fr_tac
fr_register fr_heldMutEndsLoans
theorem fr_heldMutStep (lp k l e n) : Fr (heldMutStep lp k l e n) := by
  unfold heldMutStep; fr_tac
fr_register fr_heldMutStep
theorem fr_movedEndsReborrows (os r n) : Fr (movedEndsReborrows os r n) := by
  unfold movedEndsReborrows; fr_tac
fr_register fr_movedEndsReborrows
theorem fr_receivedEndsReborrows (p t os n) : Fr (receivedEndsReborrows p t os n) := by
  unfold receivedEndsReborrows; fr_tac
fr_register fr_receivedEndsReborrows
theorem fr_useEndsReborrows (p t q os n) : Fr (useEndsReborrows p t q os n) := by
  unfold useEndsReborrows; fr_tac
fr_register fr_useEndsReborrows
theorem fr_noteRoute (p l lp) : Fr (noteRoute p l lp) := by unfold noteRoute; fr_tac
fr_register fr_noteRoute
theorem fr_noteResultRoute (p l ss st) : Fr (noteResultRoute p l ss st) := by
  unfold noteResultRoute; fr_tac
fr_register fr_noteResultRoute
theorem fr_noteScrut (p x) : Fr (noteScrut p x) := by unfold noteScrut; fr_tac
fr_register fr_noteScrut
theorem fr_noteParts (p v ids) : Fr (noteParts p v ids) := by unfold noteParts; fr_tac
fr_register fr_noteParts
theorem fr_takeLoan (q e l r b ps) : Fr (takeLoan q e l r b ps) := by unfold takeLoan; fr_tac
fr_register fr_takeLoan

theorem fr_holderCopy (q r l) : Fr (holderCopy q r l) := by unfold holderCopy; fr_tac
fr_register fr_holderCopy
theorem fr_takeReservedArg : Fr takeReservedArg := by unfold takeReservedArg; fr_tac
fr_register fr_takeReservedArg
theorem fr_copyReborrow (p q f i l) : Fr (copyReborrow p q f i l) := by
  unfold copyReborrow; fr_tac
fr_register fr_copyReborrow
theorem fr_behindLoan (q o l) : Fr (behindLoan q o l) := by unfold behindLoan; fr_tac
fr_register fr_behindLoan

theorem fr_resultLoan (t os l) : Fr (resultLoan t os l) := by unfold resultLoan; fr_tac
fr_register fr_resultLoan
theorem fr_addOrigin (h n) : Fr (addOrigin h n) := by unfold addOrigin; fr_tac
fr_register fr_addOrigin
theorem fr_receiving (h x t) : Fr (receiving h x t) := by unfold receiving; fr_tac
fr_register fr_receiving
/-- By the fuel; the induction hypothesis is `fr_atom`'s (`fr_hjp`). -/
theorem fr_receiveUnder (h x) : ∀ n hd k held path, Fr (receiveUnder h x n hd k held path)
  | 0, _, _, _, _ => by rw [receiveUnder]; fr_tac
  | n + 1, _, _, _, _ => by
    have fr_hjp := fr_receiveUnder h x n
    rw [receiveUnder]; fr_tac
fr_register fr_receiveUnder
theorem fr_receiveBelow (h x t held) : Fr (receiveBelow h x t held) := by
  unfold receiveBelow; fr_tac
fr_register fr_receiveBelow
theorem fr_clauseReceive (p x t fr lv r) : Fr (clauseReceive p x t fr lv r) := by
  unfold clauseReceive; fr_tac
fr_register fr_clauseReceive
theorem fr_receiveSelf (p fs) : Fr (receiveSelf p fs) := by unfold receiveSelf; fr_tac
fr_register fr_receiveSelf
theorem fr_writeEndsLoans (q n) : Fr (writeEndsLoans q n) := by unfold writeEndsLoans; fr_tac
fr_register fr_writeEndsLoans
theorem fr_takeSelfField (f t l) : Fr (takeSelfField f t l) := by unfold takeSelfField; fr_tac
fr_register fr_takeSelfField
theorem fr_storeEndsLoans (q i n) : Fr (storeEndsLoans q i n) := by
  unfold storeEndsLoans; fr_tac
fr_register fr_storeEndsLoans
theorem fr_storeOrigins (q r t os l) : Fr (storeOrigins q r t os l) := by
  unfold storeOrigins; fr_tac
fr_register fr_storeOrigins
theorem fr_nonUnique (q f) : Fr (nonUnique q f) := by unfold nonUnique; fr_tac
fr_register fr_nonUnique
theorem fr_shapeExit (t r l) : Fr (shapeExit t r l) := by unfold shapeExit; fr_tac
fr_register fr_shapeExit
theorem fr_argShape (i l) : Fr (argShape i l) := by unfold argShape; fr_tac
fr_register fr_argShape
theorem fr_shapeNodes : Fr shapeNodes := by unfold shapeNodes; fr_tac
fr_register fr_shapeNodes
theorem fr_shapeNodesFor (x) : Fr (shapeNodesFor x) := by unfold shapeNodesFor; fr_tac
fr_register fr_shapeNodesFor
theorem fr_handedValue (t os a l) : Fr (handedValue t os a l) := by unfold handedValue; fr_tac
fr_register fr_handedValue
theorem fr_addHanded (f) : Fr (addHanded f) := by unfold addHanded; fr_tac
fr_register fr_addHanded
theorem fr_statesOf (u) : Fr (statesOf u) := by unfold statesOf; fr_tac
fr_register fr_statesOf
theorem fr_opDeps (c o) : Fr (opDeps c o) := by unfold opDeps; fr_tac
fr_register fr_opDeps
theorem fr_undeclaredWrites (h) : Fr (undeclaredWrites h) := by unfold undeclaredWrites; fr_tac
fr_register fr_undeclaredWrites
theorem fr_cellBorrows (h) : Fr (cellBorrows h) := by unfold cellBorrows; fr_tac
fr_register fr_cellBorrows
theorem fr_endScope : Fr endScope := by unfold endScope; fr_tac
fr_register fr_endScope
theorem fr_resolveCaps (n l) : Fr (resolveCaps n l) := by unfold resolveCaps; fr_tac
fr_register fr_resolveCaps
theorem fr_matchCapParams (ps g l) : Fr (matchCapParams ps g l) := by unfold matchCapParams; fr_tac
fr_register fr_matchCapParams
theorem fr_summaryLoans (a g l) : Fr (summaryLoans a g l) := by unfold summaryLoans; fr_tac
fr_register fr_summaryLoans
theorem fr_siteLoans (a g l) : Fr (siteLoans a g l) := by unfold siteLoans; fr_tac
fr_register fr_siteLoans
theorem fr_paramPath (q) : Fr (paramPath q) := by
  induction q with
  | field r f ih => cases r <;> simp only [paramPath] <;> fr_tac
  | deref r ih => cases r <;> simp only [paramPath] <;> fr_tac
  | _ => simp only [paramPath]; fr_tac
fr_register fr_paramPath
theorem fr_noteWrite (q f) : Fr (noteWrite q f) := by unfold noteWrite; fr_tac
fr_register fr_noteWrite
theorem fr_noteReachesAll (r) : Fr (noteReachesAll r) := by unfold noteReachesAll; fr_tac
fr_register fr_noteReachesAll
theorem fr_noteLent (q f) : Fr (noteLent q f) := by unfold noteLent; fr_tac
fr_register fr_noteLent
theorem fr_noteHanded (a t os f) : Fr (noteHanded a t os f) := by unfold noteHanded; fr_tac
fr_register fr_noteHanded
theorem fr_takeFooted : Fr takeFooted := by unfold takeFooted; fr_tac
fr_register fr_takeFooted
theorem fr_takeFooting : Fr takeFooting := by unfold takeFooting; fr_tac
fr_register fr_takeFooting
theorem fr_markFooted (f a) : Fr (markFooted f a) := by unfold markFooted; fr_tac
fr_register fr_markFooted
theorem fr_noteMutRead (q a i) : Fr (noteMutRead q a i) := by unfold noteMutRead; fr_tac
fr_register fr_noteMutRead
theorem fr_lentAt (a t os) : Fr (lentAt a t os) := by unfold lentAt; fr_tac
fr_register fr_lentAt
theorem fr_writeBack (ts hs oss ls hd ex l g) : Fr (writeBack ts hs oss ls hd ex l g) := by
  unfold writeBack; fr_tac
fr_register fr_writeBack
theorem fr_unseenStore (ts hs oss ls st l) : Fr (unseenStore ts hs oss ls st l) := by
  unfold unseenStore; fr_tac
fr_register fr_unseenStore
theorem fr_handedBy (oss) : Fr (handedBy oss) := by unfold handedBy; fr_tac
fr_register fr_handedBy
theorem fr_operandTarget (a t os) : Fr (operandTarget a t os) := by unfold operandTarget; fr_tac
fr_register fr_operandTarget
theorem fr_writeBehind (t k n) : Fr (writeBehind t k n) := by unfold writeBehind; fr_tac
fr_register fr_writeBehind
theorem fr_activateOperands (as ts fs oss n) : Fr (activateOperands as ts fs oss n) := by
  unfold activateOperands; fr_tac
fr_register fr_activateOperands
theorem fr_writerEndsLoans (o w k n) : Fr (writerEndsLoans o w k n) := by
  unfold writerEndsLoans; fr_tac
fr_register fr_writerEndsLoans
theorem fr_instanceEndsLoans (n k l) : Fr (instanceEndsLoans n k l) := by
  unfold instanceEndsLoans; fr_tac
fr_register fr_instanceEndsLoans
theorem fr_entryEnds (p h) {a : M (List (List Nat))} (fr_a : Fr a) (l) : Fr (entryEnds p h a l) := by
  unfold entryEnds; fr_tac
fr_register fr_entryEnds
theorem fr_exitEnds (p w n l) : Fr (exitEnds p w n l) := by unfold exitEnds; fr_tac
fr_register fr_exitEnds
theorem fr_heldAfter (p m os) : Fr (heldAfter p m os) := by unfold heldAfter; fr_tac
fr_register fr_heldAfter
theorem fr_destroyEnds (p t) {os : M (List Nat)} (fr_os : Fr os) (l) : Fr (destroyEnds p t os l) := by
  unfold destroyEnds; fr_tac
fr_register fr_destroyEnds
theorem fr_ownWriter (a) : Fr (ownWriter a) := by unfold ownWriter; fr_tac
fr_register fr_ownWriter
theorem fr_handingCheck (as ts oss h fs ks l) : Fr (handingCheck as ts oss h fs ks l) := by
  unfold handingCheck; fr_tac
fr_register fr_handingCheck
theorem fr_mutOperands (as ts pts es oss h fs ks c l g) :
    Fr (mutOperands as ts pts es oss h fs ks c l g) := by
  unfold mutOperands; fr_tac
fr_register fr_mutOperands
theorem fr_storedThrough (i o ex l) : Fr (storedThrough i o ex l) := by
  unfold storedThrough; fr_tac
fr_register fr_storedThrough
theorem fr_capsThrough (p) : Fr (capsThrough p) := by
  unfold capsThrough; fr_tac
fr_register fr_capsThrough
theorem fr_noteWithin (p o ps) : Fr (noteWithin p o ps) := by unfold noteWithin; fr_tac
fr_register fr_noteWithin
theorem fr_takeWithin (p) : Fr (takeWithin p) := by unfold takeWithin; fr_tac
fr_register fr_takeWithin
theorem fr_noteInstance (p u w) : Fr (noteInstance p u w) := by unfold noteInstance; fr_tac
fr_register fr_noteInstance
theorem fr_opDepsOf (ci r) : Fr (opDepsOf ci r) := by unfold opDepsOf; fr_tac
fr_register fr_opDepsOf
theorem fr_instanceLends (p ci) : Fr (instanceLends p ci) := by unfold instanceLends; fr_tac
fr_register fr_instanceLends
theorem fr_storeIntoLent (cs ts oss l) : Fr (storeIntoLent cs ts oss l) := by
  unfold storeIntoLent; fr_tac
fr_register fr_storeIntoLent
theorem fr_scopeEndEscape (b x l i n) : Fr (scopeEndEscape b x l i n) := by
  unfold scopeEndEscape; fr_tac
fr_register fr_scopeEndEscape
theorem fr_pointeeReferent (x t l r) : Fr (pointeeReferent x t l r) := by
  unfold pointeeReferent; fr_tac
fr_register fr_pointeeReferent
theorem fr_receiveParam (p x t l r) : Fr (receiveParam p x t l r) := by
  unfold receiveParam; fr_tac
fr_register fr_receiveParam
theorem fr_markLent (p f ps) : Fr (markLent p f ps) := by unfold markLent; fr_tac
fr_register fr_markLent
theorem fr_callFooting (p as) : Fr (callFooting p as) := by unfold callFooting; fr_tac
fr_register fr_callFooting
theorem fr_opsFooting (p as) : Fr (opsFooting p as) := by unfold opsFooting; fr_tac
fr_register fr_opsFooting
theorem fr_endArgs (as) : Fr (endArgs as) := by unfold endArgs; fr_tac
fr_register fr_endArgs
theorem fr_opsChecked (as oss) : Fr (opsChecked as oss) := by unfold opsChecked; fr_tac
fr_register fr_opsChecked
theorem fr_valueOperands (p fd oss) : Fr (valueOperands p fd oss) := by
  unfold valueOperands; fr_tac
fr_register fr_valueOperands
theorem fr_callOperands (p f as ts pts es oss got l) :
    Fr (callOperands p f as ts pts es oss got l) := by
  unfold callOperands; fr_tac
fr_register fr_callOperands
theorem fr_callStores (p r b l) : Fr (callStores p r b l) := by unfold callStores; fr_tac
fr_register fr_callStores
theorem fr_withOperands (p as ts fts oss inst w l) : Fr (withOperands p as ts fts oss inst w l) := by
  unfold withOperands; fr_tac
fr_register fr_withOperands
theorem fr_performOperands (p as ts pts oss ci r l) : Fr (performOperands p as ts pts oss ci r l) := by
  unfold performOperands; fr_tac
fr_register fr_performOperands
theorem fr_performDeps (p ci op od r ts hs oss ls l) : Fr (performDeps p ci op od r ts hs oss ls l) := by
  unfold performDeps; fr_tac
fr_register fr_performDeps
theorem fr_loanResult (b t os l) : Fr (loanResult b t os l) := by unfold loanResult; fr_tac
fr_register fr_loanResult
theorem fr_keptOperands (p as ts oss t os l) : Fr (keptOperands p as ts oss t os l) := by
  unfold keptOperands; fr_tac
fr_register fr_keptOperands

theorem fr_get_bind {α} {f : St → M α} (h : ∀ s, Keeps s ((f s).run s).2) : Fr (get >>= f) := h

theorem fr_instSummary (u) : Fr (instSummary u) := by
  unfold instSummary
  apply fr_get_bind
  intro s
  dsimp only
  split
  · exact ⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_append _ _⟩
  · exact keeps_triv rfl rfl rfl rfl rfl rfl rfl
fr_register fr_instSummary

theorem fr_calleeSummary (fd) : Fr (calleeSummary fd) := by unfold calleeSummary; fr_tac
fr_register fr_calleeSummary
theorem fr_supplyCheck (w ps g b l) : Fr (supplyCheck w ps g b l) := by unfold supplyCheck; fr_tac
fr_register fr_supplyCheck
theorem fr_diverges (u) : Fr (diverges u) := by unfold diverges; fr_tac
fr_register fr_diverges
theorem fr_frameAllocCall (fd f e l) : Fr (frameAllocCall fd f e l) := by
  unfold frameAllocCall; fr_tac
fr_register fr_frameAllocCall
theorem fr_handlerSummary (h) : Fr (handlerSummary h) := by unfold handlerSummary; fr_tac
fr_register fr_handlerSummary
theorem fr_glueSummary (h) : Fr (glueSummary h) := by unfold glueSummary; fr_tac
fr_register fr_glueSummary
theorem fr_glueInstance (sd g l) : Fr (glueInstance sd g l) := by unfold glueInstance; fr_tac
fr_register fr_glueInstance
theorem fr_capForEffect (e) : Fr (capForEffect e) := by unfold capForEffect; fr_tac
fr_register fr_capForEffect
theorem fr_dropsCaps (tp w l) : Fr (dropsCaps tp w l) := by unfold dropsCaps; fr_tac
fr_register fr_dropsCaps
theorem fr_destroyParam (p t c s l) : Fr (destroyParam p t c s l) := by
  unfold destroyParam; fr_tac
fr_register fr_destroyParam
theorem fr_noteParam (p t) : Fr (noteParam p t) := by unfold noteParam; fr_tac
fr_register fr_noteParam
theorem fr_unitDestroys (p) : Fr (unitDestroys p) := by unfold unitDestroys; fr_tac
fr_register fr_unitDestroys
set_option maxHeartbeats 2000000 in
theorem fr_targDrops (tp a s d l) : Fr (targDrops tp a s d l) := by unfold targDrops; fr_tac
fr_register fr_targDrops
set_option maxHeartbeats 2000000 in
theorem fr_callInst (p fd t g) : Fr (callInst p fd t g) := by unfold callInst; fr_tac
fr_register fr_callInst
theorem fr_storageReach (o) : Fr (storageReach o) := by unfold storageReach; fr_tac
fr_register fr_storageReach
theorem fr_callResultOrigins (p fd xs ps oss r) : Fr (callResultOrigins p fd xs ps oss r) := by
  unfold callResultOrigins; fr_tac
fr_register fr_callResultOrigins
theorem fr_callOwners (p r ts) : Fr (callOwners p r ts) := by unfold callOwners; fr_tac
fr_register fr_callOwners
theorem fr_ambientId : Fr ambientId := by unfold ambientId; fr_tac
fr_register fr_ambientId
theorem fr_unitRegions : Fr unitRegions := by unfold unitRegions; fr_tac
fr_register fr_unitRegions
theorem fr_regionId (r) : Fr (regionId r) := by unfold regionId; fr_tac
fr_register fr_regionId
theorem fr_writtenTy (t l) : Fr (writtenTy t l) := by unfold writtenTy; fr_tac
fr_register fr_writtenTy
theorem fr_letAnn (p w g il l) : Fr (letAnn p w g il l) := by unfold letAnn; fr_tac
fr_register fr_letAnn
theorem fr_freshRegion (x) : Fr (freshRegion x) := by unfold freshRegion; fr_tac
fr_register fr_freshRegion
theorem fr_brandOwner (p x t) : Fr (brandOwner p x t) := by unfold brandOwner; fr_tac
fr_register fr_brandOwner
theorem fr_liveOwner (o l) : Fr (liveOwner o l) := by unfold liveOwner; fr_tac
fr_register fr_liveOwner
theorem fr_backingsOf (os) : Fr (backingsOf os) := by unfold backingsOf; fr_tac
fr_register fr_backingsOf
theorem fr_enterBackings (os a l) : Fr (enterBackings os a l) := by unfold enterBackings; fr_tac
fr_register fr_enterBackings
theorem fr_releaseValue (t os w u a l) : Fr (releaseValue t os w u a l) := by
  unfold releaseValue; fr_tac
fr_register fr_releaseValue
theorem fr_letRegionEnd (p i b t l e) : Fr (letRegionEnd p i b t l e) := by unfold letRegionEnd; fr_tac
fr_register fr_letRegionEnd
theorem fr_stmtRelease (p t os l) : Fr (stmtRelease p t os l) := by unfold stmtRelease; fr_tac
fr_register fr_stmtRelease
theorem fr_ownerRegionEscape (p ps ts) : Fr (ownerRegionEscape p ps ts) := by
  unfold ownerRegionEscape; fr_tac
fr_register fr_ownerRegionEscape
theorem fr_resultLoans (p r l) : Fr (resultLoans p r l) := by unfold resultLoans; fr_tac
fr_register fr_resultLoans
theorem fr_paramRelease (p ps l) : Fr (paramRelease p ps l) := by unfold paramRelease; fr_tac
fr_register fr_paramRelease
theorem fr_clauseExit (p ps t l) : Fr (clauseExit p ps t l) := by unfold clauseExit; fr_tac
fr_register fr_clauseExit
theorem fr_asgRelease (p o t q w l) : Fr (asgRelease p o t q w l) := by unfold asgRelease; fr_tac
fr_register fr_asgRelease
theorem fr_pathDiesOwed (p l) : Fr (pathDiesOwed p l) := by unfold pathDiesOwed; fr_tac
fr_register fr_pathDiesOwed
theorem fr_handedRegions (p b os t l) : Fr (handedRegions p b os t l) := by
  unfold handedRegions; fr_tac
fr_register fr_handedRegions
theorem fr_capRegion (c) : Fr (capRegion c) := by unfold capRegion; fr_tac
fr_register fr_capRegion
theorem fr_regionCap (o a l) : Fr (regionCap o a l) := by unfold regionCap; fr_tac
fr_register fr_regionCap
theorem fr_resolveCapsR (n l) : Fr (resolveCapsR n l) := by unfold resolveCapsR; fr_tac
fr_register fr_resolveCapsR
theorem fr_resolveCapsG (p n l) : Fr (resolveCapsG p n l) := by unfold resolveCapsG; fr_tac
fr_register fr_resolveCapsG
theorem fr_recheckCaps (n g l) : Fr (recheckCaps n g l) := by unfold recheckCaps; fr_tac
fr_register fr_recheckCaps
theorem fr_recheckCapsG (p n g l) : Fr (recheckCapsG p n g l) := by unfold recheckCapsG; fr_tac
fr_register fr_recheckCapsG
theorem fr_callTypes (p fd g pts tys as r l) : Fr (callTypes p fd g pts tys as r l) := by
  unfold callTypes; fr_tac
fr_register fr_callTypes
theorem fr_performTy (p c k o) : Fr (performTy p c k o) := by unfold performTy; fr_tac
fr_register fr_performTy
theorem fr_withFieldTys (p h) : Fr (withFieldTys p h) := by unfold withFieldTys; fr_tac
fr_register fr_withFieldTys
theorem fr_withHomeEnter (p h as c) : Fr (withHomeEnter p h as c) := by
  unfold withHomeEnter; fr_tac
fr_register fr_withHomeEnter
theorem fr_withHomeExit (p) : Fr (withHomeExit p) := by unfold withHomeExit; fr_tac
fr_register fr_withHomeExit
theorem fr_withFieldFix (p h i sr f t l) : Fr (withFieldFix p h i sr f t l) := by
  unfold withFieldFix; fr_tac
fr_register fr_withFieldFix
theorem fr_storeTy (p b f pt t l) : Fr (storeTy p b f pt t l) := by unfold storeTy; fr_tac
fr_register fr_storeTy
theorem fr_callAfterArgs (p n g t o l) : Fr (callAfterArgs p n g t o l) := by
  unfold callAfterArgs; fr_tac
fr_register fr_callAfterArgs
theorem fr_withRegion (p h i sr n u l) : Fr (withRegion p h i sr n u l) := by
  unfold withRegion; fr_tac
fr_register fr_withRegion
theorem fr_withRegionEnd (p sr t l) : Fr (withRegionEnd p sr t l) := by
  unfold withRegionEnd; fr_tac
fr_register fr_withRegionEnd
theorem fr_ownerDestroy (p i t l) : Fr (ownerDestroy p i t l) := by unfold ownerDestroy; fr_tac
fr_register fr_ownerDestroy
theorem fr_chkOwnerNew (t l c) : Fr (chkOwnerNew t l c) := by unfold chkOwnerNew; fr_tac
fr_register fr_chkOwnerNew
theorem fr_boxFrees (p t s l) : Fr (boxFrees p t s l) := by unfold boxFrees; fr_tac
fr_register fr_boxFrees
set_option hygiene false in
set_option maxHeartbeats 2000000 in
theorem fr_destroyValue (blk : Expr → M Info) (fr_blk : ∀ e, Fr (blk e)) (l c x t)
    (os : M (List Nat)) (fr_os : Fr os) : Fr (destroyValue blk l c x t os) := by
  unfold destroyValue; fr_tac
fr_register fr_destroyValue
set_option hygiene false in
set_option maxHeartbeats 2000000 in
theorem fr_chkDestroy (blk : Expr → M Info) (fr_blk : ∀ e, Fr (blk e)) (l c x) :
    Fr (chkDestroy blk l c x) := by
  unfold chkDestroy; fr_tac
fr_register fr_chkDestroy
set_option maxHeartbeats 2000000 in
theorem fr_answerLoud (t) : Fr (answerLoud t) := by unfold answerLoud; fr_tac
fr_register fr_answerLoud
theorem fr_answerCheck (hi h b l) : Fr (answerCheck hi h b l) := by unfold answerCheck; fr_tac
fr_register fr_answerCheck
theorem fr_answerLacks (t) : Fr (answerLacks t) := by unfold answerLacks; fr_tac
fr_register fr_answerLacks
theorem fr_resumeCheck (hi h e lv l) : Fr (resumeCheck hi h e lv l) := by unfold resumeCheck; fr_tac
fr_register fr_resumeCheck
theorem fr_cancelCheck (h e u lv a l) : Fr (cancelCheck h e u lv a l) := by
  unfold cancelCheck; fr_tac
fr_register fr_cancelCheck
theorem fr_handlerSig (h ed i) : Fr (handlerSig h ed i) := by unfold handlerSig; fr_tac
fr_register fr_handlerSig
theorem fr_queuePlace (q l) : Fr (queuePlace q l) := by unfold queuePlace; fr_tac
fr_register fr_queuePlace
theorem fr_ownedPlace (q) : Fr (ownedPlace q) := by
  induction q with
  | field r f ih =>
    rw [ownedPlace]; fr_tac
    all_goals first | (exfalso; injections; done) | (injections; subst_vars; fr_tac)
  | _ => rw [ownedPlace]; fr_tac <;> (exfalso; injections)
fr_register fr_ownedPlace
theorem fr_placeOwner (q) : Fr (placeOwner q) := by unfold placeOwner; fr_tac
fr_register fr_placeOwner
theorem fr_saveUnit : Fr saveUnit := by unfold saveUnit; fr_tac
fr_register fr_saveUnit
theorem fr_restoreUnit (v) : Fr (restoreUnit v) := by unfold restoreUnit; fr_tac
fr_register fr_restoreUnit
theorem fr_enterHandlerLocal (lv cl i o r) : Fr (enterHandlerLocal lv cl i o r) := by
  unfold enterHandlerLocal; fr_tac
fr_register fr_enterHandlerLocal
theorem fr_matchCover (l x t ps) : Fr (matchCover l x t ps) := by unfold matchCover; fr_tac
fr_register fr_matchCover
set_option maxHeartbeats 2000000 in
theorem fr_matchArmPat (t e b n pt) : Fr (matchArmPat t e b n pt) := by unfold matchArmPat; fr_tac
fr_register fr_matchArmPat
theorem fr_matchBinders (b v os o bs) : Fr (matchBinders b v os o bs) := by
  unfold matchBinders; fr_tac
fr_register fr_matchBinders
theorem fr_matchArmEnd (ids bi l) : Fr (matchArmEnd ids bi l) := by unfold matchArmEnd; fr_tac
fr_register fr_matchArmEnd
theorem fr_matchJoin (l j bi) : Fr (matchJoin l j bi) := by unfold matchJoin; fr_tac
fr_register fr_matchJoin
theorem fr_matchFlow (l j f) : Fr (matchFlow l j f) := by unfold matchFlow; fr_tac
fr_register fr_matchFlow
set_option maxHeartbeats 2000000 in
theorem fr_placeTyR (q l) : Fr (placeTyR q l) := by
  induction q with
  | deref r ih => rw [placeTyR]; fr_tac
  | field r f ih => rw [placeTyR]; fr_tac
  | _ => rw [placeTyR] <;> first | (intro _ h; cases h; done) | (intro _ _ h; cases h; done) | fr_tac
fr_register fr_placeTyR
theorem fr_inHandleTarget (q) : Fr (inHandleTarget q) := by
  induction q with
  | deref r ih => rw [inHandleTarget]; fr_tac
  | field r f ih => rw [inHandleTarget]; fr_tac
  | _ => rw [inHandleTarget] <;> first | (intro _ h; cases h; done) | (intro _ _ h; cases h; done) | fr_tac
fr_register fr_inHandleTarget
theorem fr_mutLend (t q l) : Fr (mutLend t q l) := by unfold mutLend; fr_tac
fr_register fr_mutLend
theorem fr_readDerefR (l q) : Fr (readDerefR l q) := by unfold readDerefR; fr_tac
fr_register fr_readDerefR
theorem fr_borrowR (l q e) : Fr (borrowR l q e) := by unfold borrowR; fr_tac
fr_register fr_borrowR
theorem fr_scrutR (m q l) : Fr (scrutR m q l) := by unfold scrutR; fr_tac
fr_register fr_scrutR
theorem fr_storePlace (q r t os l) : Fr (storePlace q r t os l) := by unfold storePlace; fr_tac
fr_register fr_storePlace
theorem fr_ownerPlace (l q) : Fr (ownerPlace l q) := by unfold ownerPlace; fr_tac
fr_register fr_ownerPlace
theorem fr_ownerLive (a q l) : Fr (ownerLive a q l) := by unfold ownerLive; fr_tac
fr_register fr_ownerLive
theorem fr_throughBacking (a l) : Fr (throughBacking a l) := by unfold throughBacking; fr_tac
fr_register fr_throughBacking
theorem fr_setLocalTy (i t) : Fr (setLocalTy i t) := by unfold setLocalTy; fr_tac
fr_register fr_setLocalTy
theorem fr_releasedPayload (r g d t os l) : Fr (releasedPayload r g d t os l) := by
  unfold releasedPayload; fr_tac
fr_register fr_releasedPayload
theorem fr_panicCap (r pa l) : Fr (panicCap r pa l) := by unfold panicCap; fr_tac
fr_register fr_panicCap
theorem fr_genHandle (t l) : Fr (genHandle t l) := by unfold genHandle; fr_tac
fr_register fr_genHandle
set_option hygiene false in
set_option maxHeartbeats 2000000 in
theorem fr_panicSite (blk : Expr → M Info) (fr_blk : ∀ e, Fr (blk e)) (pa ci o h l) :
    Fr (panicSite blk pa ci o h l) := by
  unfold panicSite; fr_tac
fr_register fr_panicSite
set_option hygiene false in
theorem fr_genNodeSite (blk : Expr → M Info) (fr_blk : ∀ e, Fr (blk e)) (pa l) :
    Fr (genNodeSite blk pa l) := by
  unfold genNodeSite; fr_tac
fr_register fr_genNodeSite
set_option hygiene false in
theorem fr_placeGenSites (blk : Expr → M Info) (fr_blk : ∀ e, Fr (blk e)) (l q) :
    Fr (placeGenSites blk l q) := by
  induction q <;> simp only [placeGenSites] <;> fr_tac
fr_register fr_placeGenSites
set_option hygiene false in
theorem fr_chkGenNew (chk : Expr → M Info) (fr_blk : ∀ e, Fr (chk e)) (l o x) :
    Fr (chkGenNew chk l o x) := by
  unfold chkGenNew; fr_tac
fr_register fr_chkGenNew
set_option hygiene false in
/-- The expression checker a helper takes beside `blk`, by its hypothesis `fr_chk`. -/
macro_rules | `(tactic| fr_atom) => `(tactic| apply fr_chk)

set_option hygiene false in
set_option maxHeartbeats 2000000 in
theorem fr_chkGenGet (chk blk : Expr → M Info) (fr_chk : ∀ e, Fr (chk e))
    (fr_blk : ∀ e, Fr (blk e)) (l pa g) : Fr (chkGenGet chk blk l pa g) := by
  unfold chkGenGet; fr_tac
fr_register fr_chkGenGet
set_option hygiene false in
set_option maxHeartbeats 2000000 in
theorem fr_chkGenSet (chk blk : Expr → M Info) (fr_chk : ∀ e, Fr (chk e))
    (fr_blk : ∀ e, Fr (blk e)) (l pa g x) : Fr (chkGenSet chk blk l pa g x) := by
  unfold chkGenSet; fr_tac
fr_register fr_chkGenSet
set_option hygiene false in
set_option maxHeartbeats 2000000 in
theorem fr_chkGenFreeLive (chk blk : Expr → M Info) (fr_chk : ∀ e, Fr (chk e))
    (fr_blk : ∀ e, Fr (blk e)) (l f pa o g) : Fr (chkGenFreeLive chk blk l f pa o g) := by
  unfold chkGenFreeLive; fr_tac
fr_register fr_chkGenFreeLive
theorem fr_cellBorrow (q l) : Fr (cellBorrow q l) := by unfold cellBorrow; fr_tac
fr_register fr_cellBorrow
theorem fr_cellOperands (ops : List Expr) (k : M Info) (hk : Fr k) : Fr (cellOperands ops k) := by
  unfold cellOperands; fr_tac
fr_register fr_cellOperands
set_option hygiene false in
theorem fr_readGenPlace (blk : Expr → M Info) (fr_blk : ∀ e, Fr (blk e)) (l q) :
    Fr (readGenPlace blk l q) := by
  unfold readGenPlace; fr_tac
fr_register fr_readGenPlace
set_option hygiene false in
set_option maxHeartbeats 2000000 in
theorem fr_assignGenPlace (blk : Expr → M Info) (fr_blk : ∀ e, Fr (blk e)) (l q i r) :
    Fr (assignGenPlace blk l q i r) := by
  unfold assignGenPlace; fr_tac
fr_register fr_assignGenPlace
set_option hygiene false in
theorem fr_chkAllocRef (chk : Expr → M Info) (fr_blk : ∀ e, Fr (chk e)) (l k o e) :
    Fr (chkAllocRef chk l k o e) := by
  unfold chkAllocRef; fr_tac
fr_register fr_chkAllocRef
set_option hygiene false in
theorem fr_chkActivate (blk : Expr → M Info) (fr_blk : ∀ e, Fr (blk e)) (l o b) :
    Fr (chkActivate blk l o b) := by
  unfold chkActivate; fr_tac
fr_register fr_chkActivate
theorem fr_finRelease (p t os l) : Fr (finRelease p t os l) := by unfold finRelease; fr_tac
fr_register fr_finRelease

