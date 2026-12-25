/-
`PS` of the expression checker's mutual block on S1 code (`codeS1`) and W₃ clause tails, by fuel,
in each mode (`Md`): `bfree` code outside a function body (S1b), and a clause body that borrows
(decision 3520) in a mode `cl` the clause enters and leaves (`PSX`).
-/
module

public import KW.Refine.MutedDefs

@[expose] public section

namespace KW.Refine
open KW.Check

set_option hygiene false in
macro_rules | `(tactic| mut_atom) => `(tactic| first | apply i1 | apply i2 | apply i3 | apply i4 | apply i5 | apply i6 | apply i7 | apply i8 | apply i9 | apply i10)
set_option hygiene false in
/-- A check point runs crossed guards with the block checker one fuel down (`i3`). -/
macro_rules | `(tactic| mut_atom) => `(tactic| exact mut_pointCheck _ (fun e he hb hcl => mut_mono (i3 _ e he (MC_of_strict hb hcl)) fun _ _ => trivial) _ _ _)
set_option hygiene false in
macro_rules | `(tactic| mut_atom) => `(tactic| exact mut_chkDestroy _ (fun e he hb hcl => mut_mono (i3 _ e he (MC_of_strict hb hcl)) fun _ _ => trivial) _ _ _)

theorem mut_placeDeclTy {p : Program} {md : Md} (q) : PS p md (placeDeclTy q) fun _ => True := by
  induction q with
  | deref r ih => rw [placeDeclTy]; mut_tac
  | field r f ih => rw [placeDeclTy]; mut_tac
  | _ => rw [placeDeclTy]; mut_tac
mut_register mut_placeDeclTy

theorem mut_withHomeEnter {p : Program} {md : Md} (q h as c) :
    PS p md (withHomeEnter q h as c) fun _ => True := by
  unfold withHomeEnter; mut_tac
mut_register mut_withHomeEnter

theorem mut_placeShared {p : Program} {md : Md} (q) : PS p md (placeShared q) fun _ => True := by
  induction q with
  | deref r ih => rw [placeShared]; mut_tac
  | field r f ih => rw [placeShared]; mut_tac
  | _ => rw [placeShared]; mut_tac
mut_register mut_placeShared

theorem mut_placeK {p : Program} {md : Md} (q) : PS p md (placeK q) fun _ => True := by
  induction q with
  | deref r ih => rw [placeK]; mut_tac
  | field r f ih => rw [placeK]; mut_tac
  | gen pa g ih => rw [placeK]; mut_tac
  | _ => rw [placeK]; mut_tac
mut_register mut_placeK

theorem mut_handleFrozen {p : Program} {md : Md} (q r) : PS p md (handleFrozen q r) fun _ => True := by
  unfold handleFrozen; mut_tac
mut_register mut_handleFrozen

theorem mut_handleCrossed {p : Program} {md : Md} (q r) : PS p md (handleCrossed q r) fun _ => True := by
  unfold handleCrossed; mut_tac
mut_register mut_handleCrossed

theorem mut_derefFrozen {p : Program} {md : Md} (r) : PS p md (derefFrozen r) fun _ => True := by
  unfold derefFrozen; mut_tac
mut_register mut_derefFrozen

theorem mut_sharedWrite {p : Program} {md : Md} (q l) : PS p md (sharedWrite q l) fun _ => True := by
  unfold sharedWrite; mut_tac
mut_register mut_sharedWrite

theorem mut_soleSlotHolder {p : Program} {md : Md} (p' q) :
    PS p md (soleSlotHolder p' q) fun _ => True := by
  unfold soleSlotHolder; mut_tac
mut_register mut_soleSlotHolder

theorem mut_dropEnded {p : Program} {md : Md} (s) : PS p md (dropEnded s) fun _ => True := by
  unfold dropEnded; mut_tac
mut_register mut_dropEnded

theorem mut_frozenCopy {p : Program} {md : Md} (q t l) : PS p md (frozenCopy q t l) fun _ => True := by
  unfold frozenCopy; mut_tac
mut_register mut_frozenCopy

theorem mut_nodeCopy {p : Program} {md : Md} (t l) : PS p md (nodeCopy t l) fun _ => True := by
  unfold nodeCopy; mut_tac
mut_register mut_nodeCopy

theorem mut_storedIn {p : Program} {md : Md} (r t) : PS p md (storedIn r t) fun _ => True := by
  unfold storedIn; mut_tac
mut_register mut_storedIn

theorem mut_storageCells {p : Program} {md : Md} (q) : PS p md (storageCells q) fun _ => True := by
  induction q with
  | deref r ih => rw [storageCells]; mut_tac
  | field r f ih => rw [storageCells]; mut_tac
  | gen pa g ih => rw [storageCells]; mut_tac
  | _ => rw [storageCells]; mut_tac
mut_register mut_storageCells
theorem mut_borrowsNode {p : Program} {md : Md} (q) : PS p md (borrowsNode q) fun _ => True := by
  induction q with
  | deref r ih => rw [borrowsNode]; mut_tac
  | field r f ih => rw [borrowsNode]; mut_tac
  | gen pa g ih => rw [borrowsNode]; mut_tac
  | _ => rw [borrowsNode]; mut_tac
mut_register mut_borrowsNode

theorem mut_cellTarget {p : Program} {md : Md} (q) : PS p md (cellTarget q) fun _ => True := by
  induction q with
  | deref r ih => rw [cellTarget]; mut_tac
  | field r f ih => rw [cellTarget]; mut_tac
  | _ => rw [cellTarget]; mut_tac
mut_register mut_cellTarget

theorem mut_regionOwnStore {p : Program} {md : Md} (r i t os l) :
    PS p md (regionOwnStore r i t os l) fun _ => True := by
  unfold regionOwnStore; mut_tac
mut_register mut_regionOwnStore

theorem mut_storedInAll {p : Program} {md : Md} (t) (rs : List String) :
    PS p md (storedInAll t rs) fun _ => True := by
  induction rs with
  | nil => rw [storedInAll]; mut_tac
  | cons r rs ih => rw [storedInAll]; mut_tac
mut_register mut_storedInAll

theorem mut_regionStore {p : Program} {md : Md} (r t os f l) :
    PS p md (regionStore r t os f l) fun _ => True := by
  unfold regionStore; mut_tac
mut_register mut_regionStore

theorem mut_readOrigins {p : Program} {md : Md} (q) : PS p md (readOrigins q) fun _ => True := by
  unfold readOrigins; mut_tac
mut_register mut_readOrigins

theorem mut_ownedPlace_selfField {p : Program} {md : Md} (f) :
    PS p md (ownedPlace (.selfField f)) fun _ => True := by
  rw [ownedPlace]; mut_tac

theorem mut_placeOwner_selfField {p : Program} {md : Md} (f) :
    PS p md (placeOwner (.selfField f)) fun _ => True := by
  unfold placeOwner
  exact mut_bind (mut_ownedPlace_selfField f) fun _ _ => mut_pure trivial

theorem mut_takeSelfField {p : Program} {md : Md} (f t l) :
    PS p md (takeSelfField f t l) fun _ => True := by
  unfold takeSelfField; mut_tac

/-- A refined program's structs are bare (`frag_fields`): no struct has a field. -/
theorem fieldTy_fragR {p : Program} (hw : FragW4R p) (s f : String) : fieldTy p s f = none := by
  unfold fieldTy structDecl
  cases hsd : p.structs.find? (·.name == s) with
  | none => rfl
  | some sd => simp [frag_fields hw (List.mem_of_find?_eq_some hsd)]

/-- A handler field's type (the clause context's fields, `mut_cl`) is one the mode keeps; a field
of a struct `self` there is none (bare structs), the error type otherwise. -/
theorem mut_placeTy_selfField {p : Program} {md : Md} (hw : FragW4R p) (l : Nat) (f : String) :
    PS p md (placeTy (.selfField f) l) fun r => okm md r.1 = true := by
  rw [placeTy]
  refine mut_bind mut_getCtx fun c hc => mut_bind mut_prog fun p' hp' => ?_
  subst hp'
  dsimp only
  mut_tac
  all_goals first
    | exact okm_of_ok _ rfl rfl
    | (have hft := ‹fieldTy _ _ _ = some _›; rw [fieldTy_fragR hw] at hft; cases hft)
    | exact okm_of_ok _ (mut_of_tyW4 ((hc.2.1.2 _ ‹c.clause = some _›).2 _
        (List.mem_of_find?_eq_some ‹List.find? _ _ = some _›))) (isAnswer_of _)

theorem mut_writeEndsLoans {p : Program} {md : Md} (q n) : PS p md (writeEndsLoans q n) fun _ => True := by
  unfold writeEndsLoans; mut_tac
mut_register mut_writeEndsLoans
/-- The write with its value held (decision 10791): `hold` asks the value's type `okm`. -/
theorem mut_storeEndsLoans {p : Program} {md : Md} (q i n) (h : okm md i.ty = true) :
    PS p md (storeEndsLoans q i n) fun _ => True := by
  unfold storeEndsLoans; mut_tac
atom_register ps mut_storeEndsLoans
theorem okm_ref {md : Md} {u : CTy} (h : okm md (.ref u) = true) : okm md u = true := by
  cases md
  · exact h
  · simp only [okm, mut_ok, Bool.and_eq_true] at h; exact h.1.1
  · simp only [okm, mut_ok, Bool.and_eq_true] at h; exact h.1.1
  · exact h
  all_goals simp only [okm, mut_ok, Bool.and_eq_true] at h; exact h.1.1

theorem okm_refMut {md : Md} {u : CTy} (h : okm md (.refMut u) = true) : okm md u = true := by
  cases md
  · exact h
  · simp only [okm, mut_ok, Bool.and_eq_true] at h; exact h.1.1
  · simp only [okm, mut_ok, Bool.and_eq_true] at h; exact h.1.1
  · exact h
  all_goals simp only [okm, mut_ok, Bool.and_eq_true] at h; exact h.1.1

theorem okm_box {md : Md} {u : CTy} (h : okm md (.box u) = true) : okm md u = true := by
  have h1 : mut_ok (.box u) = true := by cases md <;> simpa [okm, mut_wk, noAnsR] using h
  simp only [mut_ok, Bool.and_eq_true, Bool.not_eq_true'] at h1
  exact okm_of_ok md h1.1.1 h1.2

theorem okm_rbox {md : Md} {r : _} {u : CTy} (h : okm md (.rbox r u) = true) : okm md u = true := by
  have h1 : mut_ok (.rbox r u) = true := by cases md <;> simpa [okm, mut_wk, noAnsR] using h
  simp only [mut_ok, Bool.and_eq_true, Bool.not_eq_true'] at h1
  exact okm_of_ok md h1.1.1 h1.2

theorem okm_rref {md : Md} {r : _} {u : CTy} (h : okm md (.rref r u) = true) : okm md u = true := by
  have h1 : mut_ok (.rref r u) = true := by cases md <;> simpa [okm, mut_wk, noAnsR] using h
  simp only [mut_ok, Bool.and_eq_true, Bool.not_eq_true'] at h1
  exact okm_of_ok md h1.1.1 h1.2

/-- A shared borrow of a type a mode that borrows keeps. -/
theorem okm_ref_intro {md : Md} (hmd : md.wk = true) {t : CTy} (h : okm md t = true) :
    okm md (.ref t) = true := by
  cases md <;> first | exact h | simp [Md.wk] at hmd

/-- A type a mode keeps of a name's binding, or (in an arm of `match &*o`) a payload binder's
borrow. -/
abbrev okmB (md : Md) (x : String) (t : CTy) : Prop :=
  okm md t = true ∨ (md.bad x = true ∧ mut_rk t = true)

theorem okmB_okm {md : Md} {x : String} {t : CTy} (hx : md.bad x = false) (h : okmB md x t) :
    okm md t = true := by
  rcases h with h | h
  · exact h
  · rw [hx] at h; cases h.1

/-- A type the mode keeps, or in an arm of `match &*o` a payload binder's borrow. -/
abbrev okmA (md : Md) (t : CTy) : Prop := okm md t = true ∨ (md.isArm = true ∧ mut_rk t = true)

theorem okmA_of_B {md : Md} {x : String} {t : CTy} (h : okmB md x t) : okmA md t := by
  rcases h with h | ⟨hb, h⟩
  · exact .inl h
  · exact .inr ⟨by cases md <;> simp_all [Md.bad, Md.isArm], h⟩

theorem okmA_ref {md : Md} {u : CTy} (h : okmA md (.ref u)) : okm md u = true := by
  rcases h with h | ⟨ha, h⟩
  · exact okm_ref h
  · simp only [mut_rk, Bool.and_eq_true] at h
    cases md <;> first | exact h.1 | simp [Md.isArm] at ha

theorem okmA_box {md : Md} {u : CTy} (h : okmA md (.box u)) : okm md u = true := by
  rcases h with h | ⟨ha, h⟩
  · exact okm_box h
  · simp only [mut_rk, mut_ok, Bool.and_eq_true] at h
    cases md <;> first | exact h.1.1 | simp [Md.isArm] at ha

theorem okmA_rbox {md : Md} {r : _} {u : CTy} (h : okmA md (.rbox r u)) : okm md u = true := by
  rcases h with h | ⟨ha, h⟩
  · exact okm_rbox h
  · simp only [mut_rk, mut_ok, Bool.and_eq_true] at h
    cases md <;> first | exact h.1.1 | simp [Md.isArm] at ha

theorem okmA_rref {md : Md} {r : _} {u : CTy} (h : okmA md (.rref r u)) : okm md u = true := by
  rcases h with h | ⟨ha, h⟩
  · exact okm_rref h
  · simp only [mut_rk, mut_ok, Bool.and_eq_true] at h
    cases md <;> first | exact h.1.1 | simp [Md.isArm] at ha

theorem okmA_refMut {md : Md} {u : CTy} (h : okmA md (.refMut u)) : okm md u = true := by
  rcases h with h | ⟨ha, h⟩
  · exact okm_refMut h
  · simp only [mut_rk, mut_ok, Bool.and_eq_true] at h
    cases md <;> first | exact h.1.1 | simp [Md.isArm] at ha

/-- A type the mode keeps, or a payload binder's borrow in an arm: one `expectTy` may compare. -/
theorem okmA_okmL {md : Md} {t : CTy} (h : okmA md t) : mut_ok t = true ∨ okmL md t = true := by
  rcases h with h | ⟨ha, h⟩
  · exact .inr (okmL_of_okm h)
  · exact .inr (by cases md <;> first | exact h | simp [Md.isArm] at ha)

theorem lookupLocal_run (s : St) (x : String) : (lookupLocal x).run s =
    ((match s.ctx.scopes.findSome? fun sc => (sc.reverse.find? (·.1 == x)).map (·.2) with
      | some (.loc id) => some id
      | _ => none), s) := by
  unfold lookupLocal
  show (match s.ctx.scopes.findSome? (fun sc => (sc.reverse.find? (·.1 == x)).map (·.2)) with
    | some (Binding.loc id) => pure (some id)
    | _ => pure none : Check.M (Option Nat)).run s = _
  generalize s.ctx.scopes.findSome? (fun sc => (sc.reverse.find? (·.1 == x)).map (·.2)) = r
  rcases r with _ | (_ | _) <;> rfl

theorem lookupLocal_ok {p : Program} {md : Md} {s : St} (hs : MI p md s) {x : String} {id : Nat}
    (h : ((lookupLocal x).run s).1 = some id) : okmB md x (s.ctx.locals.getD id default).ty := by
  rw [lookupLocal_run] at h
  dsimp only at h
  split at h
  · cases h
    exact mut_lookup_ok (mut_ctx_of hs) ‹_›
  · cases h

theorem prog_run (s : St) : (prog : Check.M Program).run s = (s.prog, s) := rfl

/-- A local's type, or the error type: of a name's binding (`okmB`). -/
theorem mut_placeTy_var {p : Program} {md : Md} (l) (x : String) (hx : x ≠ "self") :
    PS p md (placeTy (.var x) l) fun r => okmB md x r.1 := by
  refine ps_of_psat fun s hs => ?_
  rw [placeTy, psat_bind, getCtx_run, psat_bind, prog_run]
  dsimp only
  split
  · rename_i e; cases e; exact absurd rfl hx
  · rename_i x' e
    cases e
    rw [psat_bind]
    have hst : ((lookupLocal x).run s).2 = s := by rw [lookupLocal_run]
    have hok : ∀ id, ((lookupLocal x).run s).1 = some id →
        okmB md x (s.ctx.locals.getD id default).ty := fun id h => lookupLocal_ok hs h
    generalize ((lookupLocal x).run s).1 = r at hok
    rw [hst]
    rcases r with _ | id
    · exact psat_of_ps (by mut_tac; all_goals exact .inl (okm_of_ok _ rfl rfl)) hs
    · rw [psat_bind, local_run]
      have h1 := hok id rfl
      exact psat_of_ps (by mut_tac) hs
  · rename_i e; cases e
  · rename_i e; cases e
  · rename_i e; cases e
  · rename_i e; cases e

/-- A dereference of a place of a type the mode keeps (or a payload binder's borrow): a type the
mode keeps. -/
theorem mut_placeTy_derefStep {p : Program} {md : Md} (l) (r : Place)
    (ih : PS p md (placeTy r l) fun r => okmA md r.1) :
    PS p md (placeTy (.deref r) l) fun r => okm md r.1 = true := by
  rw [placeTy]
  refine mut_bind mut_getCtx fun _ _ => mut_bind mut_prog fun _ _ => ?_
  dsimp only
  refine mut_bind ih fun r hr => ?_
  obtain ⟨t, b⟩ := r
  dsimp only at hr ⊢
  cases t <;> dsimp only <;> first
    | exact mut_pure (okmA_ref hr)
    | exact mut_pure (okmA_refMut hr)
    | (mut_tac; all_goals exact okmA_refMut hr)
    | exact mut_pure (okmA_box hr)
    | exact mut_pure (okmA_rbox hr)
    | exact mut_pure (okmA_rref hr)
    | exact mut_pure (okm_of_ok _ rfl rfl)
    | (mut_tac; all_goals exact okm_of_ok _ rfl rfl)
    | (exfalso; rcases hr with h | ⟨_, h⟩ <;> cases md <;> simp_all [okm, mut_wk, mut_ok, mut_rk])

/-- A read `*…*x` through borrow locals (`derefVar`) has the referent type of a local of a type
the mode keeps, or of a payload binder's borrow. -/
theorem mut_placeTy_deref {p : Program} {md : Md} (l) : ∀ q, derefVar q = true →
    PS p md (placeTy q l) fun r => okmA md r.1
  | .var x, h => mut_mono (mut_placeTy_var l x (by simpa [derefVar] using h)) fun _ hr => okmA_of_B hr
  | .deref r, h => mut_mono (mut_placeTy_derefStep l r
      (mut_placeTy_deref (p := p) (md := md) l r (by simpa [derefVar] using h))) fun _ hr => .inl hr
  | .selfField _, h | .field .., h => by simp [derefVar] at h

/-- `noteMutRead` changes only the footprint and the origins: it returns its argument's type. -/
theorem mut_noteMutRead_eq {p : Program} {md : Md} (q a i) :
    PS p md (noteMutRead q a i) fun j => j.ty = i.ty := by
  unfold noteMutRead; mut_tac

theorem mut_readDeref {p : Program} {md : Md} (hum : Check.usesMut p = false) (n l q) (hq : derefVar q = true) :
    PS p md (chkKind (n + 1) (.read l (.deref q))) fun i => okm md i.ty = true := by
  rw [chkKind]; dsimp only
  refine mut_bind mut_prog fun q' hq' => ?_
  have hq'' : q' = p := hq'
  subst q'
  simp only [hum, Bool.false_eq_true, ↓reduceIte, Check.noteMutRead_free hum]
  refine mut_bind (mut_placeTy_derefStep l q (mut_placeTy_deref l q hq)) fun r hr => ?_
  mut_tac

theorem mut_asgRelease {p : Program} {md : Md} (q o t pl w l) :
    PS p md (asgRelease q o t pl w l) fun _ => True := by
  unfold asgRelease; mut_tac
mut_register mut_asgRelease

theorem mut_nonUnique {p : Program} {md : Md} (q b) : PS p md (nonUnique q b) fun _ => True := by
  unfold nonUnique; mut_tac
mut_register mut_nonUnique

theorem mut_behindLoan {p : Program} {md : Md} (q o l) : PS p md (behindLoan q o l) fun _ => True := by
  unfold behindLoan; mut_tac
mut_register mut_behindLoan

/-- `&x` of a local (S1b), in a function body or a clause body that borrows (decision 3520): a
shared borrow of its type, which may be the error type (`mut_wk`). -/
theorem mut_borrowVar {p : Program} {md : Md} (hum : Check.usesMut p = false) (hmd : md.wk = true)
    (n l : Nat) (x : String) (hx : x ≠ "self") :
    PS p md (chkKind (n + 1) (.borrow l (.var x))) fun i => okm md i.ty = true := by
  have hb : md.bad x = false := by cases md <;> simp_all [Md.wk, Md.bad]
  rw [chkKind]; dsimp only
  refine mut_bind mut_prog fun q' hq' => ?_
  have hq'' : q' = p := hq'
  subst q'
  simp only [hum, Bool.false_eq_true, ↓reduceIte]
  refine mut_bind (mut_placeTy_var l x hx) fun r hr => ?_
  replace hr := okmB_okm hb hr
  mut_tac
  all_goals first | exact okm_ref_intro hmd ‹_› | exact hr | exact okm_of_ok _ (by rfl) (by rfl)

theorem mut_inHandleTarget {p : Program} {md : Md} (q) : PS p md (inHandleTarget q) fun _ => True := by
  induction q with
  | deref r ih => rw [inHandleTarget]; mut_tac
  | field r f ih => rw [inHandleTarget]; mut_tac
  | _ => rw [inHandleTarget]; mut_tac
mut_register mut_inHandleTarget

theorem mut_mutLend {p : Program} {md : Md} (t q l) : PS p md (mutLend t q l) fun _ => True := by
  unfold mutLend; mut_tac
mut_register mut_mutLend

theorem mut_storePlace {p : Program} {md : Md} (q r t os l) : PS p md (storePlace q r t os l) fun _ => True := by
  unfold storePlace storeOrigins; mut_tac
mut_register mut_storePlace

set_option maxHeartbeats 4000000 in
/-- `*b = e` through a local other than `self` (S2b, decision 3522), in any mode: the unit type. -/
theorem mut_asgDeref {p : Program} {md : Md} (n l : Nat) (b : String) (hb : b ≠ "self") (rhs : Expr)
    (hrhs : PS p md (chkExpr n rhs) fun i => okm md i.ty = true) :
    PS p md (chkKind (n + 1) (.assign l (.deref (.var b)) rhs)) fun i => okm md i.ty = true := by
  rw [chkKind]; dsimp only
  refine mut_bind mut_prog fun q' hq' => ?_
  have hq'' : q' = p := hq'
  subst q'
  refine mut_bind (mut_withLater _ hrhs) fun i hi => ?_
  refine mut_bind_true (mut_storeEndsLoans _ _ _ hi) fun _ => ?_
  try dsimp only
  simp only [placeHasGen, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  refine mut_bind_true (mut_noteWrite _ _) fun _ => ?_
  refine mut_bind (mut_placeTy_deref l (.deref (.var b)) (by simpa [derefVar] using hb)) fun r hr => ?_
  obtain ⟨pt, _⟩ := r
  simp only at hr
  mut_tac
  all_goals first
    | exact okm_of_ok _ (by rfl) (by rfl)
    | exact mut_mono (mut_placeTy_var l b hb) fun _ _ => trivial
    | exact .inr (okmL_of_okm ‹_›)
    | exact okmA_okmL hr
    | (refine mut_bind (mut_placeTy_var l b hb) fun r' _ => ?_; mut_tac)
  all_goals first
    | exact okm_of_ok _ (by rfl) (by rfl)
    | exact .inr (okmL_of_okm ‹_›)
    | exact okmA_okmL hr

theorem mut_getD_ans {sm : Summary} {d : HandlerIface} {t : CTy} (h : mut_sum sm)
    (hd : ∀ t, d.answer = .fixed t → mut_ok t = true ∧ t.isAnswer = false)
    (ht : (sm.handler.getD d).answer = .fixed t) : mut_ok t = true ∧ t.isAnswer = false := by
  cases hs : sm.handler with
  | none => rw [hs] at ht; exact hd t ht
  | some hi => rw [hs] at ht; exact ⟨(h hi hs t ht).1, (h hi hs t ht).2.2.2⟩

theorem mut_zip_fields {h : HandlerDecl} {l2 : List CTy} {l3 : List Expr} {a : (CTy × CTy) × Expr}
    (hh : mut_hd h) (ha : a ∈ ((h.fields.map fun fp => CTy.of fp.ty).zip l2).zip l3) :
    mut_ok a.1.1 = true := mut_zip_fst hh.1 ha

macro_rules | `(tactic| mut_side) => `(tactic| exact mut_handlerDecl ‹_› ‹_› ‹_›)
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_effectDecl ‹_› ‹_› _ ‹_›)
theorem mut_getD_top {sm : Summary} {t : CTy} (h : mut_sum sm)
    (ht : (sm.handler.getD ⟨.open_ ANSWER_TOP, ResumeEnv.top, {}⟩).answer = .fixed t) :
    mut_ok t = true ∧ t.isAnswer = false := mut_getD_ans h (fun _ h => by cases h) ht

macro_rules | `(tactic| mut_side) => `(tactic| exact mut_getD_top ‹_› ‹_›)
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_zip_fields (mut_handlerDecl ‹_› ‹_› ‹_›) ‹_›)

/-- A clause's parameter types and body. -/
theorem mut_clparams {h : HandlerDecl} {cl : Clause} (hh : mut_hd h) (hcl : cl ∈ h.clauses) :
    (∀ q ∈ cl.params, W4.tyW4 q.ty = true) ∧ codeT cl.body = true :=
  ⟨(hh.2.1 cl hcl).1, (hh.2.1 cl hcl).2.1⟩

macro_rules | `(tactic| mut_side) => `(tactic| exact ‹∀ od ∈ _, mut_op od› _ (List.mem_of_find?_eq_some ‹_›))
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_of_tyW4 (‹mut_op _›.1 _ (List.of_mem_zip ‹_›).2))
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_of_tyW4 ((mut_clparams ‹_› ‹_›).1 _ (List.of_mem_zip ‹_›).1))

-- A program the muted modes check has no `&mut` (`usesMut_false`), so what a unit receives
-- binds nothing (`mut_clauseReceive`, `mut_receiveSelf`).
macro_rules | `(tactic| mut_side) => `(tactic| exact ‹Check.usesMut _ = false›)
macro_rules | `(tactic| mut_side) => `(tactic| exact (‹MI _ _ _›.prog ▸ ‹Check.usesMut _ = false›))
macro_rules | `(tactic| mut_side) => `(tactic| exact (mut_clparams ‹_› ‹_›).1 _ (List.of_mem_zip ‹_›).1)

/-- A field's type is checkable (slice B: fields of W₄ types). -/
theorem mut_field_mem {h : HandlerDecl} {a : Param} (hh : mut_hd h) (ha : a ∈ h.fields) :
    mut_ok (CTy.of a.ty) = true := mut_of_tyW4 (hh.1 a ha)

theorem mut_finbody {h : HandlerDecl} {fb : Expr} (hh : mut_hd h) (hf : h.finBody = some fb) :
    codeT fb = true := codeT_of_code _ (hh.2.2 fb hf).1

theorem mut_finbody_bf {h : HandlerDecl} {fb : Expr} (hh : mut_hd h) (hf : h.finBody = some fb) :
    bfree fb = true := (hh.2.2 fb hf).2

macro_rules | `(tactic| mut_side) => `(tactic| exact mut_field_mem ‹_› ‹_›)
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_finbody ‹_› ‹_›)
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_opDecl ‹_› ‹_›)

/-- The abort type `chkClause` takes: the first recorded value type neither `!` nor mentioning
the error type (decision 3750), so `mut_ok` (`MI.abortTys`). -/
theorem mut_abortTy {p : Program} {md : Md} {s : St} {k : Nat} {t : CTy}
    (h : List.find? (fun t => !(t == .never || t.hasErr)) (List.drop k s.abortTys) = some t)
    (hs : MI p md s) : mut_ok t = true := by
  have hf := List.find?_some h
  refine hs.abortTys t (List.mem_of_mem_drop (List.mem_of_find?_eq_some h)) ?_
  cases he : t.hasErr
  · rfl
  · simp [he] at hf

macro_rules | `(tactic| mut_side) => `(tactic| exact mut_cont_retW4 _ ‹mut_op _›.2)
macro_rules | `(tactic| mut_side) => `(tactic| exact (mut_clparams ‹_› ‹_›).2)
macro_rules | `(tactic| mut_side) => `(tactic| exact codeT_of_code _ ‹_›)
macro_rules | `(tactic| mut_side) => `(tactic| exact codeT_of_w2 ‹_›)
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_of_tyW4 (by simpa using ‹Option.all W4.tyW4 (some _) = true›))
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_some_fst ‹_›)
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_of_retW4 ‹mut_op _›.2)
macro_rules | `(tactic| mut_side) => `(tactic| exact ⟨fun _ => ‹_›, fun _ h => mut_abortTy h ‹_›⟩)

theorem mut_exprs_mem : ∀ {args : List Expr} {a : Expr}, codesS1 args = true → a ∈ args →
    codeS1 a = true
  | [], _, _, h => by cases h
  | e :: es, a, h, hm => by
    simp only [codesS1, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact mut_exprs_mem h.2 hm

theorem mut_exprsT_mem : ∀ {es : List Expr} {a : Expr}, codesT es = true → a ∈ es →
    codeT a = true
  | [], _, _, h => by cases h
  | e :: es, a, h, hm => by
    simp only [codesT, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact mut_exprsT_mem h.2 hm

def mut_pay (vd? : Option VariantDecl) : Prop :=
  ∀ vd, vd? = some vd → ∀ t ∈ vd.payload, W2.payloadW2 t = true

def mut_enumIn (p : Program) (en? : Option EnumDecl) : Prop :=
  ∀ en, en? = some en → en ∈ p.enums

def mut_joinOK (md : Md) (r : Option (CTy × Owner)) : Prop :=
  ∀ t o, r = some (t, o) → okm md t = true

theorem mut_payloadW2 {t : Ty} (h : W2.payloadW2 t = true) : mut_ok (CTy.of t) = true := by
  cases t <;> simp_all [W2.payloadW2, CTy.of, mut_ok]

theorem mut_elem_ok {vd : VariantDecl} (hpay : ∀ t ∈ vd.payload, W2.payloadW2 t = true) (j : Nat)
    (t : Ty) (h : vd.payload[j]? = some t) : mut_ok (CTy.of t) = true :=
  mut_payloadW2 (hpay t (List.mem_of_getElem? h))

theorem mut_raw_ok {vd? : Option VariantDecl} (hv : mut_pay vd?) (j : Nat) :
    mut_ok (((vd?.bind (·.payload[j]?)).map CTy.of).getD CTy.err) = true := by
  cases vd? with
  | none => rfl
  | some vd =>
    show mut_ok (((vd.payload[j]?).map CTy.of).getD CTy.err) = true
    cases hj : vd.payload[j]? with
    | none => rfl
    | some t => exact mut_payloadW2 (hv vd rfl t (List.mem_of_getElem? hj))

theorem mut_findSome_spec : ∀ (l : List EnumDecl) {v : String} {en : EnumDecl} {vd : VariantDecl},
    l.findSome? (fun e => (e.variants.find? (·.name == v)).map (e, ·)) = some (en, vd) →
    en ∈ l ∧ vd ∈ en.variants
  | [], _, _, _, h => by simp [List.findSome?] at h
  | e :: l, v, en, vd, h => by
    simp only [List.findSome?] at h
    split at h
    · rename_i x hx
      cases hf : e.variants.find? (·.name == v) with
      | none => simp [hf] at hx
      | some a =>
        simp [hf] at hx
        subst hx
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp, List.mem_of_find?_eq_some hf⟩
    · obtain ⟨h1, h2⟩ := mut_findSome_spec l h
      exact ⟨by simp [h1], h2⟩

theorem mut_variantDecl_mem {p : Program} {v : String} {en : EnumDecl} {vd : VariantDecl}
    (h : variantDecl p v = some (en, vd)) : en ∈ p.enums ∧ vd ∈ en.variants := by
  unfold variantDecl at h
  exact mut_findSome_spec p.enums h

theorem mut_pay_vdecl {p : Program} (hw : FragW4R p) (v : String) :
    mut_pay ((variantDecl p v).map fun x => x.2) := by
  intro vd hvd t ht
  rcases hv : variantDecl p v with _ | ⟨en, vd'⟩
  · simp [hv] at hvd
  · have hm := mut_variantDecl_mem hv
    simp [hv] at hvd
    subst hvd
    exact (fragR_enum hw en hm.1).2 _ hm.2 t ht

theorem mut_pay_find {p : Program} (hw : FragW4R p) {en : EnumDecl} (hen : en ∈ p.enums)
    (f : VariantDecl → Bool) : mut_pay (en.variants.find? f) := by
  intro vd hvd t ht
  exact (fragR_enum hw en hen).2 vd (List.mem_of_find?_eq_some hvd) t ht

theorem mut_enumDecl_mem {p : Program} (n : String) : mut_enumIn p (enumDecl p n) := by
  intro en h
  unfold enumDecl at h
  exact List.mem_of_find?_eq_some h

theorem mut_enumIn_none {p : Program} : mut_enumIn p none := by
  intro en h
  cases h

theorem mut_joinOK_none {md : Md} : mut_joinOK md none := by
  intro t o h
  cases h

theorem mut_joinOK_some {md : Md} {t : CTy} (o : Owner) (h : okm md t = true) :
    mut_joinOK md (some (t, o)) := by
  intro t' o' e
  cases e
  exact h

theorem mut_joinOK_getD_fst {md : Md} {r : Option (CTy × Owner)} (hr : mut_joinOK md r) :
    okm md (r.getD (CTy.never, Owner.foreign)).fst = true := by
  cases r with
  | none => exact okm_of_ok md (by rfl) (by rfl)
  | some q =>
    obtain ⟨pt, po⟩ := q
    exact hr _ _ rfl

theorem mut_raw_ans {vd? : Option VariantDecl} (j : Nat) :
    (((vd?.bind (·.payload[j]?)).map CTy.of).getD CTy.err).isAnswer = false := by
  cases vd? with
  | none => rfl
  | some vd =>
    show (((vd.payload[j]?).map CTy.of).getD CTy.err).isAnswer = false
    cases vd.payload[j]? with
    | none => rfl
    | some t => exact isAnswer_of t

macro_rules | `(tactic| mut_side) => `(tactic| exact mut_raw_ans _)
set_option hygiene false in
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_joinOK_getD_fst hst)
set_option hygiene false in
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_raw_ok hv _)
set_option hygiene false in
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_pay_find hw hen' _)
set_option hygiene false in
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_pay_vdecl hw _)
set_option hygiene false in
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_enumDecl_mem _)
set_option hygiene false in
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_enumIn_none)
set_option hygiene false in
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_elem_ok hpay _ _ (by assumption))

theorem mut_matchScrut {p : Program} {md : Md} {chk : Expr → Check.M Info} {x : Expr} {Q : Info → Prop}
    (hchk : PS p md (chk x) Q) : PS p md (matchScrut chk none x) fun _ => True := by
  unfold matchScrut
  dsimp only
  mut_tac

theorem mut_matchCover {p : Program} {md : Md} (l : Nat) (x : Expr) (sty : CTy) (pats : List Pat) :
    PS p md (matchCover l x sty pats) (mut_enumIn p) := by
  unfold matchCover
  refine mut_bind mut_prog fun q hq => ?_
  have hq' : q = p := hq
  subst q
  mut_tac
mut_register mut_matchCover

theorem mut_matchArmPat {p : Program} {md : Md} (hw : FragW4R p) (sty : CTy) (en? : Option EnumDecl)
    (hen : mut_enumIn p en?) (nu : Bool) (pat : Pat) :
    PS p md (matchArmPat sty en? none nu pat) mut_pay := by
  unfold matchArmPat
  refine mut_bind mut_prog fun q hq => ?_
  have hq' : q = p := hq
  subst q
  cases en? with
  | none =>
    dsimp only
    mut_tac
  | some en =>
    have hen' : en ∈ p.enums := hen en rfl
    dsimp only
    mut_tac

theorem mut_matchBinders {p : Program} {md : Md} (ha : md.isArm = false) {vd? : Option VariantDecl}
    (hv : mut_pay vd?) (sOs : List Nat) (sOwner : Owner) (binders : List (String × Nat)) :
    PS p md (matchBinders none vd? sOs sOwner binders) fun _ => True := by
  unfold matchBinders
  mut_tac

theorem mut_matchArmEnd {p : Program} {md : Md} (ha : md.isArm = false) (ids : List Nat) (bi : Info)
    (line : Nat) : PS p md (matchArmEnd ids bi line) fun _ => True := by
  unfold matchArmEnd
  mut_tac
atom_register ps mut_matchArmEnd

theorem mut_matchJoin {p : Program} {md : Md} (l : Nat) {joined : Option (CTy × Owner)} {bi : Info}
    (hj : mut_joinOK md joined) (hb : okm md bi.ty = true) :
    PS p md (matchJoin l joined bi) (mut_joinOK md) := by
  unfold matchJoin
  refine mut_bind mut_getFlow fun f _ => ?_
  have hb : okm md (if f.dead then CTy.never else bi.ty) = true := by
    split
    · exact okm_of_ok md (by rfl) (by rfl)
    · exact hb
  cases joined with
  | none =>
    dsimp only
    exact mut_pure (mut_joinOK_some _ hb)
  | some q =>
    obtain ⟨pt, po⟩ := q
    have hpt : okm md pt = true := hj pt po rfl
    dsimp only
    split
    · rename_i t heq
      exact mut_pure (mut_joinOK_some _ (mut_join heq hpt hb))
    · refine mut_bind (mut_answerMeets hpt hb) fun _ _ => ?_
      refine mut_bind (mut_err _ _) fun _ _ => ?_
      exact mut_pure (mut_joinOK_some _ hpt)

theorem mut_matchFlow {p : Program} {md : Md} (l : Nat) (jflow : Option Flow) (af : Flow) :
    PS p md (matchFlow l jflow af) fun _ => True := by
  unfold matchFlow
  cases jflow with
  | none =>
    dsimp only
    mut_tac
  | some prev =>
    dsimp only
    mut_tac
mut_register mut_matchFlow

theorem mut_bfreeL_mem : ∀ {es : List Expr} {a : Expr}, bfreeL es = true → a ∈ es → bfree a = true
  | [], _, _, h => by cases h
  | e :: es, a, h, hm => by
    simp only [bfreeL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact mut_bfreeL_mem h.2 hm

theorem mut_hasGuardL_mem : ∀ {es : List Expr} {a : Expr}, hasGuardL es = false → a ∈ es →
    hasGuard a = false
  | [], _, _, h => by cases h
  | e :: es, a, h, hm => by
    simp only [hasGuardL, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact mut_hasGuardL_mem h.2 hm

theorem mut_bfreeSL_mem : ∀ {es : List Expr} {a : Expr}, bfreeSL es = true → a ∈ es → bfreeS a = true
  | [], _, _, h => by cases h
  | e :: es, a, h, hm => by
    simp only [bfreeSL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact mut_bfreeSL_mem h.2 hm

theorem mut_armCL_mem {bs : List String} : ∀ {es : List Expr} {a : Expr}, armCL bs es = true → a ∈ es →
    armC bs a = true
  | [], _, _, h => by cases h
  | e :: es, a, h, hm => by
    simp only [armCL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact mut_armCL_mem h.2 hm

theorem MCL_mem {md : Md} {es : List Expr} {a : Expr} (h : MCL md es) (ha : a ∈ es) : MC md a :=
  ⟨fun hs => mut_bfreeL_mem (h.1 hs) ha,
    fun hc => ⟨mut_exprs_mem (h.2.1 hc).1 ha, mut_hasGuardL_mem (h.2.1 hc).2 ha⟩,
    fun hs => mut_bfreeSL_mem (h.2.2.1 hs) ha, fun bs hb => mut_armCL_mem (h.2.2.2 bs hb) ha⟩

theorem MCL_nil {md : Md} : MCL md [] :=
  ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ => rfl⟩

/-- `MC` of a `with`: its arguments' and its body's. -/
theorem MC_with {md : Md} {l : Nat} {c h : String} {cs : List String} {args : List Expr} {b : Expr}
    (hm : MC md (.with_ l c h cs args b)) : MCL md args ∧ MC md b := by
  obtain ⟨h1, h2, h3, h4⟩ := hm
  refine ⟨⟨fun hs => ?_, fun hc => ?_, fun hs => ?_, fun bs hb => ?_⟩,
    ⟨fun hs => ?_, fun hc => ?_, fun hs => ?_, fun bs hb => ?_⟩⟩
  all_goals first
    | (have := h1 hs; simp only [bfree, Bool.and_eq_true] at this; first | exact this.1 | exact this.2)
    | (have := h2 hc; simp only [codeS1_with, hasGuard, Bool.or_eq_false_iff] at this
       first | exact ⟨this.1.1, this.2.1⟩ | exact ⟨this.1.2.2.2.1, this.2.2⟩)
    | (have := h3 hs; simp only [bfreeS, Bool.and_eq_true] at this; first | exact this.1 | exact this.2)
    | (have := h4 bs hb; simp [armC] at this)

theorem Md.isCl_of_strict {md : Md} (h : md.strict = true) : md.isCl = false := by
  cases md <;> simp_all [Md.strict, Md.isCl]

theorem Md.gok_of_strict {md : Md} (h : md.strict = true) : md.gok = true := by
  cases md <;> simp_all [Md.strict, Md.gok]

theorem Md.isArm_of_strict {md : Md} (h : md.strict = true) : md.isArm = false := by
  cases md <;> simp_all [Md.strict, Md.isArm]

theorem Md.bad_of_isArm {md : Md} (h : md.isArm = false) (x : String) : md.bad x = false := by
  cases md <;> simp_all [Md.isArm, Md.bad]

theorem Md.armBs_of_isArm {md : Md} (h : md.isArm = false) : md.armBs = none := by
  cases md <;> simp_all [Md.isArm, Md.armBs]

/-- A `match` of a value: its scrutinee and arms are its mode's code. -/
theorem MC_match {md : Md} {l : Nat} {x : Expr} {pats : List Pat} {bodies : List Expr}
    (h : MC md (.match_ l none x pats bodies)) : MC md x ∧ ∀ b ∈ bodies, MC md b := by
  refine ⟨⟨fun hs => ?_, fun hc => ?_, fun hs => ?_, fun bs hb => ?_⟩,
    fun b hb => MCL_mem ⟨fun hs => ?_, fun hc => ?_, fun hs => ?_, fun bs hb => ?_⟩ hb⟩
  · have := h.1 hs; simp only [bfree, Bool.and_eq_true] at this; exact this.1
  · have := h.2.1 hc; simp only [codeS1, hasGuard, Bool.and_eq_true, Bool.or_eq_false_iff] at this
    exact ⟨this.1.1.1.2, this.2.1⟩
  · have := h.2.2.1 hs; simp only [bfreeS, Bool.and_eq_true] at this; exact this.1
  · have := h.2.2.2 bs hb; simp [armC] at this
  · have := h.1 hs; simp only [bfree, Bool.and_eq_true] at this; exact this.2
  · have := h.2.1 hc; simp only [codeS1, hasGuard, Bool.and_eq_true, Bool.or_eq_false_iff] at this
    exact ⟨this.1.1.2, this.2.2⟩
  · have := h.2.2.1 hs; simp only [bfreeS, Bool.and_eq_true] at this; exact this.2
  · have := h.2.2.2 bs hb; simp [armC] at this

/-- The arms of a `match &x` are its mode's code. -/
theorem MC_matchRef {md : Md} {l lx : Nat} {y : String} {pats : List Pat} {bodies : List Expr}
    {b : Expr} (h : MC md (.match_ l (some false) (.read lx (.var y)) pats bodies)) (hb : b ∈ bodies) :
    MC md b := by
  refine MCL_mem ⟨fun hs => absurd (h.1 hs) (by simp [bfree]), fun hc => ⟨?_, ?_⟩,
    fun hs => absurd (h.2.2.1 hs) (by simp [bfreeS]), fun bs hb => absurd (h.2.2.2 bs hb) (by simp [armC])⟩ hb
  · have := (h.2.1 hc).1; simp only [codeS1, Bool.and_eq_true] at this; exact this.1.1.2
  · have := (h.2.1 hc).2; simp only [hasGuard, Bool.or_eq_false_iff] at this; exact this.2

/-- A variant's operands are its mode's code. -/
theorem MC_variant {md : Md} {l : Nat} {v : String} {bare : Bool} {args : List Expr}
    (h : MC md (.variant l v bare args)) : MCL md args := by
  refine ⟨fun hs => ?_, fun hc => ⟨?_, ?_⟩, fun hs => ?_, fun bs hb => ?_⟩
  · have := h.1 hs; simpa only [bfree] using this
  · have := (h.2.1 hc).1; simp only [codeS1, Bool.and_eq_true] at this; exact this.1
  · have := (h.2.1 hc).2; simpa only [hasGuard] using this
  · have := h.2.2.1 hs; simpa only [bfreeS] using this
  · have := h.2.2.2 bs hb; simp [armC] at this

set_option hygiene false in
macro_rules | `(tactic| mut_atom) => `(tactic| exact hchk _ (hargOK _ (by assumption)) (hargBF _ (by assumption)))
set_option hygiene false in
macro_rules | `(tactic| mut_atom) => `(tactic| exact hblk _ (by assumption) (by assumption))
set_option hygiene false in
macro_rules | `(tactic| mut_atom) => `(tactic| exact mut_matchArmPat hw _ _ (by assumption) _ _)
set_option hygiene false in
macro_rules | `(tactic| mut_atom) => `(tactic| exact mut_matchBinders (by assumption) (by assumption) _ _ _)
set_option hygiene false in
macro_rules | `(tactic| mut_atom) => `(tactic| exact mut_matchJoin _ (by assumption) (by assumption))

set_option maxHeartbeats 4000000 in
theorem mut_chkMatch {p : Program} {md : Md} {chk blk : Expr → Check.M Info} {l : Nat} {x : Expr}
    {pats : List Pat} {bodies : List Expr} (hw : FragW4R p) (ha : md.isArm = false)
    (hchk : ∀ e, codeT e = true → MC md e → PS p md (chk e) fun i => okm md i.ty = true)
    (hblk : ∀ e, codeT e = true → MC md e → PS p md (blk e) fun i => okm md i.ty = true)
    (hx : codeT x = true) (hbs : codesT bodies = true)
    (hbf : MC md x ∧ ∀ b ∈ bodies, MC md b) :
    PS p md (chkMatch chk blk l none x pats bodies) fun i => okm md i.ty = true := by
  have hmem : ∀ pat body, (pat, body) ∈ pats.zip bodies → codeT body = true :=
    fun pat body ha => mut_exprsT_mem hbs (List.of_mem_zip ha).2
  have hbmem : ∀ pat body, (pat, body) ∈ pats.zip bodies → MC md body :=
    fun pat body ha => hbf.2 _ (List.of_mem_zip ha).2
  unfold chkMatch
  refine mut_bind (mut_matchScrut (hchk x hx hbf.1)) fun r _ => ?_
  obtain ⟨sty, seff, sOs, sOwner, nu⟩ := r
  try dsimp only
  refine mut_bind (mut_matchCover l x sty pats) fun en? hen => ?_
  split
  · mut_tac
  · refine mut_bind mut_getFlow fun f0 _ => ?_
    try dsimp only
    refine mut_bind (mut_forIn (fun st : Eff × Option (CTy × Owner) × Option Flow × List Nat => mut_joinOK md st.2.1) ?_ ?_) fun st hst => ?_
    · intro x' hx' acc hacc
      obtain ⟨pat, body⟩ := x'
      have hbody := hmem _ _ hx'
      have hbody' := hbmem _ _ hx'
      obtain ⟨eff, joined, jflow, jos⟩ := acc
      try dsimp only at hacc ⊢
      mut_tac
    · exact mut_joinOK_none
    · obtain ⟨eff, joined, jflow, jos⟩ := st
      try dsimp only at hst ⊢
      mut_tac

/-- The scrutinee of `match &x` of a local other than `self`, in a function body (S2) or a clause
body that borrows (decision 3520): the local's type, which the mode keeps. -/
theorem mut_matchScrutRef {p : Program} {md : Md} {chk : Expr → Check.M Info}
    (hum : Check.usesMut p = false) (lx : Nat) (y : String) (hy : y ≠ "self")
    (hb : md.bad y = false) :
    PS p md (matchScrut chk (some false) (.read lx (.var y))) fun r => okm md r.1 = true := by
  unfold matchScrut
  dsimp only
  refine mut_bind mut_prog fun q' hq' => ?_
  have hq'' : q' = p := hq'
  subst q'
  simp only [hum, Bool.false_eq_true, ↓reduceIte]
  refine mut_bind (mut_placeTy_var _ y hy) fun r hr => ?_
  replace hr := okmB_okm hb hr
  mut_tac
  all_goals first | exact hr | exact okm_of_ok _ (by rfl) (by rfl) | exact mut_sharedWrite _ _

/-- The scrutinee of `match &*o` through a borrow local other than `self` (S3): the referent type
of a local of a type the mode keeps (`mut_placeTy_deref`). -/
theorem mut_matchScrutDeref {p : Program} {md : Md} {chk : Expr → Check.M Info}
    (hum : Check.usesMut p = false) (lx : Nat) (o : String) (ho : o ≠ "self") :
    PS p md (matchScrut chk (some false) (.read lx (.deref (.var o)))) fun r => okm md r.1 = true := by
  unfold matchScrut
  dsimp only
  refine mut_bind mut_prog fun q' hq' => ?_
  have hq'' : q' = p := hq'
  subst q'
  simp only [hum, Bool.false_eq_true, ↓reduceIte]
  refine mut_bind (mut_placeTy_derefStep _ (.var o)
    (mut_placeTy_deref _ (.var o) (by simpa [derefVar] using ho))) fun r hr => ?_
  mut_tac
  all_goals first | exact hr | exact okm_of_ok _ (by rfl) (by rfl) | exact mut_sharedWrite _ _

theorem mut_matchArmPatB {p : Program} {md : Md} (hw : FragW4R p) (sty : CTy) (en? : Option EnumDecl)
    (hen : mut_enumIn p en?) (bw : Option Bool) (nu : Bool) (pat : Pat) :
    PS p md (matchArmPat sty en? bw nu pat) mut_pay := by
  unfold matchArmPat
  refine mut_bind mut_prog fun q hq => ?_
  have hq' : q = p := hq
  subst q
  cases en? with
  | none =>
    dsimp only
    mut_tac
  | some en =>
    have hen' : en ∈ p.enums := hen en rfl
    dsimp only
    mut_tac

/-- `match &x`'s binders, in a function body or a clause body that borrows: shared borrows of
`mut_ok` payload types (S2). -/
theorem mut_matchBindersR {p : Program} {md : Md} (hmd : md.wk = true) {vd? : Option VariantDecl}
    (hv : mut_pay vd?) (sOs : List Nat) (sOwner : Owner) (binders : List (String × Nat)) :
    PS p md (matchBinders (some false) vd? sOs sOwner binders) fun _ => True := by
  have ha : md.isArm = false := by cases md <;> simp_all [Md.wk, Md.isArm]
  unfold matchBinders
  mut_tac
  all_goals exact .inl (okm_ref_intro hmd (okm_of_ok md (mut_raw_ok hv _) (mut_raw_ans _)))

set_option maxHeartbeats 4000000 in
/-- A shared by-borrow `match` of a scrutinee the mode keeps (`hscr`): `match &x` of a local other
than `self` (`mut_matchScrutRef`), in a function body (S2) or a clause body that borrows (decision
3520); `match &*o` (`mut_matchScrutDeref`, S3). -/
theorem mut_chkMatchRef {p : Program} {md : Md} (hmd : md.wk = true) {chk blk : Expr → Check.M Info}
    {l : Nat} {x : Expr} {pats : List Pat} {bodies : List Expr} (hw : FragW4R p)
    (hscr : PS p md (matchScrut chk (some false) x) fun r => okm md r.1 = true)
    (hblk : ∀ e, codeT e = true → MC md e → PS p md (blk e) fun i => okm md i.ty = true)
    (hbs : codesT bodies = true) (hbm : ∀ b ∈ bodies, MC md b) :
    PS p md (chkMatch chk blk l (some false) x pats bodies)
      fun i => okm md i.ty = true := by
  have hmem : ∀ pat body, (pat, body) ∈ pats.zip bodies → codeT body = true :=
    fun pat body ha => mut_exprsT_mem hbs (List.of_mem_zip ha).2
  have ha : md.isArm = false := by cases md <;> simp_all [Md.wk, Md.isArm]
  unfold chkMatch
  refine mut_bind hscr fun r _ => ?_
  obtain ⟨sty, seff, sOs, sOwner, nu⟩ := r
  try dsimp only
  refine mut_bind (mut_matchCover l _ sty pats) fun en? hen => ?_
  split
  · mut_tac
  · refine mut_bind mut_getFlow fun f0 _ => ?_
    try dsimp only
    refine mut_bind (mut_forIn (fun st : Eff × Option (CTy × Owner) × Option Flow × List Nat =>
      mut_joinOK md st.2.1) ?_ ?_) fun st hst => ?_
    · intro x' hx' acc hacc
      obtain ⟨pat, body⟩ := x'
      obtain ⟨eff, joined, jflow, jos⟩ := acc
      try dsimp only at hacc ⊢
      refine mut_bind (mut_matchArmPatB hw sty en? hen _ nu pat) fun vd? hv => ?_
      refine mut_bind_true (mut_modifyFlow _) fun _ => ?_
      refine mut_bind (mut_matchBindersR hmd hv sOs sOwner pat.binders) fun ids _ => ?_
      refine mut_bind (hblk body (hmem _ _ hx') (hbm _ (List.of_mem_zip hx').2)) fun bi hbi => ?_
      refine mut_bind (mut_matchArmEnd ha ids bi body.line) fun os _ => ?_
      refine mut_bind mut_getFlow fun fl _ => ?_
      refine mut_bind (mut_matchFlow l jflow fl) fun jflow' _ => ?_
      refine mut_bind (mut_matchJoin l hacc hbi) fun joined' hj => ?_
      exact mut_pure hj
    · exact mut_joinOK_none
    · obtain ⟨eff, joined, jflow, jos⟩ := st
      try dsimp only at hst ⊢
      mut_tac

/-- The arms of a `match &mut x` are its mode's code. -/
theorem MC_matchMut {md : Md} {l lx : Nat} {y : String} {pats : List Pat} {bodies : List Expr}
    {b : Expr} (h : MC md (.match_ l (some true) (.read lx (.var y)) pats bodies)) (hb : b ∈ bodies) :
    MC md b := by
  refine MCL_mem ⟨fun hs => absurd (h.1 hs) (by simp [bfree]), fun hc => ⟨?_, ?_⟩,
    fun hs => absurd (h.2.2.1 hs) (by simp [bfreeS]), fun bs hb => absurd (h.2.2.2 bs hb) (by simp [armC])⟩ hb
  · have := (h.2.1 hc).1; simp only [codeS1, Bool.and_eq_true] at this; exact this.1.1.2
  · have := (h.2.1 hc).2; simp only [hasGuard, Bool.or_eq_false_iff] at this; exact this.2

/-- The scrutinee of `match &mut x` of a local other than `self`, in a function body or a clause
body that borrows (S2b, decision 3522): the local's type, which the mode keeps. -/
theorem mut_matchScrutMut {p : Program} {md : Md} {chk : Expr → Check.M Info}
    (hum : Check.usesMut p = false) (lx : Nat) (y : String) (hy : y ≠ "self")
    (hb : md.bad y = false) :
    PS p md (matchScrut chk (some true) (.read lx (.var y))) fun r => okm md r.1 = true := by
  unfold matchScrut
  dsimp only
  refine mut_bind mut_prog fun q' hq' => ?_
  have hq'' : q' = p := hq'
  subst q'
  simp only [hum, Bool.false_eq_true, ↓reduceIte]
  refine mut_bind (mut_placeTy_var _ y hy) fun r hr => ?_
  replace hr := okmB_okm hb hr
  mut_tac
  all_goals first | exact hr | exact okm_of_ok _ (by rfl) (by rfl) | exact mut_sharedWrite _ _

/-- A mutable borrow of a type a mode that borrows keeps. -/
theorem okm_refMut_intro {md : Md} (hmd : md.wk = true) {t : CTy} (h : okm md t = true) :
    okm md (.refMut t) = true := by
  cases md <;> first | exact h | simp [Md.wk] at hmd

/-- `match &mut x`'s binders, in a function body or a clause body that borrows: mutable borrows of
`mut_ok` payload types, and their loans (S2b, decision 3522). -/
theorem mut_matchBindersM {p : Program} {md : Md} (hmd : md.wk = true) {vd? : Option VariantDecl}
    (hv : mut_pay vd?) (sOs : List Nat) (sOwner : Owner) (binders : List (String × Nat)) :
    PS p md (matchBinders (some true) vd? sOs sOwner binders) fun _ => True := by
  have ha : md.isArm = false := by cases md <;> simp_all [Md.wk, Md.isArm]
  unfold matchBinders
  mut_tac
  all_goals first
    | exact ha
    | exact .inl (okm_refMut_intro hmd (okm_of_ok md (mut_raw_ok hv _) (mut_raw_ans _)))

set_option maxHeartbeats 4000000 in
/-- `match &mut x` of a local other than `self`, in a function body or a clause body that borrows
(S2b, decision 3522). -/
theorem mut_chkMatchMut {p : Program} {md : Md} (hmd : md.wk = true) {chk blk : Expr → Check.M Info}
    {l lx : Nat} {y : String} {pats : List Pat} {bodies : List Expr} (hw : FragW4R p)
    (hum : Check.usesMut p = false) (hy : y ≠ "self")
    (hblk : ∀ e, codeT e = true → MC md e → PS p md (blk e) fun i => okm md i.ty = true)
    (hbs : codesT bodies = true) (hbm : ∀ b ∈ bodies, MC md b) :
    PS p md (chkMatch chk blk l (some true) (.read lx (.var y)) pats bodies)
      fun i => okm md i.ty = true := by
  have hmem : ∀ pat body, (pat, body) ∈ pats.zip bodies → codeT body = true :=
    fun pat body ha => mut_exprsT_mem hbs (List.of_mem_zip ha).2
  have ha : md.isArm = false := by cases md <;> simp_all [Md.wk, Md.isArm]
  have hb : md.bad y = false := by cases md <;> simp_all [Md.wk, Md.bad]
  unfold chkMatch
  refine mut_bind (mut_matchScrutMut hum lx y hy hb) fun r _ => ?_
  obtain ⟨sty, seff, sOs, sOwner, nu⟩ := r
  try dsimp only
  refine mut_bind (mut_matchCover l _ sty pats) fun en? hen => ?_
  split
  · mut_tac
  · refine mut_bind mut_getFlow fun f0 _ => ?_
    try dsimp only
    refine mut_bind (mut_forIn (fun st : Eff × Option (CTy × Owner) × Option Flow × List Nat =>
      mut_joinOK md st.2.1) ?_ ?_) fun st hst => ?_
    · intro x' hx' acc hacc
      obtain ⟨pat, body⟩ := x'
      obtain ⟨eff, joined, jflow, jos⟩ := acc
      try dsimp only at hacc ⊢
      refine mut_bind (mut_matchArmPatB hw sty en? hen _ nu pat) fun vd? hv => ?_
      refine mut_bind_true (mut_modifyFlow _) fun _ => ?_
      refine mut_bind (mut_matchBindersM hmd hv sOs sOwner pat.binders) fun ids _ => ?_
      refine mut_bind (hblk body (hmem _ _ hx') (hbm _ (List.of_mem_zip hx').2)) fun bi hbi => ?_
      refine mut_bind (mut_matchArmEnd ha ids bi body.line) fun os _ => ?_
      refine mut_bind mut_getFlow fun fl _ => ?_
      refine mut_bind (mut_matchFlow l jflow fl) fun jflow' _ => ?_
      refine mut_bind (mut_matchJoin l hacc hbi) fun joined' hj => ?_
      exact mut_pure hj
    · exact mut_joinOK_none
    · obtain ⟨eff, joined, jflow, jos⟩ := st
      try dsimp only at hst ⊢
      mut_tac

set_option maxHeartbeats 4000000 in
theorem mut_chkVariant {p : Program} {md : Md} {chk : Expr → Check.M Info} {l : Nat} {v : String} {bare : Bool}
    {args : List Expr} (hw : FragW4R p)
    (hchk : ∀ e, codeS1 e = true → MC md e → PS p md (chk e) fun i => okm md i.ty = true)
    (hargs : codesS1 args = true) (hbf : MCL md args) :
    PS p md (chkVariant chk l v bare args) fun i => okm md i.ty = true := by
  have hargOK : ∀ a ∈ args, codeS1 a = true := fun a ha => mut_exprs_mem hargs ha
  have hargBF : ∀ a ∈ args, MC md a := fun a ha => MCL_mem hbf ha
  unfold chkVariant
  refine mut_bind mut_prog fun q hq => ?_
  have hq' : q = p := hq
  subst q
  rcases hvd : variantDecl p v with _ | ⟨en, vd⟩
  · dsimp only
    mut_tac
  · have hm := mut_variantDecl_mem hvd
    have hpay : ∀ t ∈ vd.payload, W2.payloadW2 t = true := (fragR_enum hw en hm.1).2 vd hm.2
    dsimp only
    mut_tac

open Lean Meta Elab Tactic in
/-- `mut_jp` for a join point of any arity (a `do` block's `if` updating `let mut` variables
takes them and the branch's unit): proved once for all its arguments, not inlined. -/
elab "mut_jpN" : tactic => liftMetaTactic fun g => do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``PS 5 do throwError "mut_jpN: not PS"
  let .letE nm t v b _ := (ty.getArg! 3).consumeMData | throwError "mut_jpN: no join point"
  let (ps, α, p, md, Q) := (ty.getAppFn, ty.getArg! 0, ty.getArg! 1, ty.getArg! 2, ty.getArg! 4)
  let act ← inferType (ty.getArg! 3)
  let ok ← forallTelescope t fun xs cod => do
    if xs.isEmpty || cod.hasAnyFVar (fun f => xs.any (·.fvarId! == f)) then return false
    isDefEq cod act
  unless ok do throwError "mut_jpN: not a join point"
  let hTy ← withLocalDeclD nm t fun j => do
    let hjTy ← forallTelescope t fun xs _ => mkForallFVars xs (mkApp5 ps α p md (mkAppN j xs) Q)
    withLocalDeclD `mut_hjp hjTy fun hj => mkForallFVars #[j, hj] (mkApp5 ps α p md (b.instantiate1 j) Q)
  let hvTy ← forallTelescope t fun xs _ => mkForallFVars xs (mkApp5 ps α p md (v.beta xs) Q)
  let h ← mkFreshExprSyntheticOpaqueMVar hTy
  let hv ← mkFreshExprSyntheticOpaqueMVar hvTy
  g.assign (mkApp2 h v hv)
  let (_, g1) ← h.mvarId!.introN 2 [nm, `mut_hjp]
  return [g1, hv.mvarId!]

open Lean Meta Elab Tactic in
/-- A value `have` heading a `PS` goal's action, substituted there alone: `dsimp only` would
inline every join point after it too. -/
elab "mut_have" : tactic => liftMetaTactic fun g => do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``PS 5 do throwError "mut_have: not PS"
  let .letE _ t v b _ := (ty.getArg! 3).consumeMData | throwError "mut_have: no have"
  if (← whnfR t).isForall then throwError "mut_have: a join point"
  let ty' := mkApp5 ty.getAppFn (ty.getArg! 0) (ty.getArg! 1) (ty.getArg! 2) (b.instantiate1 v)
    (ty.getArg! 4)
  return [← g.replaceTargetDefEq ty']

/-- `mut_tac` with `mut_jpN` and `mut_have`, keeping every join point opaque. -/
macro "mut_tacN" : tactic => `(tactic| repeat' (first
      | mut_jpN
      | mut_have
      | (intro _a _h; subst _a)
      | (with_reducible intro)
      | (with_reducible apply mut_bind; with_reducible (first | mut_atomps | mut_atom))
      | (with_reducible refine mut_bind_ty ?_ ?_)
      | (with_reducible refine mut_bind_info ?_ ?_)
      | (with_reducible refine mut_bind_true ?_ ?_)
      | (with_reducible refine mut_pure ?_)
      | (with_reducible apply mut_forIn_true)
      | (with_reducible apply mut_ite)
      | with_reducible mut_mod
      | with_reducible (first | mut_atomps | mut_atom)
      | (with_reducible apply mut_mono; with_reducible (first | mut_atomps | mut_atom))
      | split
      | mut_side
      | (dsimp only)))

/-- `mut_tac` keeping each `if`'s condition (an `abort`'s test of its clause's kind). -/
macro "mut_tacS" : tactic => `(tactic| repeat' (first
      | mut_jp
      | (intro _a _h; subst _a)
      | (with_reducible intro)
      | (with_reducible apply mut_bind; with_reducible (first | mut_atomps | mut_atom))
      | (with_reducible refine mut_bind_ty ?_ ?_)
      | (with_reducible refine mut_bind_info ?_ ?_)
      | (with_reducible refine mut_bind_true ?_ ?_)
      | (with_reducible refine mut_pure ?_)
      | (with_reducible apply mut_forIn_true)
      | (with_reducible refine mut_ite_h (fun _ => ?_) ?_)
      | with_reducible mut_mod
      | with_reducible (first | mut_atomps | mut_atom)
      | (with_reducible apply mut_mono; with_reducible (first | mut_atomps | mut_atom))
      | split
      | mut_side
      | (dsimp only)))

/-- A conjunct of a hypothesis, through its nested conjunctions. -/
syntax "mut_pick " term : tactic
macro_rules | `(tactic| mut_pick $h) => `(tactic| first | exact $h | (have _p := And.left $h; mut_pick _p) | (have _p := And.right $h; mut_pick _p))

-- The `MC` premise of a part, from the whole's (`hbf`).
set_option hygiene false in
macro "mut_mc1" : tactic => `(tactic| (have _x := hbf.1 _h; simp only [bfree, bfreeL, Bool.and_eq_true, Bool.false_eq_true, and_false, false_and] at _x <;> mut_pick _x))
set_option hygiene false in
macro "mut_mc2" : tactic => `(tactic| (have _x := hbf.2.1 _h; simp only [codeS1, codesS1, hasGuard, hasGuardL, Bool.and_eq_true, Bool.or_eq_false_iff, Bool.true_eq_false, Bool.false_eq_true, Bool.or_true, Bool.true_or, and_false, false_and] at _x <;> (refine ⟨?_, ?_⟩ <;> mut_pick _x)))
set_option hygiene false in
macro "mut_mc3" : tactic => `(tactic| (have _x := hbf.2.2.1 _h; simp only [bfreeS, bfreeSL, Bool.and_eq_true, Bool.false_eq_true, and_false, false_and] at _x <;> mut_pick _x))
set_option hygiene false in
macro "mut_mc4" : tactic => `(tactic| (have _x := hbf.2.2.2 _bs _h; simp only [armC, armCL, Bool.and_eq_true, Bool.false_eq_true, and_false, false_and] at _x <;> mut_pick _x))
set_option hygiene false in
macro_rules | `(tactic| mut_side) => `(tactic| (refine ⟨fun _h => ?_, fun _h => ?_, fun _h => ?_, fun _bs _h => ?_⟩; mut_mc1; mut_mc2; mut_mc3; mut_mc4))
macro_rules | `(tactic| mut_side) => `(tactic| exact ⟨fun _ => rfl, fun _ h => by cases h⟩)
set_option hygiene false in
macro_rules | `(tactic| mut_side) => `(tactic| exact MC_of_bfree hbc (Md.gok_of_strict hmd))
set_option hygiene false in
macro_rules | `(tactic| mut_side) => `(tactic| exact MC_of_bfree (mut_finbody_bf hh hfb) (Md.gok_of_strict hmd))
macro_rules | `(tactic| mut_side) => `(tactic| exact Md.isArm_of_strict ‹_›)
macro_rules | `(tactic| mut_side) => `(tactic| exact Md.bad_of_isArm ‹_› _)
macro_rules | `(tactic| mut_side) => `(tactic| exact fun _ => rfl)
macro_rules | `(tactic| mut_side) => `(tactic| exact bfree_w2 _ ‹_›)
macro_rules | `(tactic| mut_side) => `(tactic| exact okm_strict ‹Md.strict _ = true› ‹_›)
macro_rules | `(tactic| mut_side) => `(tactic| exact ⟨fun _ => okm_strict ‹Md.strict _ = true› ‹_›, fun _ h => mut_abortTy h ‹_›⟩)
set_option hygiene false in
macro_rules | `(tactic| mut_side) => `(tactic| exact ⟨fun h => absurd (htl.symm.trans h) (by decide), fun _ h => mut_abortTy h ‹_›⟩)
macro_rules | `(tactic| mut_side) => `(tactic| exact MCL_nil)
macro_rules | `(tactic| mut_side) => `(tactic| (refine okm_of_ok' ‹_› ?_; mut_side))
macro_rules | `(tactic| mut_side) => `(tactic| (refine Or.inr ?_; mut_side))

theorem mut_ok_err : mut_ok .err = true := rfl

-- `abort` records the error type when the value's owners escape a region (S6 R5).
macro_rules
  | `(tactic| mut_mod) => `(tactic| (apply mut_modify; intro _ hs; exact ⟨hs.prog, hs.known, hs.reached, hs.locals, hs.clause, hs.hint, fun _t _ht => (List.mem_append.1 _ht).elim (hs.abortTys _t) (fun _h _ => (List.mem_singleton.1 _h) ▸ mut_ok_err)⟩))

theorem mut_finRelease {p : Program} {md : Md} (q t os l) : PS p md (finRelease q t os l) fun _ => True := by
  unfold finRelease; mut_tac
mut_register mut_finRelease

set_option hygiene false in
/-- `mut_tac`, rewriting the S6 R5 helpers that return a value by their `_free` forms (`hum`)
where the program is read: a refined program uses no region (`usesMut_false`). -/
macro "mut_tacR" : tactic => `(tactic| repeat' (first
      | mut_jp
      | (intro _a _h; subst _a; try simp only [Check.letAnn_free hum, Check.brandOwner_free hum,
          Check.letRegionEnd_free hum, Check.callTypes_free hum, Check.performTy_free hum,
          Check.storeTy_free hum, pure_bind])
      | (with_reducible intro)
      | (with_reducible apply mut_bind; with_reducible (first | mut_atomps | mut_atom))
      | (with_reducible refine mut_bind_ty ?_ ?_)
      | (with_reducible refine mut_bind_info ?_ ?_)
      | (with_reducible refine mut_bind_true ?_ ?_)
      | (with_reducible refine mut_pure ?_)
      | (with_reducible apply mut_forIn_true)
      | (with_reducible apply mut_ite)
      | with_reducible mut_mod
      | with_reducible (first | mut_atomps | mut_atom)
      | (with_reducible apply mut_mono; with_reducible (first | mut_atomps | mut_atom))
      | split
      | mut_side
      | (dsimp only)))

/-! ## S3: a suspending clause's body (`sus`) and the arms of its `match &*o` (`arm`) -/

section
variable {p : Program}

theorem psx_of_psat {α} {md md' : Md} {m : Check.M α} {Q : α → Prop}
    (h : ∀ s, MI p md s → PSat p md' s m Q) : PSX p md md' m Q := h

theorem pushScope_run (s : St) (sc : List (String × Binding)) :
    (pushScope sc).run s = ((), { s with ctx := { s.ctx with scopes := sc :: s.ctx.scopes } }) := rfl

/-- An arm's scope pushed: its binders' names may be bound to payload borrows (`arm`). -/
theorem MI_sus_arm {pr : Bool} {bs : List String} {d : Nat} {s : St} (hs : MI p (.sus pr) s)
    (hd : s.ctx.scopes.length = d) :
    MI p (.arm pr bs d (d + 1)) { s with ctx := { s.ctx with scopes := [] :: s.ctx.scopes } } := by
  obtain ⟨⟨_, h2⟩, h3, h4, h5⟩ := hs.clause
  have h5' : ScopeOK (.sus pr) s.ctx.scopes s.ctx.locals := h5
  refine ⟨hs.prog, hs.known, hs.reached, mutLocals_scp hs.locals rfl rfl _ rfl,
    ⟨⟨fun e => (by cases e), h2⟩, h3, h4, ?_⟩,
    hs.hint, hs.abortTys⟩
  dsimp only [ScpOK']
  refine ⟨fun sc hsc b hb id hid => ?_, by simp [hd], by omega, fun sc hsc b hb id hid => ?_⟩
  · rcases List.mem_cons.mp hsc with rfl | hsc
    · cases hb
    · obtain ⟨k1, k2 | k2⟩ := h5' sc hsc b hb id hid
      · exact ⟨k1, .inl k2⟩
      · simp [Md.bad] at k2
  · have e : ([] :: s.ctx.scopes).drop (d + 1 - d) = s.ctx.scopes := by
      rw [show d + 1 - d = 1 by omega]; rfl
    rw [e] at hsc
    obtain ⟨-, k2 | k2⟩ := h5' sc hsc b hb id hid
    · exact k2
    · simp [Md.bad] at k2

/-- An arm's scope popped: the suspending body's scopes, which bind `mut_ok` locals. -/
theorem MI_arm_sus {pr : Bool} {bs : List String} {d : Nat} {s : St} {sc : List (String × Binding)}
    {rest : List (List (String × Binding))} (hs : MI p (.arm pr bs d (d + 1)) s)
    (e : s.ctx.scopes = sc :: rest) :
    MI p (.sus pr) { s with ctx := { s.ctx with scopes := rest } } := by
  obtain ⟨⟨_, h2⟩, h3, h4, h5⟩ := hs.clause
  obtain ⟨h5a, -, -, h5d⟩ := (h5 : ScpOK' (.arm pr bs d (d + 1)) s.ctx.scopes s.ctx.locals)
  refine ⟨hs.prog, hs.known, hs.reached, mutLocals_scp hs.locals rfl rfl _ rfl,
    ⟨⟨fun e => (by cases e), h2⟩, h3, h4, ?_⟩,
    hs.hint, hs.abortTys⟩
  have e2 : s.ctx.scopes.drop (d + 1 - d) = rest := by rw [show d + 1 - d = 1 by omega, e]; rfl
  intro sc' hsc b hb id hid
  rw [← e2] at hsc
  exact ⟨(h5a sc' (List.mem_of_mem_drop hsc) b hb id hid).1, .inl (h5d sc' hsc b hb id hid)⟩

/-- A scope pushed in an arm. -/
theorem MI_arm_push {pr : Bool} {bs : List String} {d L : Nat} {s : St} (hs : MI p (.arm pr bs d L) s) :
    MI p (.arm pr bs d (L + 1)) { s with ctx := { s.ctx with scopes := [] :: s.ctx.scopes } } := by
  obtain ⟨⟨_, h2⟩, h3, h4, h5⟩ := hs.clause
  obtain ⟨h5a, h5b, h5c, h5d⟩ := (h5 : ScpOK' (.arm pr bs d L) s.ctx.scopes s.ctx.locals)
  refine ⟨hs.prog, hs.known, hs.reached, mutLocals_scp hs.locals rfl rfl _ rfl,
    ⟨⟨fun e => (by cases e), h2⟩, h3, h4, ?_⟩,
    hs.hint, hs.abortTys⟩
  dsimp only [ScpOK']
  refine ⟨fun sc hsc b hb id hid => ?_, by simp [h5b], by omega, ?_⟩
  · rcases List.mem_cons.mp hsc with rfl | hsc
    · cases hb
    · exact h5a sc hsc b hb id hid
  · have e : ([] :: s.ctx.scopes).drop (L + 1 - d) = s.ctx.scopes.drop (L - d) := by
      rw [show L + 1 - d = (L - d) + 1 by omega]; rfl
    rw [e]; exact h5d

/-- A scope popped in an arm, above the arm's own. -/
theorem MI_arm_pop {pr : Bool} {bs : List String} {d L : Nat} {s : St} {sc : List (String × Binding)}
    {rest : List (List (String × Binding))} (hs : MI p (.arm pr bs d (L + 1)) s)
    (e : s.ctx.scopes = sc :: rest) (hdL : d < L) :
    MI p (.arm pr bs d L) { s with ctx := { s.ctx with scopes := rest } } := by
  obtain ⟨⟨_, h2⟩, h3, h4, h5⟩ := hs.clause
  obtain ⟨h5a, h5b, -, h5d⟩ := (h5 : ScpOK' (.arm pr bs d (L + 1)) s.ctx.scopes s.ctx.locals)
  refine ⟨hs.prog, hs.known, hs.reached, mutLocals_scp hs.locals rfl rfl _ rfl,
    ⟨⟨fun e => (by cases e), h2⟩, h3, h4, ?_⟩,
    hs.hint, hs.abortTys⟩
  dsimp only [ScpOK']
  rw [e] at h5a h5b h5d
  refine ⟨fun sc' hsc b hb id hid => h5a sc' (List.mem_cons_of_mem _ hsc) b hb id hid,
    by simpa using h5b, hdL, ?_⟩
  have e2 : (sc :: rest).drop (L + 1 - d) = rest.drop (L - d) := by
    rw [show L + 1 - d = (L - d) + 1 by omega]; rfl
  rw [e2] at h5d; exact h5d

/-- `popScope` across a change of mode the popped state allows. -/
theorem mut_popScope_x {md md' : Md}
    (h : ∀ s sc rest, MI p md s → s.ctx.scopes = sc :: rest →
      MI p md' { s with ctx := { s.ctx with scopes := rest } })
    (hne : ∀ s, MI p md s → s.ctx.scopes ≠ []) : PSX p md md' popScope fun _ => True := by
  refine psx_of_psat fun s hs => ?_
  unfold popScope
  rw [psat_bind, getCtx_run]
  dsimp only
  split
  · rename_i sc rest e
    rw [psat_bind, modifyCtx_run]
    exact ⟨h s sc rest hs e, trivial⟩
  · rename_i e; exact absurd e (hne s hs)

theorem arm_ne {pr : Bool} {bs : List String} {d L : Nat} {s : St} (hs : MI p (.arm pr bs d L) s) :
    s.ctx.scopes ≠ [] := by
  obtain ⟨-, h5b, h5c, -⟩ := (hs.clause.2.2.2 : ScpOK' (.arm pr bs d L) s.ctx.scopes s.ctx.locals)
  intro e; rw [e] at h5b; simp at h5b; omega

/-- `endScope` across a change of mode the popped state allows. -/
theorem mut_endScope_x {md md' : Md}
    (h : ∀ s sc rest, MI p md s → s.ctx.scopes = sc :: rest →
      MI p md' { s with ctx := { s.ctx with scopes := rest } })
    (hne : ∀ s, MI p md s → s.ctx.scopes ≠ []) : PSX p md md' endScope fun _ => True := by
  unfold endScope
  exact psx_bind (mut_popScope_x h hne) fun _ _ => PS.x (by mut_tac)

theorem mut_endScope_arm {pr : Bool} {bs : List String} {d L : Nat} (hdL : d < L) :
    PSX p (.arm pr bs d (L + 1)) (.arm pr bs d L) endScope fun _ => True :=
  mut_endScope_x (fun _ _ _ hs e => MI_arm_pop hs e hdL) fun _ hs => arm_ne hs

theorem mut_endScope_sus {pr : Bool} {bs : List String} {d : Nat} :
    PSX p (.arm pr bs d (d + 1)) (.sus pr) endScope fun _ => True :=
  mut_endScope_x (fun _ _ _ hs e => MI_arm_sus hs e) fun _ hs => arm_ne hs

theorem mut_pushScope_arm {pr : Bool} {bs : List String} {d L : Nat} :
    PSX p (.arm pr bs d L) (.arm pr bs d (L + 1)) (pushScope []) fun _ => True :=
  fun _s hs => ⟨MI_arm_push hs, trivial⟩

/-- A scope pushed in an arm, the rest of the code to its end. -/
theorem ps_push_arm {β} {pr : Bool} {bs : List String} {d L : Nat} {k : Unit → Check.M β}
    {Q : β → Prop} (h : PSX p (.arm pr bs d (L + 1)) (.arm pr bs d L) (k ()) Q) :
    PS p (.arm pr bs d L) (pushScope [] >>= k) Q :=
  psx_bind mut_pushScope_arm fun _ _ => h

/-- `armC` code is an arm's code. -/
theorem MC_arm {pr : Bool} {bs : List String} {d L : Nat} {e : Expr} (h : armC bs e = true) :
    MC (.arm pr bs d L) e :=
  ⟨fun h' => (by cases h'), fun h' => (by cases h'), fun h' => (by cases h'),
    fun bs' h' => (by cases h'; exact h)⟩

theorem ps_arm_dL {α} {pr : Bool} {bs : List String} {d L : Nat} {m : Check.M α} {Q : α → Prop}
    (h : d < L → PS p (.arm pr bs d L) m Q) : PS p (.arm pr bs d L) m Q := fun s hs =>
  h (hs.clause.2.2.2 : ScpOK' (.arm pr bs d L) s.ctx.scopes s.ctx.locals).2.2.1 s hs

end
/-- The expression checker's mutual block at fuel `n`, in each mode (`Md`) on its code (`MC`):
`bfree` code outside a function body (S1b); a clause body that borrows (decision 3520) in a mode
`cl` from its entry to its restore, where its locals may carry the error type behind a borrow
and its value is not the answer. -/
def MutChk (p : Program) (n : Nat) : Prop :=
    (∀ md e, codeT e = true → MC md e → PS p md (chkExpr n e) fun i => okm md i.ty = true) ∧
    (∀ md b e, codeT e = true → MC md e → PS p md (chkChain n b e) fun i => okm md i.ty = true) ∧
    (∀ md e, codeT e = true → MC md e → PS p md (chkBlock n e) fun i => okm md i.ty = true) ∧
    (∀ md a args c d, codesS1 args = true → MCL md args →
      PS p md (chkArgs n a args c d) fun r => ∀ t ∈ r.2.1, okm md t = true) ∧
    (∀ md e, codeT e = true → MC md e → PS p md (chkKind n e) fun i => okm md i.ty = true) ∧
    (∀ md l c h cs as b, md.isArm = false → codesS1 as = true → MCL md as → codeS1 b = true → MC md b →
      PS p md (chkWith n l c h cs as b) fun i => okm md i.ty = true) ∧
    (∀ md h ed i w r effs, md.strict = true → mut_hd h → (∀ od ∈ ed.ops, mut_op od) →
      mut_ok w = true → PS p md (chkClauses n h ed i w r effs) fun _ => True) ∧
    (∀ md h cl op i w r o, md.strict = true → mut_hd h → cl ∈ h.clauses → mut_op op →
      mut_ok w = true → PS p md (chkClause n h cl op i w r o) fun c =>
        (isTailLike cl.kind = false → mut_ok c.ty = true) ∧
          ∀ t, c.abortTy = some t → mut_ok t = true) ∧
    (∀ md h fb info i w r, md.strict = true → mut_hd h → h.finBody = some fb → mut_ok w = true →
      PS p md (chkFinally n h fb info i w r) fun _ => True) ∧
    (∀ md h i sg, md.strict = true → mut_hd h → PS p md (precheck n h i sg) fun _ => True)

set_option maxHeartbeats 4000000 in
theorem mut_chk_zero {p : Program} : MutChk p 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    first
    | (rw [chkExpr]; mut_tac) | (rw [chkChain]; mut_tac) | (rw [chkBlock]; mut_tac)
    | (rw [chkArgs]; mut_tac) | (rw [chkKind]; mut_tac) | (rw [chkWith]; mut_tac)
    | (rw [chkClauses]; mut_tac) | (rw [chkClause]; mut_tac) | (rw [chkFinally]; mut_tac)
    | (rw [precheck]; mut_tac)
section
variable {p : Program} {md md2 : Md} {α β : Type}

theorem psx_bind_ps {x : Check.M α} {f : α → Check.M β} {Q1 : α → Prop} {Q : β → Prop}
    (hx : PS p md x Q1) (hf : ∀ a, Q1 a → PSX p md md2 (f a) Q) : PSX p md md2 (x >>= f) Q :=
  psx_bind (PS.x hx) hf

theorem psx_bind_true {x : Check.M α} {f : α → Check.M β} {Q : β → Prop}
    (hx : PS p md x fun _ => True) (hf : ∀ a, PSX p md md2 (f a) Q) : PSX p md md2 (x >>= f) Q :=
  psx_bind (PS.x hx) fun a _ => hf a

theorem psx_bind_ty {x : Check.M CTy} {f : CTy → Check.M β} {Q : β → Prop}
    (hx : PS p md x fun t => okm md t = true) (hf : ∀ a, okm md a = true → PSX p md md2 (f a) Q) :
    PSX p md md2 (x >>= f) Q := psx_bind (PS.x hx) hf

theorem psx_bind_info {x : Check.M Info} {f : Info → Check.M β} {Q : β → Prop}
    (hx : PS p md x fun i => okm md i.ty = true) (hf : ∀ a, okm md a.ty = true → PSX p md md2 (f a) Q) :
    PSX p md md2 (x >>= f) Q := psx_bind (PS.x hx) hf

end

open Lean Meta Elab Tactic in
/-- `mut_jpN` for a `PSX` goal (a clause body that borrows, between its entry and its restore). -/
elab "mutx_jpN" : tactic => liftMetaTactic fun g => do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``PSX 6 do throwError "mutx_jpN: not PSX"
  let .letE nm t v b _ := (ty.getArg! 4).consumeMData | throwError "mutx_jpN: no join point"
  let (ps, α, p, md, md', Q) :=
    (ty.getAppFn, ty.getArg! 0, ty.getArg! 1, ty.getArg! 2, ty.getArg! 3, ty.getArg! 5)
  let act ← inferType (ty.getArg! 4)
  let ok ← forallTelescope t fun xs cod => do
    if xs.isEmpty || cod.hasAnyFVar (fun f => xs.any (·.fvarId! == f)) then return false
    isDefEq cod act
  unless ok do throwError "mutx_jpN: not a join point"
  let hTy ← withLocalDeclD nm t fun j => do
    let hjTy ← forallTelescope t fun xs _ => mkForallFVars xs (mkApp6 ps α p md md' (mkAppN j xs) Q)
    withLocalDeclD `mut_hjp hjTy fun hj =>
      mkForallFVars #[j, hj] (mkApp6 ps α p md md' (b.instantiate1 j) Q)
  let hvTy ← forallTelescope t fun xs _ => mkForallFVars xs (mkApp6 ps α p md md' (v.beta xs) Q)
  let h ← mkFreshExprSyntheticOpaqueMVar hTy
  let hv ← mkFreshExprSyntheticOpaqueMVar hvTy
  g.assign (mkApp2 h v hv)
  let (_, g1) ← h.mvarId!.introN 2 [nm, `mut_hjp]
  return [g1, hv.mvarId!]

open Lean Meta Elab Tactic in
/-- `mut_have` for a `PSX` goal. -/
elab "mutx_have" : tactic => liftMetaTactic fun g => do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``PSX 6 do throwError "mutx_have: not PSX"
  let .letE _ t v b _ := (ty.getArg! 4).consumeMData | throwError "mutx_have: no have"
  if (← whnfR t).isForall then throwError "mutx_have: a join point"
  let ty' := mkApp6 ty.getAppFn (ty.getArg! 0) (ty.getArg! 1) (ty.getArg! 2) (ty.getArg! 3)
    (b.instantiate1 v) (ty.getArg! 5)
  return [← g.replaceTargetDefEq ty']

/-- `mut_tacN` across a clause body that borrows: each action before the clause's restore in the
clause's mode, the restore back to the mode the clause was entered from (`mut_restoreUnit_x`). -/
macro "mutx_tac" : tactic => `(tactic| repeat' (first
      | mutx_jpN
      | mutx_have
      | mut_jpN
      | mut_have
      | (intro _a _h; subst _a)
      | (with_reducible intro)
      | (with_reducible refine ps_push_arm ?_)
      | (with_reducible refine psx_bind (mut_restoreUnit_x ?_ ?_) fun _ _ => PS.x ?_)
      | (with_reducible refine psx_bind (mut_endScope_arm (by assumption)) fun _ _ => PS.x ?_)
      | (with_reducible refine psx_bind mut_endScope_sus fun _ _ => PS.x ?_)
      | (with_reducible apply psx_bind_ps; with_reducible (first | mut_atomps | mut_atom))
      | (with_reducible refine psx_bind_ty ?_ ?_)
      | (with_reducible refine psx_bind_info ?_ ?_)
      | (with_reducible refine psx_bind_true ?_ ?_)
      | (with_reducible apply mut_bind; with_reducible (first | mut_atomps | mut_atom))
      | (with_reducible refine mut_bind_ty ?_ ?_)
      | (with_reducible refine mut_bind_info ?_ ?_)
      | (with_reducible refine mut_bind_true ?_ ?_)
      | (with_reducible refine mut_pure ?_)
      | (with_reducible apply mut_forIn_true)
      | (with_reducible apply mut_ite)
      | with_reducible mut_mod
      | with_reducible (first | mut_atomps | mut_atom)
      | (with_reducible apply mut_mono; with_reducible (first | mut_atomps | mut_atom))
      | split
      | mut_side
      | (dsimp only)))

set_option hygiene false in
/-- `mutx_tac`, rewriting the S6 R5 helpers by their `_free` forms (`hum`), as `mut_tacR`. -/
macro "mutx_tacR" : tactic => `(tactic| repeat' (first
      | mutx_jpN
      | mutx_have
      | mut_jpN
      | mut_have
      | (intro _a _h; subst _a; try simp only [Check.letAnn_free hum, Check.brandOwner_free hum,
          Check.letRegionEnd_free hum, Check.callTypes_free hum, Check.performTy_free hum,
          Check.storeTy_free hum, pure_bind])
      | (with_reducible intro)
      | (with_reducible refine ps_push_arm ?_)
      | (with_reducible refine psx_bind (mut_restoreUnit_x ?_ ?_) fun _ _ => PS.x ?_)
      | (with_reducible refine psx_bind (mut_endScope_arm (by assumption)) fun _ _ => PS.x ?_)
      | (with_reducible refine psx_bind mut_endScope_sus fun _ _ => PS.x ?_)
      | (with_reducible apply psx_bind_ps; with_reducible (first | mut_atomps | mut_atom))
      | (with_reducible refine psx_bind_ty ?_ ?_)
      | (with_reducible refine psx_bind_info ?_ ?_)
      | (with_reducible refine psx_bind_true ?_ ?_)
      | (with_reducible apply mut_bind; with_reducible (first | mut_atomps | mut_atom))
      | (with_reducible refine mut_bind_ty ?_ ?_)
      | (with_reducible refine mut_bind_info ?_ ?_)
      | (with_reducible refine mut_bind_true ?_ ?_)
      | (with_reducible refine mut_pure ?_)
      | (with_reducible apply mut_forIn_true)
      | (with_reducible apply mut_ite)
      | with_reducible mut_mod
      | with_reducible (first | mut_atomps | mut_atom)
      | (with_reducible apply mut_mono; with_reducible (first | mut_atomps | mut_atom))
      | split
      | mut_side
      | (dsimp only)))

section
variable {p : Program}

theorem psat_of_psx {α} {md md' : Md} {s : St} {m : Check.M α} {Q : α → Prop}
    (h : PSX p md md' m Q) (hs : MI p md s) : PSat p md' s m Q := h s hs

theorem mut_rk_raw {vd? : Option VariantDecl} (hv : mut_pay vd?) (j : Nat) :
    mut_rk (.ref (((vd?.bind (·.payload[j]?)).map CTy.of).getD .err)) = true := by
  show (mut_ok (((vd?.bind (·.payload[j]?)).map CTy.of).getD .err) &&
    !(((vd?.bind (·.payload[j]?)).map CTy.of).getD .err).isAnswer) = true
  rw [mut_raw_ok hv j, mut_raw_ans j]
  rfl

macro_rules | `(tactic| mut_side) => `(tactic| exact Or.inr ⟨‹_›, mut_rk_raw ‹_› _⟩)

/-- `match &*o`'s binders (S3): the arm's scope, in mode `arm`, whose binders are bound to shared
borrows of payloads (`mut_rk`, the error type where the pattern names no payload). -/
theorem mut_matchBinders_sus {pr : Bool} {vd? : Option VariantDecl} (hv : mut_pay vd?)
    (sOs : List Nat) (sOwner : Owner) (binders : List (String × Nat)) (s : St)
    (hs : MI p (.sus pr) s) :
    PSat p (.arm pr (binders.map (·.1)) s.ctx.scopes.length (s.ctx.scopes.length + 1)) s
      (matchBinders (some false) vd? sOs sOwner binders) fun _ => True := by
  unfold matchBinders
  rw [psat_bind, prog_run, psat_bind, pushScope_run]
  dsimp only
  refine psat_of_ps ?_ (MI_sus_arm hs rfl)
  refine mut_bind (mut_forIn_true fun a ha acc => ?_) fun _ _ => mut_pure trivial
  obtain ⟨b, bl⟩ := a
  have hb : (Md.arm pr (binders.map (·.1)) s.ctx.scopes.length (s.ctx.scopes.length + 1)).bad b = true := by
    simp only [Md.bad, List.contains_iff_mem, List.mem_map]
    exact ⟨(b, bl), ha, rfl⟩
  dsimp only
  mut_tac

/-- The end of an arm of `match &*o`: back to the suspending body's scopes. -/
theorem mut_matchArmEnd_sus {pr : Bool} {bs : List String} {d : Nat} (ids : List Nat) (bi : Info)
    (line : Nat) : PSX p (.arm pr bs d (d + 1)) (.sus pr) (matchArmEnd ids bi line) fun _ => True := by
  unfold matchArmEnd
  mutx_tac

theorem armCs_mem : ∀ {pats : List Pat} {bodies : List Expr} {pat : Pat} {body : Expr},
    armCs pats bodies = true → (pat, body) ∈ pats.zip bodies → armC (pat.binders.map (·.1)) body = true
  | pat' :: pats, b :: bodies, pat, body, h, hm => by
    simp only [armCs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with e | hm
    · cases e; exact h.1
    · exact armCs_mem h.2 hm
  | [], _, _, _, _, hm | _ :: _, [], _, _, _, hm => by simp at hm

set_option maxHeartbeats 4000000 in
/-- `match &*o` in a suspending clause's body (S3): each arm runs in mode `arm` from its binders'
scope on to its end, its value a type the body keeps. -/
theorem mut_chkMatchSus {pr : Bool} {chk blk : Expr → Check.M Info} (hw : FragW4R p) {l lx : Nat}
    {o : String} {pats : List Pat} {bodies : List Expr} (hum : Check.usesMut p = false) (ho : o ≠ "self")
    (hblk : ∀ bs d L e, codeT e = true → armC bs e = true →
      PS p (.arm pr bs d L) (blk e) fun i => okm (.arm pr bs d L) i.ty = true)
    (hbs : codesT bodies = true) (harms : armCs pats bodies = true) :
    PS p (.sus pr) (chkMatch chk blk l (some false) (.read lx (.deref (.var o))) pats bodies)
      fun i => okm (.sus pr) i.ty = true := by
  have hmem : ∀ pat body, (pat, body) ∈ pats.zip bodies → codeT body = true :=
    fun pat body ha => mut_exprsT_mem hbs (List.of_mem_zip ha).2
  unfold chkMatch
  refine mut_bind (mut_matchScrutDeref hum lx o ho) fun r _ => ?_
  obtain ⟨sty, seff, sOs, sOwner, nu⟩ := r
  try dsimp only
  refine mut_bind (mut_matchCover l _ sty pats) fun en? hen => ?_
  split
  · mut_tac
  · refine mut_bind mut_getFlow fun f0 _ => ?_
    try dsimp only
    refine mut_bind (mut_forIn (fun st : Eff × Option (CTy × Owner) × Option Flow × List Nat =>
      mut_joinOK (.sus pr) st.2.1) ?_ ?_) fun st hst => ?_
    · intro x' hx' acc hacc
      obtain ⟨pat, body⟩ := x'
      obtain ⟨eff, joined, jflow, jos⟩ := acc
      try dsimp only at hacc ⊢
      refine mut_bind (mut_matchArmPatB hw sty en? hen _ nu pat) fun vd? hv => ?_
      refine mut_bind_true (mut_modifyFlow _) fun _ => ?_
      refine ps_of_psat fun s hs => ?_
      rw [psat_bind]
      refine psat_of_psx ?_ (mut_matchBinders_sus hv sOs sOwner pat.binders s hs).1
      refine psx_bind_ps (hblk _ _ _ body (hmem _ _ hx') (armCs_mem harms hx')) fun bi hbi => ?_
      refine psx_bind (mut_matchArmEnd_sus _ bi body.line) fun os _ => PS.x ?_
      refine mut_bind mut_getFlow fun fl _ => ?_
      refine mut_bind (mut_matchFlow l jflow fl) fun jflow' _ => ?_
      refine mut_bind (mut_matchJoin l hacc hbi) fun joined' hj => ?_
      exact mut_pure hj
    · exact mut_joinOK_none
    · obtain ⟨eff, joined, jflow, jos⟩ := st
      try dsimp only at hst ⊢
      mut_tac

end

section
variable {p : Program} {n : Nat} (ih : MutChk p n)
include ih

set_option maxHeartbeats 4000000 in
theorem mut_chkExpr_succ (md e) (he : codeT e = true) (hbf : MC md e) :
    PS p md (chkExpr (n + 1) e) fun i => okm md i.ty = true := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := ih
  rw [chkExpr]; mut_tac

set_option maxHeartbeats 4000000 in
theorem mut_chkChain_succ (md b e) (he : codeT e = true) (hbf : MC md e) :
    PS p md (chkChain (n + 1) b e) fun i => okm md i.ty = true := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := ih
  rw [chkChain]; mut_tac

set_option maxHeartbeats 4000000 in
theorem mut_chkBlock_succ (md e) (he : codeT e = true) (hbf : MC md e) :
    PS p md (chkBlock (n + 1) e) fun i => okm md i.ty = true := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := ih
  rw [chkBlock]; mut_tac

set_option maxHeartbeats 4000000 in
theorem mut_chkArgs_succ (md a args c d) (ha : codesS1 args = true) (hbf : MCL md args) :
    PS p md (chkArgs (n + 1) a args c d) fun r => ∀ t ∈ r.2.1, okm md t = true := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := ih
  rw [chkArgs]
  refine mut_ite (mut_bind_true (mut_err _ _) fun _ => ?_) ?_
  all_goals
    dsimp only
    refine mut_bind_true mut_takeFooting fun _ => ?_
    refine mut_bind mut_getCtx fun _ _ => ?_
    refine mut_bind (mut_forIn (fun acc : Eff × List CTy × List (List Nat) × List Owner × List Expr =>
      ∀ t ∈ acc.2.1, okm md t = true) ?_ ?_) fun acc hacc => ?_
    · intro x hx acc hacc
      have hxw := mut_exprs_mem ha hx
      refine mut_bind_true (mut_markFooted _ _) fun _ => ?_
      refine mut_bind (mut_withLater _ (i1 md _ (codeT_of_code _ hxw) (MCL_mem hbf hx)))
        fun i hi => ?_
      refine mut_bind_true (mut_argShape _ _) fun _ => ?_
      refine mut_bind_true (mut_hold _ _ hi) fun _ => mut_pure fun t ht => ?_
      simp only [ForInStep.value, List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · exact hacc t ht
      · exact hi
    · simp
    · mut_tac
      all_goals (rename_i ht; exact hacc _ ht)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
/-- An arm of `match &*o` (S3): deref reads, bound by `let` (a scope of its own, `L + 1` deep) or
dropped, ending in `resume k(v)` or `cancel k` of names no binder is. -/
theorem mut_chkKind_arm (hum : Check.usesMut p = false) (pr bs d L e) (he : codeT e = true)
    (ha : armC bs e = true) :
    PS p (.arm pr bs d L) (chkKind (n + 1) e) fun i => okm (.arm pr bs d L) i.ty = true := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := ih
  have hbf : MC (.arm pr bs d L) e := MC_arm ha
  cases e
  case read l q =>
    cases q with
    | var y =>
      have hb : (Md.arm pr bs d L).bad y = false := by simpa [armC, Md.bad] using ha
      rw [chkKind]; dsimp only; mut_tac
      -- the copy's reborrow keeps the read's type (`mut_copyReborrow`)
      all_goals (rename_i h; rw [h]; assumption)
    | deref q => exact mut_readDeref hum n l q (by simpa [armC] using ha)
    | _ => simp [armC] at ha
  case let_ l x ann a b =>
    have hann : ann.all W2.tyW2 = true := by simp only [armC, Bool.and_eq_true] at ha; exact ha.1.1.1
    have hma : MC (.arm pr bs d L) a :=
      MC_arm (by simp only [armC, Bool.and_eq_true] at ha; exact ha.1.2)
    have hmb : MC (.arm pr bs d (L + 1)) b :=
      MC_arm (by simp only [armC, Bool.and_eq_true] at ha; exact ha.2)
    simp only [codeT, Bool.and_eq_true] at he
    obtain ⟨⟨h1, h2⟩, h3⟩ := he
    refine ps_arm_dL fun hdL => ?_
    rw [chkKind]; dsimp only
    mutx_tacR
  case resume l k v =>
    have hk : (Md.arm pr bs d L).bad k = false := by
      simp only [armC, Bool.and_eq_true, Bool.not_eq_true'] at ha; simpa [Md.bad] using ha.1.1
    simp only [codeT] at he
    rw [chkKind]; dsimp only
    mut_tac
  case cancel l k =>
    rw [chkKind]; dsimp only
    mut_tac
  case seq l a b =>
    simp only [codeT, Bool.and_eq_true] at he
    obtain ⟨h1, h2⟩ := he
    rw [chkKind]; dsimp only
    mut_tac
  case unit l => rw [chkKind]; dsimp only; mut_tac
  case int l v => rw [chkKind]; dsimp only; mut_tac
  case bool l v => rw [chkKind]; dsimp only; mut_tac
  all_goals simp [armC] at ha

/-- Weir's check of a `self.f` read keeps the muted invariant and gives a checkable type: a field
of the clause context, the handler's, of a W₄ type (`mut_cl`, from `mut_hd`). -/
theorem mut_readSelfField (hw : FragW4R p) (hd : DeclW3 p) (md l f)
    (_hbf : MC md (.read l (.selfField f))) (_harm : md.isArm = false) :
    PS p md (chkKind (n + 1) (.read l (.selfField f))) fun i => okm md i.ty = true := by
  rw [chkKind]
  refine mut_bind mut_prog fun q hq => ?_
  subst hq
  dsimp only
  refine mut_bind (mut_placeTy_selfField hw l f) fun r hr => ?_
  obtain ⟨t, b⟩ := r
  dsimp only at hr ⊢
  have hrest : PS q md (do
      let o ← readOrigins (Place.selfField f)
      let w ← placeOwner (Place.selfField f)
      noteMutRead q (.read l (.selfField f)) ({ ty := t, origins := o, owner := w } : Check.Info))
      fun i => okm md i.ty = true :=
    mut_bind (mut_readOrigins _) fun _ _ => mut_bind (mut_placeOwner_selfField _) fun _ _ =>
      mut_mono (mut_noteMutRead_eq _ _ _) fun _ hj => hj ▸ hr
  -- weir's copy-out of `self.f` (K1, `frozenCopy`), gated on `usesMut`, records errors only.
  split
  · refine mut_bind (mut_takeSelfField _ _ _) fun _ _ => ?_
    split
    · exact mut_bind (mut_frozenCopy _ _ _) fun _ _ => hrest
    · exact hrest
  · split
    · exact mut_bind (mut_frozenCopy _ _ _) fun _ _ => hrest
    · exact hrest

set_option maxHeartbeats 16000000 in
theorem mut_chkKind_na (hw : FragW4R p) (hd : DeclW3 p) (md e) (he : codeT e = true) (hbf : MC md e)
    (harm : md.isArm = false) :
    PS p md (chkKind (n + 1) e) fun i => okm md i.ty = true := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := ih
  have hum := usesMut_false hw hd
  cases e
  case read l q =>
    cases q <;> simp only [codeT, codeS1] at he
    · rw [chkKind]; dsimp only; mut_tac
      all_goals (rename_i h; rw [h]; assumption)
    all_goals try exact absurd he Bool.false_ne_true
    case selfField f =>
      exact mut_readSelfField ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ hw hd md l f hbf harm
    exact mut_readDeref hum n l _ he
  case borrow l q =>
    cases q with
    | var x =>
      have hx : x ≠ "self" := by simpa [codeT, codeS1] using he
      cases hw' : md.wk
      · exfalso
        cases md <;> simp [Md.wk, Md.isArm] at hw' harm
        · exact absurd (hbf.1 rfl) (by simp [bfree])
        · exact absurd (hbf.1 rfl) (by simp [bfree])
        · exact absurd (hbf.2.2.1 rfl) (by simp [bfreeS])
      · exact mut_borrowVar hum hw' n l x hx
    | _ => simp [codeT, codeS1] at he
  case match_ l b x pats bodies =>
    cases b with
    | some b =>
      cases md with
      | weak | cl pr =>
        rcases codeT_matchSome he with hc | ⟨rfl, lx, o, rfl, ho, -, hbs⟩
        · obtain ⟨-, lx, y, rfl, hy, -, hbs, -⟩ := codeS1_matchSome hc
          rw [chkKind]; dsimp only
          refine mut_bind mut_prog fun q hq => ?_
          have hq' : q = p := hq
          subst q
          cases b
          · exact mut_chkMatchRef rfl hw (mut_matchScrutRef hum lx y hy rfl) (i3 _)
              (codesT_of_codes _ hbs) fun _ hb => MC_matchRef hbf hb
          -- `match &mut x` in a function body or a clause body that borrows (S2b, decision 3522)
          · exact mut_chkMatchMut rfl hw hum hy (i3 _) (codesT_of_codes _ hbs)
              fun _ hb => MC_matchMut hbf hb
        -- `match &*o` (S3): a suspending clause's tail, or a function body's code; not S1 code,
        -- so not a clause body that borrows (`cl`)
        · first
          | (obtain ⟨_, _, _, hxy, _⟩ := codeS1_matchSome (hbf.2.1 rfl).1; cases hxy)
          | (rw [chkKind]; dsimp only
             refine mut_bind mut_prog fun q hq => ?_
             have hq' : q = p := hq
             subst q
             exact mut_chkMatchRef rfl hw (mut_matchScrutDeref hum lx o ho) (i3 .weak) hbs
               fun b _ => MC_weak b)
      | outer | probe => exact absurd (hbf.1 rfl) (by simp [bfree])
      | sus pr =>
        have hs := hbf.2.2.1 rfl
        rcases codeT_matchSome he with hc | ⟨rfl, lx, o, rfl, ho, -, hbs⟩
        · obtain ⟨-, lx, y, rfl, -⟩ := codeS1_matchSome hc
          cases b <;> simp [bfreeS] at hs
        · simp only [bfreeS, Bool.and_eq_true] at hs
          rw [chkKind]; dsimp only
          refine mut_bind mut_prog fun q hq => ?_
          have hq' : q = p := hq
          subst q
          exact mut_chkMatchSus hw hum ho (fun bs d L e he ha => i3 _ e he (MC_arm ha)) hbs hs.2
      | arm => simp [Md.isArm] at harm
    | none =>
      simp only [codeT, Bool.and_eq_true] at he
      obtain ⟨⟨_, hx⟩, hbs⟩ := he
      rw [chkKind]; dsimp only
      refine mut_bind mut_prog fun q hq => ?_
      have hq' : q = p := hq
      subst q
      exact mut_chkMatch hw harm (i1 md) (i3 md) (codeT_of_code _ hx) hbs (MC_match hbf)
  case variant l v bare args =>
    simp only [codeT, codeS1, Bool.and_eq_true] at he
    rw [chkKind]; dsimp only
    refine mut_bind mut_prog fun q hq => ?_
    have hq' : q = p := hq
    subst q
    exact mut_chkVariant hw (fun e he hb => i1 md e (codeT_of_code e he) hb) he.1
      (MC_variant hbf)
  case call l f targs caps args =>
    -- a refined program instantiates no generic `fn` (decision 2760)
    simp only [codeT, codeS1, Bool.and_eq_true] at he
    obtain ⟨⟨_, h2⟩, _⟩ := he
    rw [chkKind]; dsimp only
    refine mut_bind mut_prog fun q hq => ?_
    have hq' : q = p := hq
    subst q
    simp only [callInst_free hum, callTypes_free hum, hum, Bool.false_eq_true, ↓reduceIte,
      pure_bind, CTy.subst_nil]
    mut_tac
  case assign l q rhs =>
    cases q
    -- `*b = e` (S2b, decision 3522), in any mode
    case deref q' =>
      have hc : codeS1 (.assign l (.deref q') rhs) = true := by simpa [codeT] using he
      obtain ⟨b, rfl, hb, h1⟩ := codeS1_asgDeref hc
      have hmc : MC md rhs :=
        ⟨fun hs => by have := hbf.1 hs; simpa [bfree] using this,
          fun hc => ⟨h1, by have := (hbf.2.1 hc).2; simpa [hasGuard] using this⟩,
          fun hs => by have := hbf.2.2.1 hs; simpa [bfreeS] using this,
          fun bs hb => by have := hbf.2.2.2 bs hb; simp [armC] at this⟩
      exact mut_asgDeref n l b hb rhs (i1 md rhs (codeT_of_code _ h1) hmc)
    all_goals simp only [codeT, codeS1, Bool.and_eq_true] at he
    all_goals try exact absurd he Bool.false_ne_true
    obtain ⟨⟨⟨_, h1⟩, _⟩, _⟩ := he
    rw [chkKind]; dsimp only
    try simp only [placeHasGen, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    mut_tacR
  case abort l v =>
    -- an `abort` records its value, `mut_ok` unless it mentions the error type (decision 3750)
    simp only [codeT, codeS1] at he
    rw [chkKind]; dsimp only
    mut_tacS
  case onAbort l a b =>
    -- S1 code under and in the guard (slice G); no code of a clause body that borrows
    simp only [codeT, codeS1, guardSide, Bool.and_eq_true] at he
    obtain ⟨⟨h1, h2⟩, ⟨-, h3⟩, -⟩ := he
    have hncl : md.isCl = false := Bool.eq_false_iff.mpr fun hcl => by
      have := hbf.2.1 hcl; simp [codeS1, hasGuard] at this
    -- no `on_abort` in a suspending clause's body that borrows (`bfreeS`) either
    have hgok : md.gok = true := by
      cases md <;> first
        | rfl
        | (exfalso; have := hbf.2.1 rfl; simp [codeS1, hasGuard] at this; done)
        | (exfalso; have := hbf.2.2.1 rfl; simp [bfreeS] at this; done)
        | (simp [Md.isArm] at harm; done)
    rw [chkKind]; dsimp only
    mut_tac
  case with_ l c h cs args b =>
    have hc := codeS1_with.mp (by simpa [codeT] using he)
    rw [chkKind]; dsimp only
    exact i6 md l c h cs args b harm hc.1 (MC_with hbf).1 hc.2.2.2.1 (MC_with hbf).2
  all_goals try simp only [codeT, codeS1, Bool.and_eq_true, List.isEmpty_iff] at he
  all_goals try (exfalso; exact Bool.noConfusion he)
  all_goals rw [chkKind]; dsimp only
  all_goals try (obtain ⟨⟨h1, h2⟩, h3⟩ := he)
  all_goals try (obtain ⟨h1, h2⟩ := he)
  -- `resume`, `cancel` and `on_abort` are no code of a clause body that borrows
  all_goals first
    | (by_cases hcl : md.isCl = true
       focus (exfalso; have := hbf.2.1 hcl; simp [codeS1, hasGuard] at this; done)
       have hncl : md.isCl = false := Bool.eq_false_iff.mpr hcl)
    | skip
  -- an `on_abort` is no code of a suspending clause's body that borrows either
  all_goals first
    | (have hgok : md.gok = true := by
         cases md <;> first
           | rfl
           | (exfalso; have := hbf.2.1 rfl; simp [codeS1, hasGuard] at this; done)
           | (exfalso; have := hbf.2.2.1 rfl; simp [bfreeS] at this; done)
           | (simp [Md.isArm] at harm; done))
    | skip
  all_goals mut_tacR

theorem mut_chkKind_succ (hw : FragW4R p) (hd : DeclW3 p) (md e) (he : codeT e = true) (hbf : MC md e) :
    PS p md (chkKind (n + 1) e) fun i => okm md i.ty = true := by
  cases harm : md.isArm
  · exact mut_chkKind_na ih hw hd md e he hbf harm
  · cases md with
    | arm pr bs d L =>
      exact mut_chkKind_arm ih (usesMut_false hw hd) pr bs d L e he (hbf.2.2.2 bs rfl)
    | _ => simp [Md.isArm] at harm

set_option maxHeartbeats 8000000 in
/-- Slice B stub: `mut_chkWith_succ` for a `with` with arguments (`chkArgs` on the fields'
types, `withOperands`, the arguments' ownership checks), each argument muted code (`MCL`). -/
theorem mut_chkWith_cons (hw : FragW4R p) (hd : DeclW3 p) (md l c h cs a as b)
    (harm : md.isArm = false) (has : codesS1 (a :: as) = true) (hma : MCL md (a :: as))
    (hb : codeS1 b = true) (hbf : MC md b) :
    PS p md (chkWith (n + 1) l c h cs (a :: as) b) fun i => okm md i.ty = true := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := ih
  -- a refined program has no region, so the fields' types are as declared (`withFieldTys_free`)
  rw [chkWith]
  refine mut_bind mut_prog fun p' hp' => ?_
  subst hp'
  simp only [withFieldTys_free (usesMut_false hw hd), withFieldFix_free (usesMut_false hw hd), pure_bind]
  mut_tacN
  all_goals first | exact has | exact hma | simp_all [usesMut_false hw hd]

set_option maxHeartbeats 8000000 in
theorem mut_chkWith_succ (hw : FragW4R p) (hd : DeclW3 p) (md l c h cs as b) (harm : md.isArm = false)
    (has : codesS1 as = true) (hma : MCL md as) (hb : codeS1 b = true) (hbf : MC md b) :
    PS p md (chkWith (n + 1) l c h cs as b) fun i => okm md i.ty = true := by
  cases as with
  | cons a as => exact mut_chkWith_cons ih hw hd md l c h cs a as b harm has hma hb hbf
  | nil =>
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := ih
  rw [chkWith]
  mut_tacN
  -- a refined program gives no instance an `&mut` (decision 2460)
  all_goals simp_all

set_option maxHeartbeats 4000000 in
theorem mut_chkClauses_succ (md h ed i w r effs) (hmd : md.strict = true) (hh : mut_hd h)
    (hed : ∀ od ∈ ed.ops, mut_op od) (hw' : mut_ok w = true) :
    PS p md (chkClauses (n + 1) h ed i w r effs) fun _ => True := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := ih
  rw [chkClauses]
  mut_tac

set_option maxHeartbeats 4000000 in
/-- A clause whose body borrows nothing, in the mode it is entered from. -/
theorem mut_chkClause_bf (md h cl op i w r o) (hmd : md.strict = true) (hh : mut_hd h)
    (hcl : cl ∈ h.clauses) (hop : mut_op op) (hw' : mut_ok w = true) (hbc : bfree cl.body = true)
    (hum : Check.usesMut p = false) :
    PS p md (chkClause (n + 1) h cl op i w r o) fun c =>
      (isTailLike cl.kind = false → mut_ok c.ty = true) ∧ ∀ t, c.abortTy = some t → mut_ok t = true := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := ih
  rw [chkClause]
  mut_tac
  -- an owner parameter's branded type (`mut_brandOwner`); a W₄ parameter's is no tracked or
  -- pool owner's
  all_goals
    obtain hb | ⟨hb, -⟩ | ⟨_, _, ⟨h1, -⟩ | ⟨h1, -⟩⟩ :=
      ‹_ = _ ∨ (okm md _ = true ∧ mut_rk _ = true) ∨ ∃ a ts, _›
    · subst hb; mut_tac
    · exact Or.inl hb
    all_goals
      exfalso
      have hw := (hh.2.1 cl hcl).1 _ (List.of_mem_zip ‹_ ∈ cl.params.zip op.params›).1
      generalize (‹Param × Param›).fst.ty = t at h1 hw
      cases t <;> simp_all [CTy.of, W4.tyW4, W2.tyW2]

set_option maxHeartbeats 4000000 in
theorem mut_chkFinally_succ (md h fb info i w r) (hmd : md.strict = true) (hh : mut_hd h)
    (hfb : h.finBody = some fb) (hw' : mut_ok w = true) (hum : Check.usesMut p = false) :
    PS p md (chkFinally (n + 1) h fb info i w r) fun _ => True := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := ih
  rw [chkFinally]
  mut_tac

set_option maxHeartbeats 4000000 in
theorem mut_precheck_succ (hd : DeclW3 p) (md h i sg) (hmd : md.strict = true) (hh : mut_hd h) :
    PS p md (precheck (n + 1) h i sg) fun _ => True := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := ih
  rw [precheck]
  mut_tac

end

end KW.Refine
