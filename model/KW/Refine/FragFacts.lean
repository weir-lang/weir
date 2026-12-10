/-
The refinement's fragment and what it reads off it. The invariants (`Inv`, `Glob`) read
`FragW4R p` (Kernel W₂, W₃ or the proved W₄, decision 1160), which gives W₂ enums and bare structs,
and `DeclW3 p`, what the refinement still reads of W₂ ∪ W₃ beyond it: unit bodies of W₂ code
(a suspending clause's a W₃ tail), signatures with W₄ parameters and results (decisions 1162,
1511, 1512), handlers without state. Each part of `DeclW3` is an obligation of
step 9's cutover (w4-kernel.md §7); `FragW3 p` (the theorems' hypothesis) gives both.
-/
module

public import KW.Soundness.Frag
public import KW.Refine.S1Code

@[expose] public section

namespace KW.Refine
open KW.W2

variable {p : Program}

/-- Kernel W₂ or Kernel W₃, the fragment `kw_check_sound_W3` is about. -/
abbrev FragW3 (p : Program) : Prop := inW2 p = true ∨ W3.inW3 p = true

/-- The fragment the refinement reads: W₂ ∪ W₃ or the proved W₄ (the soundness proof's
`Soundness.Frag`, which contains W₃) with no struct field (F1's fields are outside the
refinement, decision 9965). -/
abbrev FragW4R (p : Program) : Prop := FragW3 p ∨ (W4.inW4 p = true ∧ ∀ sd ∈ p.structs, sd.fields = [])

/-- W₂ ∪ W₃ lies in the soundness proof's fragment. -/
theorem FragW3.frag (hf : FragW3 p) : Soundness.Frag p :=
  hf.elim .inl Soundness.frag_of_inW3

theorem FragW4R.frag (hf : FragW4R p) : Soundness.Frag p :=
  hf.elim FragW3.frag (.inr ·.1)

/-- A W₄ type that is no borrow is a W₂ type. -/
theorem tyW2_of_tyW4 {t : Ty} (h : W4.tyW4 t = true) (hr : isRefTy t = false) : tyW2 t = true := by
  cases t <;> simp_all [W4.tyW4, isRefTy]

/-- A W₄ result type that is no borrow is a W₂ result type. -/
theorem retW2_of_retW4 {t : Ty} (h : W4.retW4 t = true) (hr : isRefTy t = false) : retW2 t = true := by
  cases t <;> simp_all [W4.retW4, W4.tyW4, retW2, isRefTy]

/-- A W₄ result type other than `!` is a W₄ type. -/
theorem tyW4_of_retW4 {t : Ty} (h : W4.retW4 t = true) (hn : t ≠ .never) : W4.tyW4 t = true := by
  simp only [W4.retW4, Bool.or_eq_true] at h
  rcases h with h | h
  · cases t <;> first | exact absurd rfl hn | cases h
  · exact h


/-- A borrow entry of a W₄ type that borrows nothing alive (decision 2480): what a `let` binds to a
call or perform given no borrow it hands out (a function or op may return a borrow without taking
one, its body then of type `!`), or one that died since. -/
def RefNone (r : W2.RefE) : Prop := W4.tyW4 r.ty = true ∧ ∀ n ∈ r.os, n = .stale

/-- In a program with handler state no op returns a borrow (decision 2483, step 9's state slice
A): a perform through a capability instance then borrows nothing of its state (`opOrigins` is cut
away by `tyOs`). -/
def OpsInert (p : Program) : Prop :=
  stateful p = true → ∀ ed ∈ p.effects, ∀ od ∈ ed.ops, isRefTy od.ret = false

/-- A perform's type in a program whose ops are inert borrows nothing (decision 2483). -/
theorem OpsInert.opTy (h : OpsInert p) (hs : stateful p = true) {e op : String} {od : OpDecl}
    (hod : findOp p e op = some od) (k : Kind) : isRefTy (opTy k od) = false := by
  simp only [findOp, Option.bind_eq_some_iff] at hod
  obtain ⟨ed, hed, hod⟩ := hod
  have := h hs ed (List.mem_of_find?_eq_some hed) od (List.mem_of_find?_eq_some hod)
  unfold W2.opTy; split <;> first | rfl | exact this

/-- What the refinement reads of W₂ ∪ W₃ beyond `FragW4R` (step 9, stage 1, decision 1160), each
field an obligation of the cutover. *Code*: unit bodies are S1a code (`codeS1`: W₂ code with reads
`*…*x` and W₄ `let` annotations, decision 3400), a suspending clause's an S3 tail of its `cont`
binder (`tailS`, decision 3521; `SimAt`'s code; the rest of W₄ code enters with `SimAt` over it).
*Signatures*:
functions, clauses and ops take W₄ parameters, borrows anywhere (`.ref` entries in `Corr`; the
operands after a borrow one are atomic, `W4.argsIn`, which `SimAt` carries; a `raise` clause's
code names none of its own, which weir's quiet run gives, decision 1722); functions and ops return
W₄ types (a borrow result given no borrow operand borrows nothing, decision 2480). *State*
(decision 2483, slice A; slice B, round 3715): handlers may declare fields (of W₂ types,
`FragW4R`; `.selfS` entries in `Corr`, `Corr.selfS`), and where there is handler state (a `shared`
handler or one with fields: `.inst` entries in `Corr`) no op returns a borrow, so no value borrows
an instance's state; no struct declares fields (W₂'s `bare`: no field places, decision 2260). -/
structure DeclW3 (p : Program) : Prop where
  fnBody : ∀ fd ∈ p.fns, codeS1 fd.body = true
  dropBody : ∀ sd ∈ p.structs, sd.drop.all codeS1 = true
  finBody : ∀ h ∈ p.handlers, ∀ fb, h.finBody = some fb → codeS1 fb = true
  clauseBody : ∀ h ∈ p.handlers, ∀ cl ∈ h.clauses,
    (kindS cl.kind = false → codeS1 cl.body = true) ∧
      (kindS cl.kind = true → ∃ kn, cl.cont = some kn ∧ kn ≠ "self" ∧
        (∀ q ∈ cl.params, q.name ≠ kn) ∧ tailS kn cl.body = true)
  /-- A `raise` clause's body assigns nothing (S1a): the no-stale-name lemma (`NStAt`), which
  reads its borrow parameters off weir's dead frame node, and `chk_tys` cover code with no
  assignment, which may replace a local's origins. -/
  raiseBody : ∀ h ∈ p.handlers, ∀ cl ∈ h.clauses, cl.kind = .raise → asgs cl.body = []
  /-- `&x` not in drop-glue or `finally` bodies (S1b); in clause bodies as `clauseB` admits
  (decision 3520). -/
  dropFree : ∀ sd ∈ p.structs, sd.drop.all bfree = true
  finFree : ∀ h ∈ p.handlers, ∀ fb, h.finBody = some fb → bfree fb = true
  clauseFree : ∀ h ∈ p.handlers, ∀ cl ∈ h.clauses, kindS cl.kind = false → clauseB cl = true
  /-- A suspending clause's body is as `clauseB` admits (S3: a `match &*o` borrows; the muted
  probe reads `clauseB` of every clause). -/
  suspB : ∀ h ∈ p.handlers, ∀ cl ∈ h.clauses, kindS cl.kind = true → clauseB cl = true
  fnSig : ∀ fd ∈ p.fns, (∀ q ∈ fd.params, W4.tyW4 q.ty = true) ∧ W4.retW4 fd.ret = true
  clauseSig : ∀ h ∈ p.handlers, ∀ cl ∈ h.clauses, ∀ q ∈ cl.params, W4.tyW4 q.ty = true
  opSig : ∀ ed ∈ p.effects, ∀ od ∈ ed.ops, (∀ q ∈ od.params, W4.tyW4 q.ty = true) ∧
    W4.retW4 od.ret = true
  inert : OpsInert p
  bare : ∀ sd ∈ p.structs, sd.fields = []
  /-- No guard in `finally` of a handler with fields (slice B): a guard's view disowns `self`'s
  fields, which `CorrN.selfS` cannot relate. -/
  finGuard : ∀ h ∈ p.handlers, h.fields ≠ [] → ∀ fb, h.finBody = some fb → hasGuard fb = false
  /-- Every handler field is of a type that needs no destruction (slice B-a): must-destroy fields,
  `selfOwes` at aborts and at `finally`'s end, are slice B-b's (decision 3752). -/
  fieldsMd : ∀ h ∈ p.handlers, ∀ f ∈ h.fields, W2.md p f.ty = false
  /-- No handler field is `mut` (slice B-a): `finally`'s own-capability entry then writes nothing
  (`chkFinally`'s `ownWrites`); `mut` fields come with their writes, slice B2's (decision 3752). -/
  mutFree : ∀ h ∈ p.handlers, (h.fields.any fun f => h.mutFields.contains f.name) = false
  /-- A handler's field names are distinct (weir's W-Name; `finally`'s field list, `selfE`, names
  each once). -/
  fieldsNd : ∀ h ∈ p.handlers, (h.fields.map (·.name)).Nodup
  /-- A clause names only copy fields (slice B-a: weir rejects a clause's read of a non-copy one,
  W-Move), so no field `finally` moves is one a clause names and every re-entry check passes
  (`reentryOk_copy`); C1's `&self.f` lifts it (decision 3752). -/
  clauseCopy : ∀ h ∈ p.handlers, ∀ cl ∈ h.clauses, ∀ x ∈ Check.selfFieldsOf cl.body, ∀ t,
    W2.fieldTy p h.name x = some t → W2.copyTy p t = true

/-- W₂ ∪ W₃ satisfies `DeclW3`. -/
theorem DeclW3.of (hf : FragW3 p) : DeclW3 p := by
  have hfn : ∀ fd ∈ p.fns,
      exprInW2 fd.body = true ∧ (∀ q ∈ fd.params, tyW2 q.ty = true) ∧ retW2 fd.ret = true := by
    intro fd hfd
    rcases hf with hw | hw
    · simp only [inW2, Bool.and_eq_true, List.all_eq_true] at hw
      exact and_assoc.mp (hw.1.1.1.1 fd hfd)
    · simp only [W3.inW3, Bool.and_eq_true, List.all_eq_true] at hw
      exact and_assoc.mp (hw.1.1.1.1 fd hfd)
  have hh : ∀ h ∈ p.handlers,
      h.shared = false ∧ h.fields = [] ∧ ∀ fb, h.finBody = some fb → exprInW2 fb = true := by
    intro h hh
    have key : h.shared = false ∧ h.fields.isEmpty = true ∧ h.finBody.all exprInW2 = true := by
      rcases hf with hw | hw
      · simp only [inW2, Bool.and_eq_true, List.all_eq_true] at hw
        have := hw.1.1.2 h hh
        simp only [handlerInW2, Bool.and_eq_true, Bool.not_eq_true'] at this
        exact ⟨this.1.1.1, this.1.1.2, this.2⟩
      · simp only [W3.inW3, Bool.and_eq_true, List.all_eq_true] at hw
        have := hw.1.1.2 h hh
        simp only [W3.handlerInW3, Bool.and_eq_true, Bool.not_eq_true'] at this
        exact ⟨this.1.1.1, this.1.1.2, this.2⟩
    obtain ⟨h1, h2, h3⟩ := key
    refine ⟨h1, List.isEmpty_iff.mp h2, fun fb hfb => ?_⟩
    rw [hfb] at h3; simpa using h3
  have hcl : ∀ h ∈ p.handlers, ∀ cl ∈ h.clauses,
      (∀ q ∈ cl.params, tyW2 q.ty = true) ∧ (kindS cl.kind = false → exprInW2 cl.body = true) ∧
        (kindS cl.kind = true → ∃ kn, cl.cont = some kn ∧ kn ≠ "self" ∧
          (∀ q ∈ cl.params, q.name ≠ kn) ∧ W3.tailInW3 kn cl.body = true) := by
    intro h hh cl hcl
    rcases hf with hw | hw
    · have hk := kindS_of_kindW2 (clause_kindW2 hw hh hcl)
      simp only [inW2, Bool.and_eq_true, List.all_eq_true] at hw
      have := hw.1.1.2 h hh
      simp only [handlerInW2, Bool.and_eq_true, List.all_eq_true] at this
      have hc := this.1.2 cl hcl
      exact ⟨hc.1.2, fun _ => hc.2, fun h => by rw [hk] at h; cases h⟩
    · simp only [W3.inW3, Bool.and_eq_true, List.all_eq_true] at hw
      have := hw.1.1.2 h hh
      simp only [W3.handlerInW3, Bool.and_eq_true, List.all_eq_true] at this
      have hc := this.1.2 cl hcl
      refine ⟨hc.1, ?_, ?_⟩
      · intro hk
        have h2 := hc.2
        split at h2
        · simp [hk] at h2
        · simp only [Bool.and_eq_true] at h2; exact h2.2
      · intro hk
        have h2 := hc.2
        split at h2
        · next kn hkn =>
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.any_eq_false,
            beq_iff_eq] at h2
          exact ⟨kn, hkn, h2.1.1.2, fun q hq => h2.1.2 q hq, h2.2⟩
        · simp [hk] at h2
  -- W₂ ∪ W₃ has no handler state, so `inert` is vacuous
  have hst : W2.stateful p = false := by
    unfold W2.stateful
    rw [List.any_eq_false]
    intro h hm
    simp [(hh h hm).1, (hh h hm).2.1]
  refine { fnBody := fun fd hfd => codeS1_of_w2 _ (hfn fd hfd).1, dropBody := fun sd hsd => ?_,
           finBody := fun h hm fb hfb => codeS1_of_w2 _ ((hh h hm).2.2 fb hfb),
           clauseBody := fun h hm cl hc =>
             ⟨fun hk => codeS1_of_w2 _ ((hcl h hm cl hc).2.1 hk), fun hk =>
               let ⟨kn, h1, h2, h3, h4⟩ := (hcl h hm cl hc).2.2 hk
               ⟨kn, h1, h2, h3, tailS_of_tail3 kn _ h4⟩⟩,
           raiseBody := fun h hm cl hc hr =>
             asgs_w2 _ ((hcl h hm cl hc).2.1 (by rw [hr]; rfl)),
           dropFree := fun sd hsd => ?_,
           finFree := fun h hm fb hfb => bfree_w2 _ ((hh h hm).2.2 fb hfb),
           clauseFree := fun h hm cl hc hk => by
             simp [clauseB, bfree_w2 _ ((hcl h hm cl hc).2.1 hk)],
           suspB := fun h hm cl hc hk => by
             obtain ⟨kn, -, -, -, h4⟩ := (hcl h hm cl hc).2.2 hk
             simp [clauseB, bfree_T _ (W3.exprT_of_tail kn _ h4)],
           fnSig := fun fd hfd => ⟨fun q hq => W4.tyW4_of_tyW2 ((hfn fd hfd).2.1 q hq),
             W4.retW4_of_retW2 (hfn fd hfd).2.2⟩,
           clauseSig := fun h hm cl hc q hq => W4.tyW4_of_tyW2 ((hcl h hm cl hc).1 q hq),
           finGuard := fun h hm hne => absurd (hh h hm).2.1 hne,
           fieldsMd := fun h hm f hf => by simp [(hh h hm).2.1] at hf,
           mutFree := fun h hm => by simp [(hh h hm).2.1],
           fieldsNd := fun h hm => by simp [(hh h hm).2.1],
           clauseCopy := fun _ _ _ _ _ _ t ht => by
             simp only [W2.fieldTy, findHandler, Option.bind_eq_some_iff,
               Option.map_eq_some_iff] at ht
             obtain ⟨hd, hhd, q, hq, rfl⟩ := ht
             simp [(hh hd (List.mem_of_find?_eq_some hhd)).2.1] at hq,
           opSig := fun ed hed od hod => ?_,
           inert := fun hs => absurd hs (by simp [hst]),
           bare := fun sd hsd => ?_ }
  · have hd : sd.drop.all exprInW2 = true := by
      rcases hf with hw | hw
      · simp only [inW2, Bool.and_eq_true, List.all_eq_true] at hw; exact (hw.1.1.1.2 sd hsd).2
      · simp only [W3.inW3, Bool.and_eq_true, List.all_eq_true] at hw; exact (hw.1.1.1.2 sd hsd).2
    cases hb : sd.drop with
    | none => rfl
    | some b => rw [hb] at hd; simpa using codeS1_of_w2 b (by simpa using hd)
  · have hd : sd.drop.all exprInW2 = true := by
      rcases hf with hw | hw
      · simp only [inW2, Bool.and_eq_true, List.all_eq_true] at hw; exact (hw.1.1.1.2 sd hsd).2
      · simp only [W3.inW3, Bool.and_eq_true, List.all_eq_true] at hw; exact (hw.1.1.1.2 sd hsd).2
    cases hb : sd.drop with
    | none => rfl
    | some b => rw [hb] at hd; simpa using bfree_w2 b (by simpa using hd)
  · rcases hf with hw | hw
    · simp only [inW2, Bool.and_eq_true, List.all_eq_true] at hw
      exact ⟨fun q hq => W4.tyW4_of_tyW2 ((hw.1.2 ed hed od hod).1.2 q hq),
        W4.retW4_of_retW2 (hw.1.2 ed hed od hod).2⟩
    · simp only [W3.inW3, Bool.and_eq_true, List.all_eq_true] at hw
      exact ⟨fun q hq => W4.tyW4_of_tyW2 ((hw.1.2 ed hed od hod).1 q hq),
        W4.retW4_of_retW2 (hw.1.2 ed hed od hod).2⟩
  · have hb : sd.bare = true := by
      rcases hf with hw | hw
      · simp only [inW2, Bool.and_eq_true, List.all_eq_true] at hw; exact (hw.1.1.1.2 sd hsd).1
      · simp only [W3.inW3, Bool.and_eq_true, List.all_eq_true] at hw; exact (hw.1.1.1.2 sd hsd).1
    simp only [StructDecl.bare, Bool.and_eq_true, List.isEmpty_iff] at hb
    exact hb.2

namespace DeclW3

/-- A perform's type borrows nothing where there is handler state (decision 2483). -/
theorem opTy_noRef (hd : DeclW3 p) (hs : stateful p = true) {e op : String} {od : OpDecl}
    (hod : findOp p e op = some od) (k : Kind) : isRefTy (opTy k od) = false :=
  hd.inert.opTy hs hod k

end DeclW3

/-- A handler's fields are of W₂ types (no borrow, `Cont` or `Queue`; slice B). -/
theorem fragR_fields (hf : FragW4R p) {h : HandlerDecl} (hh : h ∈ p.handlers) :
    ∀ q ∈ h.fields, tyW2 q.ty = true :=
  (Soundness.frag_handler hf.frag hh).1

theorem fragR_enum (hf : FragW4R p) : ∀ e ∈ p.enums,
    e.destr = .forget ∧ ∀ v ∈ e.variants, ∀ t ∈ v.payload, payloadW2 t = true :=
  Soundness.frag_enum hf.frag

theorem frag_enums (hf : FragW4R p) : ∀ e ∈ p.enums, e.destr = .forget :=
  fun e he => (fragR_enum hf e he).1

/-- A fragment enum's payloads are scalars, so no walk over them finds what no scalar has. -/
theorem frag_enumAny (hf : FragW4R p) {f : Ty → Bool}
    (hfs : ∀ t, payloadW2 t = true → f t = false) (n : String) : Check.enumAny p f n = false := by
  unfold Check.enumAny
  cases p.enums.length with
  | zero => rfl
  | succ k =>
    simp only [Check.enumAny.go]
    cases he : Check.enumDecl p n with
    | none => rfl
    | some e =>
      have hp := (fragR_enum hf e (List.mem_of_find?_eq_some he)).2
      simp only [Option.any_some]
      refine List.any_eq_false.mpr fun v hv hc => ?_
      obtain ⟨t, ht, hc⟩ := List.any_eq_true.mp hc
      have hs := hp v hv t ht
      rw [hfs t hs] at hc
      cases t <;> simp_all [payloadW2]

/-- A fragment enum need not be destroyed. -/
theorem frag_enum_md (hf : FragW4R p) (n : String) :
    Check.mustDestroy p (.enum n) = false := by
  unfold Check.mustDestroy Check.isLinear
  simp only [Check.needsDrop, Check.mayBox, Bool.or_false, Bool.or_eq_false_iff]
  refine ⟨?_, frag_enumAny hf (fun t ht => by cases t <;> simp_all [payloadW2]) n⟩
  simp only [Check.destr]
  cases he : Check.enumDecl p n with
  | none => rfl
  | some e =>
    simp only [frag_enums hf e (List.mem_of_find?_eq_some he), Option.map_some, Option.getD_some]
    decide

/-- A fragment struct has no fields. -/
theorem frag_fields (hf : FragW4R p) {sd : StructDecl} (hsd : sd ∈ p.structs) : sd.fields = [] := by
  rcases hf with (hw | hw) | ⟨-, hb⟩
  · simp only [inW2, Bool.and_eq_true, List.all_eq_true] at hw
    exact StructDecl.bare_fields (hw.1.1.1.2 sd hsd).1
  · simp only [W3.inW3, Bool.and_eq_true, List.all_eq_true] at hw
    exact StructDecl.bare_fields (hw.1.1.1.2 sd hsd).1
  · exact hb sd hsd

/-- No W₂ type carries a borrow as weir sees it. -/
theorem frag_carries (hf : FragW4R p) {t : Ty} (ht : tyW2 t = true) :
    Check.carriesBorrow p (Check.CTy.of t) = false := by
  cases t <;> simp_all [tyW2, Check.CTy.of, Check.carriesBorrow]
  · exact ⟨W2.heldAny_struct_nil fun sd hsd => frag_fields hf hsd,
      W2.heldAny_struct_nil fun sd hsd => frag_fields hf hsd⟩
  · exact ⟨frag_enumAny hf (f := Check.carriesBorrow.isBorrowTy)
      (fun t ht => by cases t <;> simp_all [payloadW2, Check.carriesBorrow.isBorrowTy]) _,
      frag_enumAny hf (f := Check.carriesBorrow.viaHandle p (Check.carriesBorrow.DEPTH p))
      (fun t ht => by
        cases t <;> simp_all [payloadW2, Check.carriesBorrow.viaHandle, Check.carriesBorrow.DEPTH]) _⟩

/-- No W₄ type reaches a handle behind an `&` (`interiorMutBorrow`): W₄ has none. -/
theorem frag_interiorMut {t : Ty} (ht : W4.tyW4 t = true) :
    Check.interiorMutBorrow p (Check.CTy.of t) = false := by
  induction t <;> simp_all [W4.tyW4, tyW2, Check.CTy.of, Check.interiorMutBorrow]

/-- No W₄ type reaches storage through an `&mut` (decision 2460). -/
theorem frag_hasMut (hf : FragW4R p) {t : Ty} (ht : W4.tyW4 t = true) :
    Check.hasMutBorrow p (Check.CTy.of t) = false := by
  cases t <;> simp_all [W4.tyW4, tyW2, Check.CTy.of, Check.hasMutBorrow, frag_interiorMut]
  · exact W2.heldAny_struct_nil fun sd hsd => frag_fields hf hsd
  · exact frag_enumAny hf (f := Check.hasMutBorrow.isMut)
      (fun t ht => by cases t <;> simp_all [payloadW2, Check.hasMutBorrow.isMut]) _

/-- Weir sees a borrow parameter's type as carrying a borrow (`chkFnInst`, `chkClause`). -/
theorem carries_of_ref {t : Ty} (h : isRefTy t = true) : Check.carriesBorrow p (Check.CTy.of t) = true := by
  cases t <;> simp_all [isRefTy, Check.CTy.of, Check.carriesBorrow]

/-- Fragment drop glue has no capabilities. -/
theorem frag_dropCaps (hf : FragW4R p) {sd : StructDecl} (hsd : sd ∈ p.structs) :
    sd.dropCaps.isEmpty = true := by
  rcases hf with hw | ⟨hw, -⟩
  · exact List.isEmpty_iff.mpr (Soundness.frag_fieldsF hw.frag hsd).2
  · simp only [W4.inW4, Bool.and_eq_true, List.all_eq_true] at hw
    exact (hw.1.1.1.1.1.2 sd hsd).1.1

/-! ## No `&mut` in the refined programs (decision 2460) -/

theorem tyMut_of_tyW2 {t : Ty} (h : tyW2 t = true) : Check.tyMut t = false := by
  cases t <;> simp_all [tyW2, Check.tyMut]

theorem tyMut_of_tyW4 : ∀ {t : Ty}, W4.tyW4 t = true → Check.tyMut t = false
  | .ref u, h => by simp only [W4.tyW4] at h; simp only [Check.tyMut]; exact tyMut_of_tyW4 h
  | .refMut _, h | .cont .., h | .queue .., h | .never, h => by simp [W4.tyW4, tyW2] at h
  | .unit, _ | .int, _ | .bool, _ | .str, _ | .struct _, _ | .enum _, _ => rfl

theorem tyMut_of_retW4 {t : Ty} (h : W4.retW4 t = true) : Check.tyMut t = false := by
  by_cases hn : t = .never
  · subst hn; rfl
  · exact tyMut_of_tyW4 (tyW4_of_retW4 h hn)

theorem annMut_of_w2 {ann : Option Ty} (h : ann.all tyW2 = true) : ann.any Check.tyMut = false := by
  cases ann <;> simp_all [tyMut_of_tyW2]

mutual
theorem exprMut_of_w2 : ∀ e : Expr, exprInW2 e = true → Check.exprMut e = false
  | .let_ _ _ ann a b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [Check.exprMut, annMut_of_w2 h.1.1, exprMut_of_w2 a h.1.2, exprMut_of_w2 b h.2,
      Bool.or_self]
  | .seq _ a b, h | .bin _ _ a b, h | .onAbort _ a b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [Check.exprMut, exprMut_of_w2 a h.1, exprMut_of_w2 b h.2, Bool.or_self]
  | .if_ _ c t e, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [Check.exprMut, exprMut_of_w2 c h.1.1, exprMut_of_w2 t h.1.2, exprMut_of_w2 e h.2,
      Bool.or_self]
  | .event _ e, h | .abort _ e, h => by
    simp only [exprInW2] at h; simp only [Check.exprMut, exprMut_of_w2 e h]
  | .call _ _ _ _ args, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [Check.exprMut, h.1, exprsMut_of_w2 args h.2, Bool.not_true, Bool.false_or]
  | .perform _ _ _ args, h | .variant _ _ _ args, h => by
    simp only [exprInW2] at h; simp only [Check.exprMut, exprsMut_of_w2 args h]
  | .with_ _ _ _ _ args body, h => by
    simp only [exprInW2, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, hb⟩ := h
    simp only [Check.exprMut, Check.exprsMut, exprMut_of_w2 body hb, Bool.or_self]
  | .match_ _ none x pats bodies, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [Check.exprMut, exprMut_of_w2 x h.1.2, exprsMut_of_w2 bodies h.2]
    cases Check.muWhole pats bodies <;> decide
  | .match_ _ (some _) _ _ _, h | .borrowMut .., h | .assign .., h | .resume .., h
  | .project .., h | .fieldLit .., h => by simp [exprInW2] at h
  | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .read .., _ | .structLit .., _
  | .destroy .., _ | .destroyCaps .., _ | .discard .., _ | .forget .., _ | .borrow .., _
  | .cancel .., _ | .coin _, _ | .queue _, _ | .push .., _ | .pop .., _ | .dropEmpty .., _ => rfl
theorem exprsMut_of_w2 : ∀ es : List Expr, exprsInW2 es = true → Check.exprsMut es = false
  | [], _ => rfl
  | e :: es, h => by
    simp only [exprsInW2, Bool.and_eq_true] at h
    simp only [Check.exprsMut, exprMut_of_w2 e h.1, exprsMut_of_w2 es h.2, Bool.or_self]
end

theorem annMut_of_w4 {ann : Option Ty} (h : ann.all W4.tyW4 = true) : ann.any Check.tyMut = false := by
  cases ann <;> simp_all [tyMut_of_tyW4]

mutual
/-- S1a code declares no `&mut` (decision 3400). -/
theorem exprMut_of_code : ∀ e : Expr, codeS1 e = true → Check.exprMut e = false
  | .let_ _ _ ann a b, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    simp only [Check.exprMut, annMut_of_w4 h.1.1.1, exprMut_of_code a h.1.1.2,
      exprMut_of_code b h.1.2, Bool.or_self]
  | .seq _ a b, h | .bin _ _ a b, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    simp only [Check.exprMut, exprMut_of_code a h.1.1, exprMut_of_code b h.1.2, Bool.or_self]
  | .onAbort _ a b, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    simp only [Check.exprMut, exprMut_of_code a h.1.1, exprMut_of_code b h.1.2, Bool.or_self]
  | .if_ _ c t e, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    simp only [Check.exprMut, exprMut_of_code c h.1.1.1, exprMut_of_code t h.1.1.2,
      exprMut_of_code e h.1.2, Bool.or_self]
  | .event _ e, h | .abort _ e, h => by
    simp only [codeS1] at h; simp only [Check.exprMut, exprMut_of_code e h]
  | .assign _ (.var _) e, h => by
    simp only [codeS1, Bool.and_eq_true] at h; simp only [Check.exprMut, exprMut_of_code e h.1.1.2]
  | .assign _ (.deref q) e, h => by
    obtain ⟨_, rfl, -, he⟩ := codeS1_asgDeref h
    simp only [Check.exprMut, exprMut_of_code e he]
  | .call _ _ _ _ args, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    simp only [Check.exprMut, h.1.1, exprsMut_of_code args h.1.2, Bool.not_true, Bool.false_or]
  | .perform _ _ _ args, h | .variant _ _ _ args, h => by
    simp only [codeS1, Bool.and_eq_true] at h; simp only [Check.exprMut, exprsMut_of_code args h.1]
  | .with_ _ _ _ _ args body, h => by
    obtain ⟨ha, -, -, hb, -⟩ := codeS1_with.mp h
    simp only [Check.exprMut, exprsMut_of_code args ha, exprMut_of_code body hb, Bool.or_self]
  | .match_ _ none x pats bodies, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    simp only [Check.exprMut, exprMut_of_code x h.1.1.2, exprsMut_of_code bodies h.1.2]
    cases Check.muWhole pats bodies <;> decide
  | .match_ _ (some b) x pats bodies, h => by
    obtain ⟨hm, lx, y, rfl, -, -, hbs, -⟩ := codeS1_matchSome h
    simp only [Check.exprMut, exprsMut_of_code bodies hbs]
    cases b
    · cases Check.muWhole pats bodies <;> decide
    · simp [hm rfl]
  | .borrowMut .., h | .assign _ (.selfField _) _, h
  | .assign _ (.field ..) _, h | .resume .., h
  | .project .., h | .fieldLit .., h => by simp [codeS1] at h
  | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .read .., _ | .structLit .., _
  | .destroy .., _ | .destroyCaps .., _ | .discard .., _ | .forget .., _ | .borrow .., _
  | .cancel .., _ | .coin _, _ | .queue _, _ | .push .., _ | .pop .., _ | .dropEmpty .., _ => rfl
theorem exprsMut_of_code : ∀ es : List Expr, codesS1 es = true → Check.exprsMut es = false
  | [], _ => rfl
  | e :: es, h => by
    simp only [codesS1, Bool.and_eq_true] at h
    simp only [Check.exprsMut, exprMut_of_code e h.1, exprsMut_of_code es h.2, Bool.or_self]
end

mutual
/-- Code the frame statements cover declares no `&mut` (S3: `match &*o` is by shared borrow). -/
theorem exprMut_of_codeT : ∀ e : Expr, codeT e = true → Check.exprMut e = false
  | .resume _ _ v, h => by
    simp only [codeT] at h; simp only [Check.exprMut, exprMut_of_w2 v h]
  | .cancel .., _ => rfl
  | .let_ _ _ ann a b, h => by
    simp only [codeT, Bool.and_eq_true] at h
    simp only [Check.exprMut, annMut_of_w4 h.1.1, exprMut_of_code a h.1.2, exprMut_of_codeT b h.2,
      Bool.or_self]
  | .seq _ a b, h => by
    simp only [codeT, Bool.and_eq_true] at h
    simp only [Check.exprMut, exprMut_of_code a h.1, exprMut_of_codeT b h.2, Bool.or_self]
  | .if_ _ c t e, h => by
    simp only [codeT, Bool.and_eq_true] at h
    simp only [Check.exprMut, exprMut_of_code c h.1.1, exprMut_of_codeT t h.1.2,
      exprMut_of_codeT e h.2, Bool.or_self]
  | .match_ _ none x pats bodies, h => by
    simp only [codeT, Bool.and_eq_true] at h
    simp [Check.exprMut, exprMut_of_code x h.1.2, exprsMut_of_codeT bodies h.2]
  | .match_ l (some b) x pats bodies, h => by
    cases b with
    | true => exact exprMut_of_code _ (by simpa [codeT] using h)
    | false =>
      cases x with
      | read lx q =>
        cases q with
        | deref q =>
          cases q with
          | var o =>
            simp only [codeT, Bool.and_eq_true] at h
            simp [Check.exprMut, exprsMut_of_codeT bodies h.2]
          | _ => exact exprMut_of_code _ (by simpa [codeT] using h)
        | _ => exact exprMut_of_code _ (by simpa [codeT] using h)
      | _ => exact exprMut_of_code _ (by simpa [codeT] using h)
  | .unit _, h | .int .., h | .bool .., h | .str .., h | .read .., h | .structLit .., h
  | .destroy .., h | .destroyCaps .., h | .discard .., h | .forget .., h | .borrow .., h
  | .borrowMut .., h | .assign .., h | .call .., h | .perform .., h | .with_ .., h
  | .onAbort .., h | .abort .., h | .coin _, h | .event .., h | .queue _, h | .push .., h
  | .pop .., h | .dropEmpty .., h | .variant .., h | .project .., h | .bin .., h
  | .fieldLit .., h | .new .., h => exprMut_of_code _ (by simpa [codeT] using h)
theorem exprsMut_of_codeT : ∀ es : List Expr, codesT es = true → Check.exprsMut es = false
  | [], _ => rfl
  | e :: es, h => by
    simp only [codesT, Bool.and_eq_true] at h
    simp only [Check.exprsMut, exprMut_of_codeT e h.1, exprsMut_of_codeT es h.2, Bool.or_self]
end

/-- A refined program has no `&mut` anywhere (`Check.usesMut`). -/
theorem usesMut_false (hf : FragW4R p) (hd : DeclW3 p) : Check.usesMut p = false := by
  simp only [Check.usesMut, Bool.or_eq_false_iff, List.any_eq_false]
  refine ⟨⟨⟨⟨fun fd hfd => ?_, fun sd hsd => ?_⟩, fun e he => ?_⟩, fun ed hed => ?_⟩, fun h hh => ?_⟩
  · obtain ⟨hps, hr⟩ := hd.fnSig fd hfd
    simp only [Bool.or_eq_true, List.any_eq_true, not_or, not_exists, not_and]
    exact ⟨⟨fun q hq => by simp [tyMut_of_tyW4 (hps q hq)], by simp [tyMut_of_retW4 hr]⟩,
      by simp [exprMut_of_code _ (hd.fnBody fd hfd)]⟩
  · have hdb := hd.dropBody sd hsd
    cases hdr : sd.drop with
    | none => simp [hd.bare sd hsd]
    | some b => rw [hdr] at hdb; simp [hd.bare sd hsd, exprMut_of_code b (by simpa using hdb)]
  · simp only [Bool.not_eq_true, List.any_eq_false]
    intro v hv t ht
    have := (fragR_enum hf e he).2 v hv t ht
    cases t <;> simp_all [payloadW2, Check.tyMut]
  · simp only [Bool.not_eq_true, List.any_eq_false]
    intro od hod
    obtain ⟨hps, hr⟩ := hd.opSig ed hed od hod
    simp only [Bool.or_eq_false_iff, List.any_eq_false, tyMut_of_retW4 hr, and_true]
    exact fun q hq => by simp [tyMut_of_tyW4 (hps q hq)]
  · have hfs := fragR_fields hf hh
    simp only [Bool.or_eq_true, List.any_eq_true, not_or, not_exists, not_and]
    refine ⟨⟨fun q hq => by simp [tyMut_of_tyW4 (W4.tyW4_of_tyW2 (hfs q hq))], ?_⟩, fun cl hcl => ?_⟩
    · cases hfb : h.finBody with
      | none => simp
      | some fb => simp [exprMut_of_code fb (hd.finBody h hh fb hfb)]
    · refine ⟨fun q hq => by simp [tyMut_of_tyW4 (hd.clauseSig h hh cl hcl q hq)], ?_⟩
      obtain ⟨h1, h2⟩ := hd.clauseBody h hh cl hcl
      cases hk : kindS cl.kind
      · simp [exprMut_of_code _ (h1 hk)]
      · obtain ⟨kn, -, -, -, ht⟩ := h2 hk
        simp [exprMut_of_codeT _ (codeT_of_tailS kn _ ht)]

/-- `W4.ContSyn` (the side condition `W4Side` holds) is `ContSynS` on the suspending clauses
`DeclW3` admits, whose bodies are S3 tails (`contUseS_of_w4`). -/
theorem ContSynS.of_w4 {p : Program} (hd : DeclW3 p) (h : W4.ContSyn p) : ContSynS p :=
  fun hh hhd cl hcl k hk hs => by
    obtain ⟨kn, hkn, -, -, ht⟩ := (hd.clauseBody hh hhd cl hcl).2 hs
    rw [hk] at hkn; cases hkn
    exact contUseS_of_w4 k _ ht (h hh hhd cl hcl k hk hs)

end KW.Refine
