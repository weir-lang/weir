/-
The fragment the soundness proof covers (`WfState.frag`), as the facts the transition proofs read
off it: Kernel W₂, or Kernel W₄ with borrows of locals and of handler state, borrow parameters of
functions, ops and clauses, borrow results of functions, op results that borrow the frame or
handler state, guards over all of them, `match &x {…}` / `match &mut x {…}` of a local,
`match &*o {…}` through a borrow local and `match &self.f {…}`, handler fields beside borrow
parameters apart by code, and payload borrows as operands (`W4.inW4`, Kernel W₄ as proved, decision
798; it is decision 797's `W4.inW4mk` and contains `W4.inW4mj`,
`W4.inW4mi`, `W4.inW4mh`, `W4.inW4mg`, `W4.inW4mf`, `W4.inW4me`,
`W4.inW4md`, `W4.inW4mc`, `W4.inW4mb`, `W4.inW4m`, `W4.inW4n`, `W4.inW4g`, `W4.inW4o`,
`W4.inW4oc`, `W4.inW4ocs`, `W4.inW4ob`, `W4.inW4oa`, `W4.inW4a`, `W4.inW4r`, `W4.inW4p`,
`W4.inW4f`, W₃, `W4.inW4s`, `W4.inW4l`, `W4.inW4b` and `W4.inW4e`; w4-kernel.md §7, steps 5a, 5a′,
5b, 5c-param, 5c-res, 5c-op-a, 5c-op-b, 5c-op-c, 5c-op-d, decision 614's item, 6a, 6b, 6c, 6d and
5c-res-c: handler
fields of W₂ types, `with` operands, `self.f` reads and writes, `shared` handlers, assignment, `&x`
of a local, `&self.f` in a clause or a `finally`, reads through borrow locals, borrow parameters,
with a call's or perform's operands after its first borrow operand atomic and `&self.f` only of a
field of no type a function or op parameter may hold a borrow of (`W4.argsIn`, `W4.fieldB`), a borrow
result of a function, which may borrow the states its capabilities enter, a
borrow result of an op, in a program whose handlers with fields are then `shared`, or which has no
`raise` clause, and `match &x {…}` or `match &mut x {…}` of a local, with `*b = e` through a
`&mut` binder, or `match &*o {…}` through a borrow local beside fields no code borrows, in a
program whose parameters hold a payload borrow only last (`W4.payLast`), or `match &self.f {…}` in
a program whose
handlers with fields are `shared` and have no `finally`, or have none, or are exclusive with a
`finally` that may borrow `self` and a clause naming the field, `W4.finG`).
Code is `W4.finInM mk false` in functions, `W4.exprInW4l` in drop glue, `W4.exprInW4m mk` in clause
bodies but those of `linear`/`once` clauses, which are tails (`W4.tailInW4m mk`) of their `cont`
binder, and in a `shared` handler's `finally`; an exclusive handler's `finally` is
`W4.finInM mk true` code (`&self.f`, no `with`) or `W4.finInM mk false` code; `mk` is
`matchOk p`, the by-borrow `match`es the fragment admits.
-/
module

public import KW.W4

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program}

/-- Kernel W₂, or Kernel W₄ with borrows of locals and of handler state, borrow parameters of
functions (5c-param, 5c-res-b), ops and clauses (5c-op-a), borrow results of functions (5c-res-a)
and of ops (5c-op-b), which may borrow handler state (5c-op-c, 5c-op-d) beside `finally` (decision
614's item), guards over them (5a′), and `match &x {…}` (step 6a, decision 686) or
`match &mut x {…}` (step 6b) of a local, `match &*o {…}` through a borrow local (step 6c) or
`match &self.f {…}` (step 6d), borrow results of functions beside capabilities (5c-res-c), and
handler fields beside borrow parameters, `&self.f` taken only of fields of no type a parameter may
hold a borrow of (decisions 794, 795), `match &*o {…}` beside fields no code borrows (decision
796), and payload borrows as operands, a parameter that may hold one last (decision 797): Kernel W₄
as proved, `W4.inW4` (decision 798). -/
abbrev Frag (p : Program) : Prop := inW2 p = true ∨ W4.inW4 p = true

/-- The by-borrow `match`es the fragment's code may hold (`W4.inW4`'s): of a local, `&` or `&mut`,
and `&*o` through a borrow local where code takes `&self.f` of no field, in a program whose
parameters hold a payload borrow only last (`W4.mtL`, which contains `W4.mtC` and `W4.mtJ`), and
`&self.f` where every handler with fields has no `finally` or is as `W4.finG` says. -/
def matchOk (p : Program) : Bool → Place → Bool := W4.mtK p

theorem W4.exprInW4l_of_w2 (e : Expr) (h : exprInW2 e = true) : W4.exprInW4l e = true :=
  W4.exprInW4l_of_w4s e (W4.exprInW4s_of_w2 e h)

/-- Kernel W₄ (decision 798) is in the fragment. -/
theorem frag_of_inW4 (hw : W4.inW4 p = true) : Frag p := .inr hw

/-- Payload borrows as operands (decision 797) are in the fragment. -/
theorem frag_of_inW4mk (hw : W4.inW4mk p = true) : Frag p := frag_of_inW4 (W4.inW4_of_inW4mk hw)

/-- `match &*o {…}` beside handler fields no code borrows (decision 796) is in the fragment. -/
theorem frag_of_inW4mj (hw : W4.inW4mj p = true) : Frag p := frag_of_inW4 (W4.inW4_of_inW4mj hw)

/-- Handler fields beside borrow parameters apart by code (decision 795) are in the fragment. -/
theorem frag_of_inW4mi (hw : W4.inW4mi p = true) : Frag p := frag_of_inW4mj (W4.inW4mj_of_inW4mi hw)

/-- Handler fields beside borrow parameters apart by type (decision 794) are in the fragment. -/
theorem frag_of_inW4mh (hw : W4.inW4mh p = true) : Frag p := frag_of_inW4mi (W4.inW4mi_of_inW4mh hw)

/-- `match &self.f {…}` of an exclusive handler with `finally` (step 6d) is in the fragment. -/
theorem frag_of_inW4mg (hw : W4.inW4mg p = true) : Frag p := frag_of_inW4mh (W4.inW4mh_of_inW4mg hw)

/-- `match &self.f {…}` of an exclusive handler without `finally` (step 6d) is in the fragment. -/
theorem frag_of_inW4mf (hw : W4.inW4mf p = true) : Frag p := frag_of_inW4mg (W4.inW4mg_of_inW4mf hw)

/-- Borrow results of functions beside capabilities (5c-res-c) are in the fragment. -/
theorem frag_of_inW4me (hw : W4.inW4me p = true) : Frag p := frag_of_inW4mf (W4.inW4mf_of_inW4me hw)

/-- `match &self.f {…}` (step 6d) is in the fragment. -/
theorem frag_of_inW4md (hw : W4.inW4md p = true) : Frag p := frag_of_inW4me (W4.inW4me_of_inW4md hw)

/-- `match &*o {…}` through a borrow local (step 6c) is in the fragment. -/
theorem frag_of_inW4mc (hw : W4.inW4mc p = true) : Frag p := frag_of_inW4md (W4.inW4md_of_inW4mc hw)

/-- `match &mut x {…}` and `*b = e` (step 6b) are in the fragment. -/
theorem frag_of_inW4mb (hw : W4.inW4mb p = true) : Frag p := frag_of_inW4mc (W4.inW4mc_of_inW4mb hw)

/-- `match &x {…}` of a local (step 6a) is in the fragment. -/
theorem frag_of_inW4m (hw : W4.inW4m p = true) : Frag p := frag_of_inW4mb (W4.inW4mb_of_inW4m hw)

/-- `finally` beside op results that borrow exclusive handler state (decision 684) is in the
fragment. -/
theorem frag_of_inW4n (hw : W4.inW4n p = true) : Frag p := frag_of_inW4m (W4.inW4m_of_inW4n hw)

/-- Guards over borrows (5a′) are in the fragment. -/
theorem frag_of_inW4g (hw : W4.inW4g p = true) : Frag p := frag_of_inW4n (W4.inW4n_of_inW4g hw)

/-- Capability parameters beside op results that borrow handler state (5c-op-d) are in the
fragment. -/
theorem frag_of_inW4o (hw : W4.inW4o p = true) : Frag p := frag_of_inW4g (W4.inW4g_of_inW4o hw)

/-- Op results that borrow exclusive handler state where no function takes a capability
(5c-op-c-excl) are in the fragment. -/
theorem frag_of_inW4oc (hw : W4.inW4oc p = true) : Frag p := frag_of_inW4o (W4.inW4o_of_inW4oc hw)

/-- Op results that borrow `shared` handler state (5c-op-c-shared) are in the fragment. -/
theorem frag_of_inW4ocs (hw : W4.inW4ocs p = true) : Frag p :=
  frag_of_inW4oc (W4.inW4oc_of_inW4ocs hw)

/-- Op results that borrow the frame (5c-op-b) are in the fragment. -/
theorem frag_of_inW4ob (hw : W4.inW4ob p = true) : Frag p :=
  frag_of_inW4ocs (W4.inW4ocs_of_inW4ob hw)

/-- Borrow parameters of ops and clauses (5c-op-a) are in the fragment. -/
theorem frag_of_inW4oa (hw : W4.inW4oa p = true) : Frag p := frag_of_inW4ob (W4.inW4ob_of_inW4oa hw)

/-- Borrow operands that are not last (5c-res-b) are in the fragment. -/
theorem frag_of_inW4a (hw : W4.inW4a p = true) : Frag p := frag_of_inW4oa (W4.inW4oa_of_inW4a hw)

/-- Borrow results of functions (5c-res-a) are in the fragment. -/
theorem frag_of_inW4r (hw : W4.inW4r p = true) : Frag p := frag_of_inW4a (W4.inW4a_of_inW4r hw)

/-- Borrow parameters of functions (5c-param) are in the fragment. -/
theorem frag_of_inW4p (hw : W4.inW4p p = true) : Frag p := frag_of_inW4r (W4.inW4r_of_inW4p hw)

/-- Borrows of handler state in a `finally` (5b-fin) are in the fragment. -/
theorem frag_of_inW4f (hw : W4.inW4f p = true) : Frag p := frag_of_inW4p (W4.inW4p_of_inW4f hw)

/-- Borrows of exclusive handler state in clauses (5b-excl) are in the fragment. -/
theorem frag_of_inW4e (hw : W4.inW4e p = true) : Frag p := frag_of_inW4f (W4.inW4f_of_inW4e hw)

/-- Borrows of `shared` handler state (5b-shared) are in the fragment. -/
theorem frag_of_inW4b (hw : W4.inW4b p = true) : Frag p := frag_of_inW4e (W4.inW4e_of_inW4b hw)

/-- Borrows of locals (5a) are in the fragment. -/
theorem frag_of_inW4l (hw : W4.inW4l p = true) : Frag p := frag_of_inW4b (W4.inW4b_of_inW4l hw)

/-- W₃ is in the fragment. -/
theorem frag_of_inW3 (hw : W3.inW3 p = true) : Frag p :=
  frag_of_inW4l (W4.inW4l_of_inW4s (W4.inW4s_of_inW3 hw))

/-- Borrow-free W₄ is in the fragment. -/
theorem frag_of_inW4s (hw : W4.inW4s p = true) : Frag p := frag_of_inW4l (W4.inW4l_of_inW4s hw)

/-- A fragment struct is one of F1 (`W4.fieldsF`): its fields are plain data (cert-reach.md §3).
Replaces `frag_fields` (fields are `[]`, decision 822) and `fieldRead_frag`. -/
theorem frag_fieldsF (hf : Frag p) {sd : StructDecl} (hsd : sd ∈ p.structs) :
    W4.fieldsF p sd = true ∧ sd.dropCaps = [] := by
  rcases hf with hw | hw
  · simp only [inW2, Bool.and_eq_true, List.all_eq_true] at hw
    have hb := (hw.1.1.1.2 sd hsd).1
    refine ⟨?_, StructDecl.bare_caps hb⟩
    simp [W4.fieldsF, StructDecl.bare_fields hb]
  · simp only [W4.inW4, Bool.and_eq_true, List.all_eq_true] at hw
    obtain ⟨⟨hc, hF⟩, -⟩ := hw.1.1.1.1.1.2 sd hsd
    exact ⟨hF, List.isEmpty_iff.mp hc⟩

theorem frag_enum (hf : Frag p) : ∀ e ∈ p.enums,
    e.destr = .forget ∧ ∀ v ∈ e.variants, ∀ t ∈ v.payload, payloadW2 t = true := by
  rcases hf with hw | hw
  · exact inW2_enum hw
  · simp only [W4.inW4, Bool.and_eq_true, List.all_eq_true] at hw; replace hw := hw.1.1
    intro e he
    have := hw.2 e he
    refine ⟨?_, this.2⟩
    have h1 := this.1
    revert h1; cases e.destr <;> decide

theorem frag_fn (hf : Frag p) {fd : FnDecl} (hfd : fd ∈ p.fns) :
    W4.finInM (matchOk p) false fd.body = true ∧ fd.params.all (W4.tyW4 ·.ty) = true ∧
      W4.retW4 fd.ret = true := by
  rcases hf with hw | hw
  · simp only [inW2, Bool.and_eq_true, List.all_eq_true] at hw
    obtain ⟨⟨hb, hp⟩, hr⟩ := hw.1.1.1.1 fd hfd
    have hp' : fd.params.all (tyW2 ·.ty) = true := by simpa [List.all_eq_true] using hp
    refine ⟨W4.finInM_of_w4l _ (W4.exprInW4l_of_w2 _ hb), ?_, W4.retW4_of_retW2 hr⟩
    simp only [List.all_eq_true] at hp' ⊢
    exact fun q hq => W4.tyW4_of_tyW2 (hp' q hq)
  · simp only [W4.inW4, Bool.and_eq_true, List.all_eq_true] at hw
    obtain ⟨⟨hb, hp⟩, hr⟩ := hw.1.1.1.1.1.1 fd hfd
    exact ⟨hb, by simpa [List.all_eq_true] using hp, hr⟩

/-- A handler of `W4.inW4`, as `W4.handlerInW4m` states it. -/
theorem frag_handlerIn (hw : W4.inW4 p = true) {h : HandlerDecl} (hh : h ∈ p.handlers) :
    W4.handlerInW4m (matchOk p) h = true := by
  simp only [W4.inW4, Bool.and_eq_true, List.all_eq_true] at hw
  exact hw.1.1.1.1.2 h hh

/-- An exclusive handler's `finally` (`fb`) is the code `W4.finInM mk (W4.finBm mk h)` says:
`&self.f` and no `with` when it is `W4.finInM mk true` code (`W4.finBm`), `W4.finInM mk false`
code otherwise. -/
theorem finIn_finB {mk : Bool → Place → Bool} {h : HandlerDecl} {fb : Expr}
    (hfb : h.finBody = some fb)
    (h3 : W4.finInM mk true fb = true ∨ W4.finInM mk false fb = true) :
    W4.finInM mk (W4.finBm mk h) fb = true := by
  cases hb : W4.finInM mk true fb
  · have : W4.finBm mk h = false := by simp [W4.finBm, hfb, hb]
    rw [this]
    simpa [hb] using h3
  · have : W4.finBm mk h = true := by simp [W4.finBm, hfb, hb]
    rw [this]; exact hb

/-- A handler's fields are of W₂ types; its `finally` is `W4.exprInW4m` code, and unless the
handler is `shared` the code `W4.finInM mk (W4.finBm mk h)` says (`finIn_finB`). -/
theorem frag_handler (hf : Frag p) {h : HandlerDecl} (hh : h ∈ p.handlers) :
    (∀ q ∈ h.fields, tyW2 q.ty = true) ∧ ∀ fb, h.finBody = some fb →
      W4.exprInW4m (matchOk p) fb = true ∧
        (h.shared = false → W4.finInM (matchOk p) (W4.finBm (matchOk p) h) fb = true) := by
  rcases hf with hw | hw
  · simp only [inW2, Bool.and_eq_true, List.all_eq_true] at hw
    have := hw.1.1.2 h hh
    simp only [handlerInW2, Bool.and_eq_true, Bool.not_eq_true'] at this
    refine ⟨by rw [List.isEmpty_iff.mp this.1.1.2]; simp, fun fb hfb => ?_⟩
    have h3 := this.2
    rw [hfb] at h3
    have : W4.exprInW4l fb = true := W4.exprInW4l_of_w2 _ (by simpa using h3)
    exact ⟨W4.exprInW4m_of_w4b _ _ (W4.exprInW4b_of_w4l _ this),
      fun _ => finIn_finB hfb (.inr (W4.finInM_of_w4l _ this))⟩
  have hb := frag_handlerIn hw hh
  unfold W4.handlerInW4m at hb
  simp only [Bool.and_eq_true, List.all_eq_true] at hb
  refine ⟨hb.1.1, fun fb hfb => ?_⟩
  have h3 := hb.2
  split at h3
  · next hs =>
    rw [hfb] at h3
    exact ⟨by simpa using h3, fun h' => by rw [hs] at h'; cases h'⟩
  · rw [hfb] at h3
    have h4 : W4.finInM (matchOk p) true fb = true ∨ W4.finInM (matchOk p) false fb = true := by
      simpa using h3
    refine ⟨?_, fun _ => finIn_finB hfb h4⟩
    rcases h4 with h4 | h4
    · exact W4.exprInW4m_of_finInM _ h4
    · exact W4.exprInW4m_of_finInM _ h4

/-- A clause's parameters are of W₄ types (5c-op-a); one that does not suspend has a
`W4.exprInW4m` body; one that suspends a tail body of its `cont` binder, which is not `self` and no
parameter's name. -/
theorem frag_clause (hf : Frag p) {h : HandlerDecl} (hh : h ∈ p.handlers) {cl : Clause}
    (hcl : cl ∈ h.clauses) :
    (∀ q ∈ cl.params, W4.tyW4 q.ty = true) ∧
      (kindS cl.kind = false → W4.exprInW4m (matchOk p) cl.body = true) ∧
      (kindS cl.kind = true → ∃ kn, cl.cont = some kn ∧ kn ≠ "self" ∧
        (∀ q ∈ cl.params, q.name ≠ kn) ∧ W4.tailInW4m (matchOk p) kn cl.body = true) := by
  rcases hf with hw | hw
  · have hk := kindS_of_kindW2 (clause_kindW2 hw hh hcl)
    simp only [inW2, Bool.and_eq_true, List.all_eq_true] at hw
    have := hw.1.1.2 h hh
    simp only [handlerInW2, Bool.and_eq_true, List.all_eq_true] at this
    have hc := this.1.2 cl hcl
    have hl := W4.exprInW4l_of_w2 _ hc.2
    exact ⟨fun q hq => W4.tyW4_of_tyW2 (hc.1.2 q hq),
      fun _ => W4.exprInW4m_of_w4b _ _ (W4.exprInW4b_of_w4l _ hl),
      fun h => by rw [hk] at h; cases h⟩
  have hb := frag_handlerIn hw hh
  unfold W4.handlerInW4m at hb
  simp only [Bool.and_eq_true, List.all_eq_true] at hb
  have hc := hb.1.2 cl hcl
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

/-- Drop glue is `W4.exprInW4l` code without capabilities. -/
theorem frag_drop (hf : Frag p) {sd : StructDecl} (hsd : sd ∈ p.structs) {body : Expr}
    (hb : sd.drop = some body) : W4.exprInW4l body = true := by
  rcases hf with hw | hw
  · simp only [inW2, Bool.and_eq_true, List.all_eq_true] at hw
    have := (hw.1.1.1.2 sd hsd).2
    rw [hb] at this
    exact W4.exprInW4l_of_w2 _ (by simpa using this)
  · simp only [W4.inW4, Bool.and_eq_true, List.all_eq_true] at hw; replace hw := hw.1.1
    have := (hw.1.1.1.2 sd hsd).2
    rw [hb] at this
    simpa using this

theorem isRefTy_of_retW2 {t : Ty} (h : retW2 t = true) : isRefTy t = false := by
  cases t with
  | ref u | refMut u => revert h; simp only [retW2, tyW2, Bool.or_false]; intro h; cases h
  | _ => first | rfl | simp [retW2, tyW2] at h

/-- A function's result is W₄ (5c-res-a). -/
theorem frag_fn_ret (hf : Frag p) {fd : FnDecl} (hfd : fd ∈ p.fns) : W4.retW4 fd.ret = true := by
  obtain ⟨-, -, hr⟩ := frag_fn hf hfd
  exact hr

/-- A function's parameters are of W₄ types (5c-param, 5c-res-b). -/
theorem frag_fn_params (hf : Frag p) {fd : FnDecl} (hfd : fd ∈ p.fns) :
    ∀ q ∈ fd.params, W4.tyW4 q.ty = true := by
  obtain ⟨-, hp, -⟩ := frag_fn hf hfd
  simp only [List.all_eq_true] at hp
  exact hp

/-- A clause's parameter is a borrow only if the clause takes one (`W4.clauseRef`). -/
theorem clauseRef_false {cl : Clause} (h : W4.clauseRef cl = false) :
    ∀ q ∈ cl.params, isRefTy q.ty = false := by
  simp only [W4.clauseRef, List.any_eq_false] at h
  intro q hq
  cases hq' : isRefTy q.ty
  · rfl
  · exact absurd hq' (h q hq)

/-- A program some of whose ops returns a borrow, if it has handler state, has its handlers with
fields `shared` or no `raise` clause (5c-op-b, 5c-op-c, 5c-op-d, decision 614's item). -/
theorem frag_opRetRef (hf : Frag p) (hr : W4.opRetRef p = true) :
    stateful p = true → W4.sharedState p = true ∨ W4.hasRaise p = false := by
  rcases hf with hw | hw
  · exfalso
    simp only [inW2, Bool.and_eq_true, List.all_eq_true] at hw
    simp only [W4.opRetRef, List.any_eq_true] at hr
    obtain ⟨ed, hed, od, hod, hr⟩ := hr
    rw [isRefTy_of_retW2 (hw.1.2 ed hed od hod).2] at hr; cases hr
  · simp only [W4.inW4, Bool.and_eq_true] at hw
    have h2 := hw.2
    simp only [hr, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true'] at h2
    intro hs
    rcases h2 with (h3 | h3) | h3
    · rw [hs] at h3; cases h3
    · exact .inl h3
    · exact .inr h3

/-- In a program some of whose ops returns a borrow, an exclusive handler with fields makes it one
without a `raise` clause (5c-op-c-excl, 5c-op-d, decision 614's item). -/
theorem frag_noRaise (hf : Frag p) (hr : W4.opRetRef p = true) {h : HandlerDecl}
    (hh : h ∈ p.handlers) (hfs : h.fields ≠ []) (hsh : h.shared = false) :
    W4.hasRaise p = false := by
  have hst : stateful p = true :=
    List.any_eq_true.mpr ⟨h, hh, by simp [hfs]⟩
  rcases frag_opRetRef hf hr hst with h1 | h1
  · simp only [W4.sharedState, List.all_eq_true, Bool.or_eq_true, List.isEmpty_iff] at h1
    rcases h1 h hh with h2 | h2
    · exact absurd h2 hfs
    · rw [hsh] at h2; cases h2
  · exact h1

/-- A program with a `raise` clause has one. -/
theorem hasRaise_of_raise {h : HandlerDecl} (hh : h ∈ p.handlers) {cl : Clause}
    (hcl : cl ∈ h.clauses) (hk : cl.kind = .raise) : W4.hasRaise p = true :=
  List.any_eq_true.mpr ⟨h, hh, List.any_eq_true.mpr ⟨cl, hcl, by rw [hk]; decide⟩⟩

/-- An op's parameters are of W₄ types (5c-op-a); its result is a borrow only in a program whose
handlers with fields are `shared` (5c-op-b, 5c-op-c-shared). -/
theorem frag_op (hf : Frag p) {ed : EffectDecl} (hed : ed ∈ p.effects) {od : OpDecl}
    (hod : od ∈ ed.ops) :
    (∀ q ∈ od.params, W4.tyW4 q.ty = true) ∧ (isRefTy od.ret = true → W4.opRetRef p = true) := by
  refine ⟨?_, fun hr => List.any_eq_true.mpr ⟨ed, hed, List.any_eq_true.mpr ⟨od, hod, hr⟩⟩⟩
  rcases hf with hw | hw
  · simp only [inW2, Bool.and_eq_true, List.all_eq_true] at hw
    have := hw.1.2 ed hed od hod
    exact fun q hq => W4.tyW4_of_tyW2 (this.1.2 q hq)
  · simp only [W4.inW4, Bool.and_eq_true, List.all_eq_true] at hw
    exact (hw.1.1.1.2 ed hed od hod).1

/-- A program without handler state: no handler has fields or is `shared`. -/
theorem handlers_of_stateful (h : stateful p = false) :
    ∀ hd ∈ p.handlers, hd.fields = [] ∧ hd.shared = false := by
  intro hd hh
  simp only [stateful, List.any_eq_false, Bool.or_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, not_or] at h
  obtain ⟨h1, h2⟩ := h hd hh
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- A type an op's parameter may hold a borrow of is one some parameter may (decision 795). -/
theorem paramRefTo_op {ed : EffectDecl} (hed : ed ∈ p.effects) {od : OpDecl} (hod : od ∈ ed.ops)
    {q : Param} (hq : q ∈ od.params) {u : Ty} (h : W4.refTo u q.ty = true) :
    W4.paramRefTo p u = true := by
  simp only [W4.paramRefTo, Bool.or_eq_true, List.any_eq_true]
  exact .inr ⟨ed, hed, od, hod, q, hq, h⟩

/-- A type a function's parameter may hold a borrow of is one some parameter may (decision 795). -/
theorem paramRefTo_fn {fd : FnDecl} (hfd : fd ∈ p.fns) {q : Param} (hq : q ∈ fd.params) {u : Ty}
    (h : W4.refTo u q.ty = true) : W4.paramRefTo p u = true := by
  simp only [W4.paramRefTo, Bool.or_eq_true, List.any_eq_true]
  exact .inl ⟨fd, hfd, q, hq, h⟩

/-- The op a perform finds: its parameters are W₄, of types some parameter may hold borrows of, and
its result is a borrow only in a program some of whose ops returns one (5c-op-a, 5c-op-b). -/
theorem findOp_frag (hf : Frag p) {eff op : String} {od : OpDecl} (h : findOp p eff op = some od) :
    (∀ q ∈ od.params, W4.tyW4 q.ty = true) ∧
      (∀ q ∈ od.params, ∀ u, W4.refTo u q.ty = true → W4.paramRefTo p u = true) ∧
      (isRefTy od.ret = true → W4.opRetRef p = true) := by
  simp only [findOp, findEffect, Option.bind_eq_some_iff] at h
  obtain ⟨ed, h1, h2⟩ := h
  have hed := List.mem_of_find?_eq_some h1
  have hod := List.mem_of_find?_eq_some h2
  exact ⟨(frag_op hf hed hod).1, fun q hq _ hr => paramRefTo_op hed hod hq hr,
    (frag_op hf hed hod).2⟩

/-- Where no parameter may hold a payload borrow (`W4.payParam`, step 6c), an op's parameter is of
no type that may. -/
theorem findOp_payRefTy (hp : W4.payParam p = false) {eff op : String} {od : OpDecl}
    (h : findOp p eff op = some od) {q : Param} (hq : q ∈ od.params) : W4.payRefTy q.ty = false := by
  simp only [findOp, findEffect, Option.bind_eq_some_iff] at h
  obtain ⟨ed, h1, h2⟩ := h
  cases hr : W4.payRefTy q.ty
  · rfl
  · have : W4.payParam p = true := by
      simp only [W4.payParam, Bool.or_eq_true, List.any_eq_true]
      exact .inl (.inr ⟨ed, List.mem_of_find?_eq_some h1, od, List.mem_of_find?_eq_some h2, q, hq,
        hr⟩)
    rw [hp] at this; cases this

/-- Where no parameter may hold a payload borrow (`W4.payParam`, step 6c), a function's parameter
is of no type that may. -/
theorem fn_payRefTy (hp : W4.payParam p = false) {fd : FnDecl} (hfd : fd ∈ p.fns) {q : Param}
    (hq : q ∈ fd.params) : W4.payRefTy q.ty = false := by
  cases hr : W4.payRefTy q.ty
  · rfl
  · have : W4.payParam p = true := by
      simp only [W4.payParam, Bool.or_eq_true, List.any_eq_true]
      exact .inl (.inl ⟨fd, hfd, q, hq, hr⟩)
    rw [hp] at this; cases this

/-- A borrow of a payload type may hold a payload borrow. -/
theorem payRefTy_of_payload {u : Ty} (h : payloadW2 u = true) : W4.payRefTy (.ref u) = true := by
  simp [W4.payRefTy, h]

/-- A borrow type that may hold no payload borrow borrows something that may not either. -/
theorem payRefTy_ref {u : Ty} (h : W4.payRefTy (.ref u) = false) : W4.payRefTy u = false := by
  simp only [W4.payRefTy, Bool.or_eq_false_iff] at h; exact h.2

/-- A `match &q` that `W4.mtL` admits: of a local, or (6c) `&*o` through a borrow local where code
takes `&self.f` of no field (decision 796), in a program whose parameters hold a payload borrow only
last (decision 797). -/
theorem mtL_spec {mt : Bool} {q : Place} (h : W4.mtL p mt q = true) :
    W4.payLast p = true ∧ ((∃ y, q = .var y) ∨
      (∃ y, q = .deref (.var y) ∧ mt = false ∧
        ∀ hd ∈ p.handlers, ∀ f ∈ hd.fields, W4.fieldB p f.name = false)) := by
  simp only [W4.mtL, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  cases q with
  | var y => exact .inl ⟨y, rfl⟩
  | selfField f | field _ _ | gen _ _ => simp at h2
  | deref q' =>
    cases q' with
    | var y =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h2
      exact .inr ⟨y, rfl, h2.1, h2.2⟩
    | _ => simp at h2

/-- A by-borrow `match` the fragment admits: one `W4.mtL` admits, or (6d) `&self.f` in a program
whose handlers with fields are `shared` or no parameter may hold a payload borrow, and have no
`finally`, or are exclusive with a `finally` that may borrow `self` (`W4.finBm`), one of whose
clauses names `f` if `f` is a field (`W4.finG`), in a program no parameter of which may hold a
payload borrow. -/
theorem matchOk_spec {mt : Bool} {q : Place} (h : matchOk p mt q = true) :
    W4.mtL p mt q = true ∨ ∃ f, q = .selfField f ∧ mt = false ∧
      (W4.payParam p = false ∨ ∀ hd ∈ p.handlers, hd.fields = [] ∨ hd.shared = true) ∧
      ∀ hd ∈ p.handlers, hd.fields = [] ∨ hd.finBody = none ∨
        (W4.payParam p = false ∧ hd.shared = false ∧ W4.finBm (W4.mtE p) hd = true ∧
          (f ∈ hd.fields.map (·.name) →
            f ∈ hd.clauses.flatMap fun cl => Check.selfFieldsOf cl.body)) := by
  simp only [matchOk, W4.mtK, W4.mtI, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  rotate_left; · exact .inl (W4.mtL_of_mtJ _ _ h)
  · exact .inl h
  simp only [W4.mtG, W4.mtE, W4.mtD, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', List.all_eq_true] at h
  rcases h with ((h | ⟨⟨hm, h1⟩, h2⟩) | ⟨⟨⟨hm, h1⟩, hpp⟩, h2⟩) | ⟨⟨hm, hpp⟩, h3⟩
  · exact .inl (W4.mtL_of_mtC _ _ h)
  · cases q with
    | selfField f =>
      refine .inr ⟨f, rfl, hm, .inr fun hd hh => ?_, fun hd hh => ?_⟩
      · have := h2 hd hh
        simp only [List.isEmpty_iff] at this
        exact this.imp id (·.1)
      · have := h2 hd hh
        simp only [List.isEmpty_iff, 
          Option.isNone_iff_eq_none] at this
        exact this.imp id fun h => .inl h.2
    | _ => simp [W4.placeSelf] at h1
  · cases q with
    | selfField f =>
      refine .inr ⟨f, rfl, hm, .inl hpp, fun hd hh => ?_⟩
      have := h2 hd hh
      simp only [List.isEmpty_iff, Option.isNone_iff_eq_none] at this
      exact this.imp id .inl
    | _ => simp [W4.placeSelf] at h1
  · cases q with
    | selfField f =>
      refine .inr ⟨f, rfl, hm, .inl hpp, fun hd hh => ?_⟩
      simp only [List.all_eq_true] at h3
      have := h3 hd hh
      simp only [W4.finG, Bool.or_eq_true, Bool.and_eq_true] at this
      rcases this with (h0 | h0) | ⟨⟨hs, hb⟩, hc⟩
      · exact .inl (List.isEmpty_iff.mp h0)
      · exact .inr (.inl (Option.isNone_iff_eq_none.mp h0))
      · refine .inr (.inr ⟨hpp, by simpa using hs, hb, fun hf => ?_⟩)
        rcases hc with hc | hc
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
          simp only [Bool.not_eq_true', List.any_eq_false] at hc
          exact absurd (by simp) (hc q hq)
        · simpa using hc
    | _ => simp at h3

/-- A perform's operands are `W4.argsOkTs` at the parameter types of the op it finds, from
`W4.argsIn`'s perform arm (5c-op-a). -/
theorem argsOkTs_of_findOp {eff op : String} {od : OpDecl} {args : List Expr}
    (h : findOp p eff op = some od)
    (hA : ((W4.sigOf p).op op).all (W4.argsOkTs · args) = true) :
    W4.argsOkTs (od.params.map (·.ty)) args = true := by
  simp only [findOp, findEffect, Option.bind_eq_some_iff] at h
  obtain ⟨ed, h1, h2⟩ := h
  have hn : od.name = op := by simpa using List.find?_some h2
  have hm := W4.sigOf_op (List.mem_of_find?_eq_some h1) (List.mem_of_find?_eq_some h2)
  rw [hn] at hm
  exact List.all_eq_true.mp hA _ hm

/-- Every call and perform of the fragment's code has its operands after its first borrow operand
atomic, every `&self.f` in it is of a field `W4.fieldB` admits (5c-res-b, 5c-op-a, decision 795;
W₂ has no borrow parameter), and no `raise` clause takes a borrow. -/
theorem frag_argsOk (hf : Frag p) : W4.progArgsOk p = true := by
  rcases hf with hw | hw
  · simp only [inW2, Bool.and_eq_true, List.all_eq_true] at hw
    refine W4.progArgsOk_of_last (fun fd hfd q hq => ?_) (fun ed hed od hod q hq => ?_)
      (W4.fieldB_of (fun ed hed od hod q hq => W4.isRefTy_of_tyW2' ((hw.1.2 ed hed od hod).1.2 q hq))
        (.inl fun fd hfd q hq => by
          obtain ⟨⟨-, hp⟩, -⟩ := hw.1.1.1.1 fd hfd
          exact W4.isRefTy_of_tyW2' (by simpa using hp q hq)))
      (W4.raiseNoRef_of_w2 fun hd hhd cl hcl q hq => by
        have hb := hw.1.1.2 hd hhd
        simp only [handlerInW2, Bool.and_eq_true, List.all_eq_true] at hb
        exact (hb.1.2 cl hcl).1.2 q hq)
    · obtain ⟨⟨-, hp⟩, -⟩ := hw.1.1.1.1 fd hfd
      exact W4.isRefTy_of_tyW2' (by simpa using hp q (List.dropLast_subset _ hq))
    · exact W4.isRefTy_of_tyW2' ((hw.1.2 ed hed od hod).1.2 q (List.dropLast_subset _ hq))
  · simp only [W4.inW4, Bool.and_eq_true] at hw
    exact hw.1.2

/-- A `raise` clause of the fragment takes no borrow parameter, so `naEnter` marks none of its
parameters. -/
theorem frag_raise_noRef (hf : Frag p) {h : HandlerDecl} (hh : h ∈ p.handlers) {cl : Clause}
    (hcl : cl ∈ h.clauses) (hk : cl.kind = .raise) : ∀ q ∈ cl.params, isRefTy q.ty = false := by
  have h' := frag_argsOk hf
  simp only [W4.progArgsOk, W4.raiseNoRef, Bool.and_eq_true, List.all_eq_true] at h'
  have := h'.2 h hh cl hcl
  simp [hk] at this
  exact this.resolve_left (by decide)

theorem frag_fn_argsIn (hf : Frag p) {fd : FnDecl} (hfd : fd ∈ p.fns) :
    W4.argsIn (W4.sigOf p) fd.body = true := by
  have h := frag_argsOk hf
  simp only [W4.progArgsOk, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.1.1 fd hfd

theorem frag_drop_argsIn (hf : Frag p) {sd : StructDecl} (hsd : sd ∈ p.structs) {body : Expr}
    (hb : sd.drop = some body) : W4.argsIn (W4.sigOf p) body = true := by
  have h := frag_argsOk hf
  simp only [W4.progArgsOk, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1.1.2 sd hsd
  rw [hb] at this
  simpa using this

theorem frag_clause_argsIn (hf : Frag p) {h : HandlerDecl} (hh : h ∈ p.handlers) {cl : Clause}
    (hcl : cl ∈ h.clauses) : W4.argsIn (W4.sigOf p) cl.body = true := by
  have h' := frag_argsOk hf
  simp only [W4.progArgsOk, Bool.and_eq_true, List.all_eq_true] at h'
  exact (h'.1.2 h hh).1 cl hcl

theorem frag_fin_argsIn (hf : Frag p) {h : HandlerDecl} (hh : h ∈ p.handlers) {fb : Expr}
    (hb : h.finBody = some fb) : W4.argsIn (W4.sigOf p) fb = true := by
  have h' := frag_argsOk hf
  simp only [W4.progArgsOk, Bool.and_eq_true, List.all_eq_true] at h'
  have := (h'.1.2 h hh).2
  rw [hb] at this
  simpa using this

end KW.Soundness
