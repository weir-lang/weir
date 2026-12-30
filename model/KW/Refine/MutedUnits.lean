/-
The units' summaries in a round of a W₂ or W₃ program: `clauseWithTy`'s muted probe fixes only
answer types that are `mut_ok`, not the error type and not `R`, so every converged round's
summaries satisfy `AnswersOK` (`mut_answersOK`). A function or drop-glue unit runs in the mode
`weak`, a handler unit `outer`, its probe `probe` (S1b), a clause body that borrows a mode `cl`
within its clause (decision 3520); each unit's start switches mode (`mut_reset_to`).
-/
module

public import KW.Refine.MutedClause
public import KW.Refine.Bridge
public import KW.Refine.SimDefs

@[expose] public section
open KW.Check
namespace KW.Refine

def mut_fok (o : Option CTy) : Prop :=
  ∀ t, o = some t → mut_ok t = true ∧ t ≠ .err ∧ t ≠ .never ∧ t.isAnswer = false

/-- From a state of a unit mode (outside the probe), `m` ends in one. -/
def PSU {α} (p : Program) (m : Check.M α) (Q : α → Prop) : Prop :=
  ∀ md s, md.hinted = false → MI p md s →
    (∃ md', md'.hinted = false ∧ MI p md' (m.run s).2) ∧ Q (m.run s).1

section
variable {p : Program} {α β : Type}

theorem psu_of_psx {md' : Md} {m : Check.M α} {Q : α → Prop} (h' : md'.hinted = false)
    (h : ∀ md, md.hinted = false → PSX p md md' m Q) : PSU p m Q := fun md s hmd hs =>
  let r := h md hmd s hs; ⟨⟨md', h', r.1⟩, r.2⟩

theorem psu_of_ps {m : Check.M α} {Q : α → Prop} (h : ∀ md, PS p md m Q) : PSU p m Q :=
  fun md s hmd hs => let r := h md s hs; ⟨⟨md, hmd, r.1⟩, r.2⟩

theorem psu_bind {x : Check.M α} {f : α → Check.M β} {Q1 : α → Prop} {Q : β → Prop}
    (hx : PSU p x Q1) (hf : ∀ a, Q1 a → PSU p (f a) Q) : PSU p (x >>= f) Q := fun md s hmd hs => by
  obtain ⟨⟨md1, h1, hs1⟩, hq⟩ := hx md s hmd hs
  exact hf _ hq md1 _ h1 hs1

/-- A unit's start: a fresh context, in mode `md'` (outside the probe). -/
theorem mut_reset_to {md md' : Md} {s : St} (hmd : md.hinted = false) (hs : MI p md s)
    (ha : md'.isArm = false := by rfl) :
    MI p md' { s with ctx := {}, flow := {}, aborted := [], handed := [] } :=
  ⟨hs.prog, hs.known, hs.reached, ⟨fun _ hl => (by simp at hl), fun _ _ hsc => (by simp at hsc)⟩,
    ⟨⟨fun _ => rfl, fun _ h => (by cases h)⟩, fun _ h => (by cases h), fun _ h => (by cases h),
      ScpOK_empty ha⟩,
    ⟨hs.hint.1, fun _ => hs.hint.2 hmd⟩, hs.abortTys⟩

end

/-- `clauseWithTy`'s probe runs in mode `probe`, from and back to the handler unit's `outer`. -/
theorem mut_clauseWithTy {p : Program} (hw : DeclW3 p) (n : Nat) (h : HandlerDecl)
    (i8 : ∀ (cl : Clause) (op : OpDecl) (i : List (String × CapInfo)) (w : CTy) (r : Eff) (o : Option Eff),
      cl ∈ h.clauses → mut_ok w = true → mut_op op →
      PS p .probe (chkClause n h cl op i w r o) fun c =>
        (isTailLike cl.kind = false → mut_ok c.ty = true) ∧ ∀ (t : CTy), c.abortTy = some t → mut_ok t = true)
    (i9 : ∀ (fb : Expr) (info : CapInfo) (i : List (String × CapInfo)) (w : CTy) (r : Eff),
      h.finBody = some fb → mut_ok w = true → PS p .probe (chkFinally n h fb info i w r) fun _ => True)
    (inst : List (String × CapInfo)) (info : CapInfo) :
    PS p .outer (clauseWithTy (n + 1) h inst info) mut_fok := by
  show PSX p .outer .outer _ _
  rw [clauseWithTy]
  refine psx_bind (PS.x mut_prog) fun p' hp' => ?_
  subst hp'
  refine psx_bind (PS.x mut_get) fun s0 hs0 => ?_
  dsimp only
  have h0 : s0.answerHint = none := hs0.hint.2 rfl
  have hres : ∀ s, MI p' .probe s →
      MI p' .outer { s with mute := s.mute - 1, answerHint := s0.answerHint } :=
    fun s hs => ⟨hs.prog, hs.known, hs.reached, hs.locals,
      ⟨⟨fun e => (by cases e), hs.clause.1.2⟩, hs.clause.2⟩,
      ⟨fun t ht => (by rw [h0] at ht; cases ht), fun _ => h0⟩, hs.abortTys⟩
  have hint : ∀ s, MI p' .probe s → mut_fok s.answerHint.join := fun s hs t ht => by
    cases h1 : s.answerHint with
    | none => rw [h1] at ht; cases ht
    | some o => rw [h1] at ht; exact hs.hint.1 t (by rw [h1]; simpa using ht)
  refine psx_bind (md1 := .probe) (psx_modify fun s hs => ⟨hs.prog, hs.known, hs.reached, hs.locals,
    ⟨⟨fun e => (by cases e), hs.clause.1.2⟩, hs.clause.2⟩, ⟨fun t ht => (by cases ht),
      fun e => (by cases e)⟩, hs.abortTys⟩) fun _ _ => ?_
  refine psx_bind (PS.x (mut_forIn mut_fok ?_ (fun _ h => by cases h))) fun fx hfx => ?_
  · intro cl hcl acc hacc
    split
    · rename_i op hop
      have ho := mut_opDecl hw hop
      refine mut_bind (i8 cl op inst _ _ _ hcl rfl ho) fun c hc => mut_bind mut_get fun s1 hs1 => ?_
      have hty : ∀ t, (match cl.kind with
          | Kind.tail => none
          | Kind.terminal => none
          | Kind.fallible => c.abortTy
          | _ => some c.ty) = some t → mut_ok t = true := by
        intro t ht
        split at ht
        · cases ht
        · cases ht
        · exact hc.2 t ht
        · cases ht; exact hc.1 (by cases hk : cl.kind <;> simp_all [isTailLike])
      have key : mut_fok ((Option.filter
          (fun t => !(t == CTy.never || t == CTy.err || t.isAnswer || t.hasErr || t.hasAnswer))
          (match cl.kind with
            | Kind.tail => none
            | Kind.terminal => none
            | Kind.fallible => c.abortTy
            | _ => some c.ty)).orElse fun _ => s1.answerHint.join) := by
        intro t ht
        cases hf : Option.filter
            (fun t => !(t == CTy.never || t == CTy.err || t.isAnswer || t.hasErr || t.hasAnswer))
            (match cl.kind with
              | Kind.tail => none
              | Kind.terminal => none
              | Kind.fallible => c.abortTy
              | _ => some c.ty) with
        | none => rw [hf] at ht; exact hint s1 hs1 t ht
        | some u =>
          rw [hf] at ht
          cases ht
          obtain ⟨hm, hc'⟩ := Option.filter_eq_some_iff.mp hf
          refine ⟨hty _ hm, fun he => ?_, fun he => ?_, ?_⟩
          · subst he; simp at hc'
          · subst he; simp at hc'
          · simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hc'; exact hc'.1.1.2
      exact mut_ite (mut_pure key) (mut_pure key)
    · exact mut_pure hacc
  split
  · split
    · refine psx_bind (PS.x (mut_discard (mut_mono (i9 _ _ _ _ _ ‹_› rfl) fun _ _ => trivial)))
        fun _ _ => ?_
      refine psx_bind (PS.x mut_get) fun s2 hs2 => psx_bind (psx_modify hres) fun _ _ => ?_
      exact PS.x (mut_pure (hint s2 hs2))
    · exact psx_bind (psx_modify hres) fun _ _ => PS.x (mut_pure hfx)
  · exact psx_bind (psx_modify hres) fun _ _ => PS.x (mut_pure hfx)
macro_rules | `(tactic| mut_side) => `(tactic| exact (‹mut_fok (some _)› _ rfl).1)
set_option hygiene false in
macro_rules | `(tactic| mut_atom) => `(tactic| first | apply mut_hpre | apply mut_hcw | apply mut_hfin | apply mut_hcls | apply mut_hblk)

/-- A handler unit runs in mode `outer` from its fresh context on. -/
theorem mut_chkHandlerBody {p : Program} (hw : DeclW3 p) {n : Nat} (hc : MutChk p n)
    (hc1 : MutChk p (n + 1)) (h : HandlerDecl) (hh : mut_hd h) (hb : UnitBounds) :
    ∀ md, md.hinted = false → PSX p md .outer (chkHandlerBody (n + 1) h hb) mut_sum := by
  intro md hmd
  obtain ⟨-, -, -, -, -, -, -, i8, i9, -⟩ := hc
  obtain ⟨-, -, -, -, -, -, j7, -, j9, j10⟩ := hc1
  have mut_hcw : ∀ inst info, PS p .outer (clauseWithTy (n + 1) h inst info) mut_fok := fun inst info =>
    mut_clauseWithTy hw n h
      (fun cl op i w r o hcl hw' hop => i8 .probe h cl op i w r o (by decide) hh hcl hop hw')
      (fun fb info i w r hf hw' => i9 .probe h fb info i w r (by decide) hh hf hw') inst info
  have mut_hpre : ∀ i sg, PS p .outer (precheck (n + 1) h i sg) fun _ => True := fun i sg =>
    j10 .outer h i sg (by decide) hh
  have mut_hfin : ∀ fb info i w r, h.finBody = some fb → mut_ok w = true →
      PS p .outer (chkFinally (n + 1) h fb info i w r) fun _ => True := fun fb info i w r =>
    j9 .outer h fb info i w r (by decide) hh
  have mut_hcls : ∀ ed i w r effs, (∀ od ∈ ed.ops, mut_op od) → mut_ok w = true →
      PS p .outer (chkClauses (n + 1) h ed i w r effs) fun _ => True := fun ed i w r effs =>
    j7 .outer h ed i w r effs (by decide) hh
  rw [chkHandlerBody]
  refine psx_bind (md1 := .outer) (psx_modify fun s hs => mut_reset_to hmd hs) fun _ _ => ?_
  show PS p .outer _ _
  mut_tac
  all_goals try first
    | (intro hi h' t ht; cases h'; cases ht; done)
    | (intro hi h' t ht; cases h'; cases ht; exact ‹mut_fok (some _)› _ rfl)

theorem mut_constraints {p : Program} {md : Md} (b) : PS p md (constraints b) fun _ => True := by
  unfold constraints; mut_tac

/-- Bounds inference over a unit `body` that ends in mode `mdb`. -/
theorem mut_infer {p : Program} {iface : Bool} {body : UnitBounds → Check.M Summary} (mdb : Md)
    (hmdb : mdb.hinted = false) (hb : ∀ b md, md.hinted = false → PSX p md mdb (body b) mut_sum) :
    ∀ n b md, md.hinted = false → PSX p md mdb (infer iface body n b) fun r => mut_sum r.2 := by
  intro n
  induction n with
  | zero =>
    intro b md hmd
    rw [infer]
    refine psx_bind (PS.x (by mut_tac)) fun _ _ => psx_bind (hb b md hmd) fun sm hsm => ?_
    refine psx_bind (PS.x (mut_constraints b)) fun _ _ => psx_bind (PS.x (by mut_tac)) fun _ _ => ?_
    exact PS.x (mut_pure hsm)
  | succ n ih =>
    intro b md hmd
    rw [infer]
    refine psx_bind (PS.x (by mut_tac)) fun _ _ => psx_bind (hb b md hmd) fun sm hsm => ?_
    refine psx_bind (PS.x (mut_constraints b)) fun _ _ => psx_bind (PS.x (by mut_tac)) fun _ _ => ?_
    dsimp only
    split
    · exact PS.x (mut_pure hsm)
    · exact psx_bind (PS.x (by mut_tac)) fun _ _ => ih _ mdb hmdb

def mut_fnOK (fd : FnDecl) : Prop :=
  codeS1 fd.body = true ∧ (∀ q ∈ fd.params, W4.tyW4 q.ty = true) ∧ W4.retW4 fd.ret = true

macro_rules | `(tactic| mut_side) => `(tactic| exact mut_of_tyW4 (‹mut_fnOK _›.2.1 _ ‹_›))
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_of_retW4 ‹mut_fnOK _›.2.2)
macro_rules | `(tactic| mut_side) => `(tactic| exact ‹mut_fnOK _›.1)
macro_rules | `(tactic| mut_side) => `(tactic| (intro _hi _h; cases _h))

/-- A W₄ type names no region: resolving its regions changes nothing. -/
theorem resolveTy_tyW4 (amb res) {t : Ty} (h : W4.tyW4 t = true) : resolveTy amb res t = CTy.of t := by
  induction t with
  | ref u ih => simp only [resolveTy, CTy.of, ih (by simpa [W4.tyW4] using h)]
  | _ => first | rfl | simp_all [W4.tyW4, W2.tyW2]

/-- A W₄ result type in its function's body is its type as written. -/
theorem sigTy_retW4 (p : Program) (f : FnDecl) {t : Ty} (h : W4.retW4 t = true) :
    sigTy p f t = CTy.of t := by
  unfold sigTy; split
  · rfl
  · by_cases hn : t = .never
    · subst hn; rfl
    · exact resolveTy_tyW4 _ _ (tyW4_of_retW4 h hn)

/-- A W₄ parameter's type in its function's body is its type as written. -/
theorem paramTy_tyW4 (p : Program) (f : FnDecl) {q : Param} (h : W4.tyW4 q.ty = true) :
    paramTy p f q = CTy.of q.ty := by
  have hb : bindsRegionTy q.ty = false := by
    generalize q.ty = t at h ⊢
    cases t <;> (try cases ‹Ty›) <;> simp_all [bindsRegionTy, W4.tyW4, W2.tyW2]
  simp only [paramTy, hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte, sigTy]
  split <;> simp [resolveTy_tyW4 _ _ h]

macro_rules | `(tactic| mut_side) => `(tactic|
  (rw [sigTy_retW4 _ _ ‹mut_fnOK _›.2.2]; exact Or.inl (mut_of_retW4 ‹mut_fnOK _›.2.2)))

macro_rules | `(tactic| mut_side) => `(tactic|
  (rw [paramTy_tyW4 _ _ (‹mut_fnOK _›.2.1 _ ‹_›)]; first
    | exact mut_of_tyW4 (‹mut_fnOK _›.2.1 _ ‹_›)
    | exact Or.inl (okm_of_ok _ (mut_of_tyW4 (‹mut_fnOK _›.2.1 _ ‹_›)) (isAnswer_of _))
    | exact okm_of_ok _ (mut_of_tyW4 (‹mut_fnOK _›.2.1 _ ‹_›)) (isAnswer_of _)))

/-- `heldBorrow` is the identity on the refinement's programs: their structs have no fields and
their enums' payloads are scalars, so no member type carries a borrow (decision 4572). -/
def HeldId (p : Program) : Prop := ∀ u, heldBorrow p u = u

theorem heldId_of {p : Program} (hf : FragW4R p) (hw : DeclW3 p) : HeldId p := by
  have hsc : ∀ t : Ty, W2.payloadW2 t = true → carriesBorrow p (CTy.of t) = false := by
    intro t ht
    cases t <;> simp_all [W2.payloadW2, CTy.of, carriesBorrow]
  intro u
  cases u with
  | struct n | hstruct n _ =>
    unfold heldBorrow
    cases hs : structDecl p n with
    | none => simp [hs]
    | some sd => simp [hs, hw.bare sd (List.mem_of_find?_eq_some hs)]
  | enum n =>
    unfold heldBorrow
    cases he : enumDecl p n with
    | none => simp [he]
    | some e =>
      have hpay := (fragR_enum hf e (List.mem_of_find?_eq_some he)).2
      have hnil : ((e.variants.flatMap (·.payload)).map CTy.of).filter (carriesBorrow p) = [] := by
        simp only [List.filter_eq_nil_iff, List.mem_map, List.mem_flatMap]
        rintro _ ⟨t, ⟨v, hv, ht⟩, rfl⟩
        simp [hsc t (hpay v hv t ht)]
      simp [he, hnil]
  | _ => simp [heldBorrow]

macro_rules | `(tactic| mut_side) => `(tactic| exact ‹HeldId _›)

/-- The pointee referent of a parameter of a `mut_ok` type is a local of a `mut_ok` type. -/
theorem mut_pointeeReferent {p : Program} {md : Md} {t : CTy} (x l r) (hid : HeldId p)
    (h : mut_ok t = true) : PS p md (pointeeReferent x t l r) fun _ => True := by
  unfold pointeeReferent
  refine mut_bind mut_prog fun _ hp => ?_
  subst hp
  split
  · rename_i u hu
    have hu' : mut_ok u = true ∧ u.isAnswer = false := by
      split at hu <;> cases hu
      · simp only [mut_ok, Bool.and_eq_true, Bool.not_eq_true'] at h; exact ⟨h.1.1, h.2⟩
      · simp [mut_ok] at h; exact ⟨h.1.1, h.2⟩
    split
    · exact mut_pure trivial
    · rw [hid u]
      exact mut_bind mut_getCtx fun _ _ =>
        mut_bind_true (mut_newLocal _ _ (okm_of_ok _ hu'.1 hu'.2)) fun _ => by mut_tac
  · exact mut_pure trivial
atom_register ps mut_pointeeReferent

/-- What a parameter receives below its referent, in a program without `&mut`: its pointee's
referent alone (`receiveParam_free`). -/
theorem mut_receiveParam {p : Program} {md : Md} {t : CTy} (q x l r) (hid : HeldId p)
    (h : mut_ok t = true) (hum : Check.usesMut q = false) :
    PS p md (receiveParam q x t l r) fun _ => True := by
  rw [receiveParam_free hum]; exact mut_pointeeReferent x l r hid h
atom_register ps mut_receiveParam

theorem mut_markLent {p : Program} {md : Md} (q f ps) (hum : Check.usesMut q = false) :
    PS p md (markLent q f ps) fun _ => True := by
  rw [markLent_free hum]; exact mut_pure trivial
atom_register ps mut_markLent

/-- A function unit runs in mode `weak` from its fresh context on (S1b). -/
theorem mut_chkFnInst {p : Program} {n : Nat} (hc : MutChk p n) (hid : HeldId p)
    (hum : Check.usesMut p = false) (f : FnDecl) (hf : mut_fnOK f) (sigs) :
    ∀ md, md.hinted = false → PSX p md .weak (chkFnInst n f sigs) mut_sum := by
  intro md hmd
  obtain ⟨-, -, j3, -⟩ := hc
  have mut_hblk : PS p .weak (chkBlock n f.body) fun i => okm .weak i.ty = true :=
    j3 .weak _ (codeT_of_code _ hf.1) (MC_weak _)
  rw [chkFnInst]
  refine psx_bind (md1 := .weak) (psx_modify fun s hs => mut_reset_to hmd hs) fun _ _ => ?_
  show PS p .weak _ _
  mut_tac

/-- `ownGlueFields` of a struct without fields binds nothing. -/
theorem mut_ownGlueFields_nil {p : Program} {md : Md} {sd : StructDecl} (hfs : sd.fields = []) :
    PS p md (ownGlueFields sd) fun _ => True := by
  unfold ownGlueFields
  simp only [hfs, List.isEmpty_nil, ↓reduceIte]
  exact mut_pure trivial

/-- A drop-glue unit runs in mode `weak` from its fresh context on. -/
theorem mut_chkDropInst {p : Program} {n : Nat} (hc : MutChk p n) (sd : StructDecl) (body : Expr)
    (hb : codeS1 body = true) (hfs : sd.fields = []) (sigs) :
    ∀ md, md.hinted = false → PSX p md .weak (chkDropInst n sd body sigs) mut_sum := by
  intro md hmd
  obtain ⟨-, -, j3, -⟩ := hc
  have mut_hblk : PS p .weak (chkBlock n body) fun i => okm .weak i.ty = true :=
    j3 .weak _ (codeT_of_code _ hb) (MC_weak _)
  have mut_hown := mut_ownGlueFields_nil (p := p) (md := .weak) hfs
  rw [chkDropInst]
  refine psx_bind (md1 := .weak) (psx_modify fun s hs => mut_reset_to hmd hs) fun _ _ => ?_
  show PS p .weak _ _
  mut_tac

macro_rules | `(tactic| mut_side) => `(tactic| exact mut_fnDecl ‹_› ‹_›)

theorem mut_dropBody {p : Program} (hw : DeclW3 p) {n : String} {sd : StructDecl} {body : Expr}
    (hs : structDecl p n = some sd) (hb : sd.drop = some body) : codeS1 body = true :=
  (mut_frag hw).2.1 sd (List.mem_of_find?_eq_some hs) body hb

theorem mut_dropBare {p : Program} (hw : DeclW3 p) {n : String} {sd : StructDecl}
    (hs : structDecl p n = some sd) : sd.fields = [] :=
  hw.bare sd (List.mem_of_find?_eq_some hs)

theorem mut_sum_map {s : Summary} {b : UnitBounds} (h : mut_sum s) :
    mut_sum { s with bounds := b.caps, handler := s.handler.map fun hi =>
      { hi with answer := (match hi.answer with | .open_ _ => .open_ b.answer | a => a),
                resume := b.resume } } := by
  intro hi hm t ht
  cases hs : s.handler with
  | none => rw [hs] at hm; cases hm
  | some hi0 =>
    rw [hs] at hm
    cases hm
    cases ha : hi0.answer with
    | open_ k => simp [ha] at ht
    | fixed u =>
      simp only [ha] at ht
      cases ht
      exact h hi0 hs _ ha

macro_rules | `(tactic| mut_side) => `(tactic| exact mut_dropBody ‹_› ‹_› ‹_›)
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_dropBare ‹_› ‹_›)
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_sum_map ‹_›)
theorem mut_undeclaredWrites {p : Program} {md : Md} (h : HandlerDecl) :
    PS p md (undeclaredWrites h) fun _ => True := by
  unfold undeclaredWrites; mut_tac
mut_register mut_undeclaredWrites
theorem mut_cellBorrows {p : Program} {md : Md} (h : HandlerDecl) :
    PS p md (cellBorrows h) fun _ => True := by
  unfold cellBorrows; mut_tac
mut_register mut_cellBorrows

/-- Each unit switches to its own mode at its start, so a round's states are in a unit mode. -/
theorem mut_chkInst {p : Program} (hf : FragW4R p) (hw : DeclW3 p) {n : Nat} (hc : MutChk p n)
    (hc1 : MutChk p (n + 1)) (u : Check.Inst) : PSU p (chkInst (n + 1) u) mut_sum := by
  have hid := heldId_of hf hw
  rw [chkInst]
  refine psu_bind (psu_of_ps fun _ => mut_prog) fun p' hp' => ?_
  subst hp'
  cases u with
  | body f =>
    dsimp only
    split
    · exact psu_of_ps fun _ => mut_pure fun _ h => by cases h
    · rename_i fd hfd
      have hum := usesMut_false hf hw
      have hf : mut_fnOK fd := mut_fnDecl hw hfd
      split
      · exact psu_of_psx (by decide) (mut_chkFnInst hc1 hid hum fd hf _)
      · split
        · exact psu_of_psx (by decide) (mut_chkFnInst hc1 hid hum fd hf _)
        · refine psu_bind (psu_of_psx (md' := .weak) (by decide) (mut_infer .weak (by decide)
            (fun b md hmd => mut_chkFnInst hc1 hid hum fd hf _ md hmd) _ _)) fun r hr => ?_
          obtain ⟨b, s⟩ := r
          exact psu_of_ps fun _ => by mut_tac
  | handler hn =>
    dsimp only
    split
    · exact psu_of_ps fun _ => mut_pure fun _ h => by cases h
    · rename_i h hh
      have hh' := mut_handlerDecl hf hw hh
      refine psu_bind (psu_of_psx (md' := .outer) (by decide) (mut_infer .outer (by decide)
        (fun b md hmd => mut_chkHandlerBody hw hc hc1 h hh' b md hmd) _ _)) fun r hr => ?_
      obtain ⟨b, s⟩ := r
      exact psu_of_ps fun _ => by mut_tac
  | drop sn =>
    dsimp only
    split
    · exact psu_of_ps fun _ => mut_pure fun _ h => by cases h
    · rename_i sd hsd
      split
      · exact psu_of_ps fun _ => mut_pure fun _ h => by cases h
      · rename_i body hbody
        have hb := mut_dropBody hw hsd hbody
        have hfs := mut_dropBare hw hsd
        split
        · exact psu_of_psx (by decide) (mut_chkDropInst hc1 sd body hb hfs _)
        · refine psu_bind (psu_of_psx (md' := .weak) (by decide) (mut_infer .weak (by decide)
            (fun b md hmd => mut_chkDropInst hc1 sd body hb hfs _ md hmd) _ _)) fun r hr => ?_
          obtain ⟨b, s⟩ := r
          exact psu_of_ps fun _ => by mut_tac

/-- The loop invariant of a round: the entries so far are the first reached instances', in order,
with `mut_sum` summaries; the state is in a unit mode. -/
def mut_J (p : Program) (a : Nat) (out : List Res) (s : St) : Prop :=
  (∃ md, md.hinted = false ∧ MI p md s) ∧ out.length = a ∧ out.map (·.1) = s.reached.take a ∧
    ∀ x ∈ out, mut_sum x.2.1

theorem mut_round_loop {p : Program} {f : Nat → List Res → Check.M (ForInStep (List Res))}
    (hf : ∀ i out s, mut_J p i out s → ((f i out).run s = (.done out, s)) ∨
      ∃ r, ((f i out).run s).1 = .yield (out ++ [r]) ∧ mut_J p (i + 1) (out ++ [r]) ((f i out).run s).2) :
    ∀ n a out s, mut_J p a out s → ∃ b, mut_J p b ((forIn (List.range' a n) out f).run s).1
      ((forIn (List.range' a n) out f).run s).2 := by
  intro n
  induction n with
  | zero => exact fun a out s h => ⟨a, h⟩
  | succ n ih =>
    intro a out s hs
    rw [List.range'_succ, List.forIn_cons, run_bind]
    rcases hf a out s hs with he | ⟨r, he, hj⟩
    · rw [he]; exact ⟨a, hs⟩
    · rw [he]; exact ih (a + 1) (out ++ [r]) _ hj

theorem mut_round_loop' {p : Program} {f : Nat → List Res → Check.M (ForInStep (List Res))}
    {P : List Res → Prop} (hP : ∀ b out s, mut_J p b out s → P out)
    (hf : ∀ i out s, mut_J p i out s → ((f i out).run s = (.done out, s)) ∨
      ∃ r, ((f i out).run s).1 = .yield (out ++ [r]) ∧ mut_J p (i + 1) (out ++ [r]) ((f i out).run s).2)
    (n a : Nat) (out : List Res) (s : St) (hs : mut_J p a out s) :
    P ((forIn (List.range' a n) out f).run s).1 :=
  let ⟨b, hb⟩ := mut_round_loop hf n a out s hs
  hP b _ _ hb

theorem mut_runRound {p : Program} (hf : FragW4R p) (hw : DeclW3 p) (hc : ∀ n, MutChk p n)
    {div : List String} {K : List (Check.Inst × Summary)} {roots : List Check.Inst}
    (hK : mut_known K) (hr : roots.Nodup) :
    (∀ x ∈ runRound p div K roots, mut_sum x.2.1) ∧ ((runRound p div K roots).map (·.1)).Nodup := by
  have hci : ∀ u, PSU p (chkInst fuel u) mut_sum := fun u =>
    mut_chkInst hf hw (hc 9999) (hc 10000) u
  unfold runRound
  dsimp only
  rw [run'_forIn, List.range_eq_range']
  have hinit : mut_J p 0 []
      { prog := p, diverging := div, known := K, reached := roots, reach := reachMap p } :=
    ⟨⟨.weak, by decide, rfl, hK, hr, ⟨fun l hl => (by simp at hl), fun _ _ hsc => (by simp at hsc)⟩,
      ⟨⟨fun _ => rfl, fun c h => (by cases h)⟩, fun t h => (by cases h), fun g h => (by cases h), trivial⟩,
      ⟨fun t h => (by cases h), fun _ => rfl⟩, fun t h => (by cases h)⟩, rfl, (by simp),
      fun x h => (by cases h)⟩
  refine mut_round_loop' (P := fun out => (∀ x ∈ out, mut_sum x.2.1) ∧ (out.map (·.1)).Nodup)
    (fun b out s ⟨⟨_, _, hm⟩, hl, hk, hs⟩ =>
      ⟨hs, by rw [hk]; exact hm.reached.sublist (List.take_sublist _ _)⟩)
    ?_ maxInsts 0 [] _ hinit
  · intro i out s ⟨⟨md, hmd, hm⟩, hl, hk, hs⟩
    rw [run_get_bind]
    split
    · rename_i u hu
      right
      let s0 : St := { s with diags := [], checking := u.key }
      have hm0 : MI p md s0 := ⟨hm.prog, hm.known, hm.reached, hm.locals, hm.clause, hm.hint, hm.abortTys⟩
      have h1 := hci u md s0 hmd hm0
      have k := frI_chkInst fuel u s0
      refine ⟨(u, ((chkInst fuel u).run s0).1, ((chkInst fuel u).run s0).2.diags), rfl, h1.1, by simp [hl], ?_, ?_⟩
      · have hlt : i < s.reached.length := (List.getElem?_eq_some_iff.mp hu).1
        obtain ⟨t, ht⟩ := k.reached
        simp only [List.map_append, List.map_cons, List.map_nil, hk]
        change _ = List.take (i + 1) ((chkInst fuel u).run s0).2.reached
        rw [← ht, List.take_append_of_le_length (show i + 1 ≤ s.reached.length by omega), List.take_add_one, hu]
        rfl
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hs x hx
        · rw [List.mem_singleton] at hx; subst hx; exact h1.2
    · rename_i hu
      left
      rfl


theorem mut_rounds_go {p : Program} (hf : FragW4R p) (hw : DeclW3 p) (hc : ∀ n, MutChk p n) {roots : List Check.Inst}
    (hr : roots.Nodup) : ∀ n hist res, (∀ K ∈ hist, mut_known K) →
      ((∀ x ∈ res, mut_sum x.2.1) ∧ (res.map (·.1)).Nodup) →
      (∀ x ∈ (rounds.go p roots [] n hist res).1, mut_sum x.2.1) ∧
        ((rounds.go p roots [] n hist res).1.map (·.1)).Nodup := by
  intro n
  induction n with
  | zero => intro hist res _ hres; simpa [rounds.go] using hres
  | succ n ih =>
    intro hist res hh _
    have hk : mut_known (hist.headD []) := by
      cases hist with
      | nil => intro x hx; cases hx
      | cons K hist => exact hh K List.mem_cons_self
    have h1 := mut_runRound (div := diverging p) hf hw hc hk hr
    rw [rounds.go]
    generalize runRound p (diverging p) (hist.headD []) roots = R at h1 ⊢
    dsimp only
    split
    · exact h1
    · split
      · exact h1
      · refine ih _ _ (fun K hK => ?_) h1
        rcases List.mem_cons.mp hK with rfl | hK
        · intro x hx
          obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hx
          exact h1.1 r hr'
        · exact hh K hK

theorem mut_len_le : ∀ {l m : List Check.Inst}, l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, hn, hs => by
    have ha : a ∈ m := hs a List.mem_cons_self
    obtain ⟨hal, hl⟩ := List.nodup_cons.mp hn
    have := mut_len_le (m := m.erase a) hl fun x hx =>
      (List.mem_erase_of_ne (fun h => hal (by subst h; exact hx))).2 (hs x (List.mem_cons_of_mem _ hx))
    rw [List.length_erase_of_mem ha] at this
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem mut_nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ (l : List α), l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: as => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.2 ⟨fun h => ?_, mut_nodup_eraseDups _⟩
    rw [List.mem_eraseDups, List.mem_filter] at h
    simp at h
  termination_by l => l.length
  decreasing_by simp_wf; exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem mut_roots_nodup {p : Program} (hn : NamesUnique p) : (rootsOf p).Nodup := by
  unfold rootsOf unitRoots
  have h1 : ((p.fns.map (·.name)).eraseDups.map Inst.body).Nodup :=
    (mut_nodup_eraseDups _).map _ fun _ _ h (e : Inst.body _ = Inst.body _) => h (by cases e; rfl)
  have h2 : ((p.handlers.map (·.name)).eraseDups.map Inst.handler).Nodup :=
    (mut_nodup_eraseDups _).map _ fun _ _ h (e : Inst.handler _ = Inst.handler _) => h (by cases e; rfl)
  have h3 : ((p.structs.filter (·.drop.isSome)).map (Inst.drop ·.name)).Nodup := by
    have : ((p.structs.filter (·.drop.isSome)).map (·.name)).Nodup :=
      hn.2.sublist ((List.filter_sublist).map _)
    have h4 : ((((p.structs.filter (·.drop.isSome)).map (·.name))).map Inst.drop).Nodup :=
      this.map Inst.drop (fun _ _ h e => h (Inst.drop.inj e))
    rw [List.map_map] at h4
    exact h4
  rw [← List.append_assoc]
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨h1, h2, ?_⟩, h3, ?_⟩
  · intro a ha b hb; simp only [List.mem_map] at ha hb
    obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, rfl⟩ := hb; exact fun h => by cases h
  · intro a ha b hb; simp only [List.mem_append, List.mem_map] at ha hb
    obtain ⟨_, _, rfl⟩ := hb
    rcases ha with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact fun h => by cases h
/-- Where the units are W₂ or W₃ code (`DeclW3`), every handler summary of a converged round is
`mut_sum`. -/
theorem mut_converged_sum {p : Program} (hf : FragW4R p) (hw : DeclW3 p) (hn : NamesUnique p)
    {K : List (Check.Inst × Summary)}
    (hK : Converged p K) : ∀ hn sm, K.lookup (Check.Inst.handler hn) = some sm → mut_sum sm := by
  have hc : ∀ n, MutChk p n := mut_chk hf hw
  have hroots := mut_roots_nodup hn
  obtain ⟨hR, hst⟩ := hK
  have hR1 := mut_rounds_go hf hw hc hroots maxRounds [] [] (fun _ h => by cases h)
    ⟨fun _ h => (by cases h), List.nodup_nil⟩
  unfold rounds at hR
  rw [hR] at hR1
  dsimp only at hR1
  obtain ⟨hsum, hnd⟩ := hR1
  generalize runRound p (diverging p) K (rootsOf p) = R at hsum hnd hst
  have hst' := hst
  unfold stable at hst'
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.length_map] at hst'
  have hsub : ∀ u ∈ R.map (·.1), u ∈ K.map (·.1) := by
    intro u hu
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
    have := stable_lookup hst (List.mem_map.mpr ⟨r, hr, rfl⟩)
    exact List.mem_map.mpr ⟨_, mut_lookup_mem this, rfl⟩
  intro hn sm hl
  have hu : Check.Inst.handler hn ∈ R.map (·.1) := by
    refine Classical.byContradiction fun hno => ?_
    have h2 := mut_len_le (List.nodup_cons.mpr ⟨hno, hnd⟩) fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_map_of_mem (f := fun x : Check.Inst × Summary => x.1) (mut_lookup_mem hl)
      · exact hsub x hx
    simp only [List.length_cons, List.length_map] at h2
    omega
  obtain ⟨r, hr, hre⟩ := List.mem_map.mp hu
  have hl2 := stable_lookup hst (List.mem_map.mpr ⟨r, hr, rfl⟩)
  rw [hre, hl] at hl2
  cases hl2
  exact hsum r hr

/-- Where the units are W₂ or W₃ code (`DeclW3`), every converged round's summaries fix only
answer types without the error type (Units2's `AnswersOKAt`). -/
theorem mut_answersOK {p : Program} (hf : FragW4R p) (hw : DeclW3 p) (hn : NamesUnique p) :
    ∀ K, Converged p K → AnswersOK K := by
  intro K hK hn' sm hl hi hhi t ht
  have h := mut_converged_sum hf hw hn hK hn' sm hl hi hhi t ht
  exact mut_ok_hasErr h.1 h.2.1

/-- Every fixed handler answer the summaries hold is not `!`. -/
def AnswersLive (K : List (Check.Inst × Summary)) : Prop :=
  ∀ hn sm, K.lookup (Check.Inst.handler hn) = some sm → ∀ hi, sm.handler = some hi →
    ∀ t, hi.answer = .fixed t → t ≠ .never

/-- Where the units are W₂ or W₃ code (`DeclW3`), no converged round's summary fixes the answer
`!` (`clauseWithTy` keeps no `!`, and `answerMeets` writes no `!` hint). -/
theorem mut_answersLive {p : Program} (hf : FragW4R p) (hw : DeclW3 p) (hn : NamesUnique p) :
    ∀ K, Converged p K → AnswersLive K := by
  intro K hK hn' sm hl hi hhi t ht
  exact (mut_converged_sum hf hw hn hK hn' sm hl hi hhi t ht).2.2.1
end KW.Refine
