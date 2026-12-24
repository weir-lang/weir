/-
Handler instances in the scope invariants and the machine: what installing a `with`, entering
and leaving a clause, running `finally` and deactivating an instance do to `ScopeInv` (§8.14
ambient, §8.9 receiver-loan), and the specs of the machine helpers they use.
-/
module

public import KW.Soundness.StepFacts

@[expose] public section

namespace KW.Soundness

open KW.W2

/-! ## Instances that keep their kind -/

/-- `insts'` keeps every instance of `insts` at its kind and adds no root. -/
structure InstsSame (insts insts' : List Inst) : Prop where
  len : insts.length ≤ insts'.length
  kind : ∀ (x : Nat) (inst : Inst), insts[x]? = some inst →
    ∃ inst' : Inst, insts'[x]? = some inst' ∧ inst'.kind = inst.kind
  roots : ∀ (x : Nat) (inst' : Inst) (e : String), insts'[x]? = some inst' → inst'.kind = .root e →
    ∃ inst, insts[x]? = some inst ∧ inst.kind = .root e

theorem instsSame_upd (insts : List Inst) (i : Nat) {f : Inst → Inst} (hf : ∀ x, (f x).kind = x.kind) :
    InstsSame insts (upd insts i f) := by
  refine ⟨by rw [length_upd]; exact Nat.le_refl _, fun x inst h => ?_, fun x inst' e h he => ?_⟩
  · rw [getElem?_upd, h]
    split
    · exact ⟨f inst, rfl, hf inst⟩
    · exact ⟨inst, rfl, rfl⟩
  · rw [getElem?_upd] at h
    split at h
    · cases hx : insts[x]? with
      | none => rw [hx] at h; cases h
      | some a =>
        rw [hx] at h; cases h
        exact ⟨a, rfl, by rw [← hf a]; exact he⟩
    · exact ⟨inst', h, he⟩

theorem instsSame_append (insts : List Inst) {new : Inst} (hn : ∀ e, new.kind ≠ .root e) :
    InstsSame insts (insts ++ [new]) := by
  refine ⟨by simp, fun x inst h => ⟨inst, ?_, rfl⟩, fun x inst' e h he => ?_⟩
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  · by_cases hx : x < insts.length
    · rw [List.getElem?_append_left hx] at h; exact ⟨inst', h, he⟩
    · rw [List.getElem?_append_right (by omega)] at h
      cases hh : x - insts.length with
      | zero => rw [hh] at h; simp at h; subst h; exact absurd he (hn e)
      | succ m => rw [hh] at h; simp at h

theorem live_same {insts insts' : List Inst} (hs : InstsSame insts insts') {k : List Frame}
    {x : Nat} : Live insts k x ↔ Live insts' k x := by
  constructor
  · rintro (⟨inst, e, h1, h2⟩ | h | h)
    · obtain ⟨inst', h1', h2'⟩ := hs.kind _ _ h1; exact .inl ⟨inst', e, h1', h2'.trans h2⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (⟨inst', e, h1, h2⟩ | h | h)
    · obtain ⟨inst, h1', h2'⟩ := hs.roots _ _ _ h1 h2; exact .inl ⟨inst, e, h1', h2'⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)

theorem scoped_same {insts insts' : List Inst} (hs : InstsSame insts insts') :
    ∀ {k : List Frame}, Scoped insts k → Scoped insts' k
  | [], _ => trivial
  | f :: k, ⟨h1, h2, h3⟩ => by
    refine ⟨fun x hx => (live_same hs).mp (h1 x hx), ?_, scoped_same hs h3⟩
    cases f <;> simp only [FrameScoped] at h2 ⊢
    case withBody => exact h2
    all_goals
      obtain ⟨hn, inst, hd, caps, hi, hkd, hc⟩ := h2
      obtain ⟨inst', hi', he⟩ := hs.kind _ _ hi
      exact ⟨fun hl => hn ((live_same hs).mpr hl), inst', hd, caps, hi', he.trans hkd,
        fun x hx => (live_same hs).mp (hc x hx)⟩

theorem live_cons_clause {insts : List Inst} {k : List Frame} {x i : Nat} {op : String}
    {cs : List Nat} {ex : Bool} : Live insts (.clause i op cs ex :: k) x ↔ Live insts k x := by
  unfold Live; simp only [List.mem_cons, reduceCtorEq, false_or]

theorem live_cons_withOuter {insts : List Inst} {k : List Frame} {x i : Nat} :
    Live insts (.withOuter i :: k) x ↔ x = i ∨ Live insts k x := by
  unfold Live; simp only [List.mem_cons, Frame.withOuter.injEq, reduceCtorEq, false_or]
  constructor
  · rintro (h | (h | h) | h)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · rintro (h | h | h | h)
    · exact .inr (.inl (.inl h))
    · exact .inl h
    · exact .inr (.inl (.inr h))
    · exact .inr (.inr h)

theorem live_cons_finally {insts : List Inst} {k : List Frame} {x i : Nat} {v : Value} :
    Live insts (.finally i v :: k) x ↔ x = i ∨ Live insts k x := by
  unfold Live; simp only [List.mem_cons, Frame.finally.injEq, reduceCtorEq, false_or]
  constructor
  · rintro (h | h | ⟨v', ⟨h, -⟩ | h⟩)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inl h
    · exact .inr (.inr (.inr ⟨v', h⟩))
  · rintro (h | h | h | ⟨v', h⟩)
    · exact .inr (.inr ⟨v, .inl ⟨h, rfl⟩⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨v', .inr h⟩)

/-- An instance in scope exists. -/
theorem live_lt {insts : List Inst} {x : Nat} :
    ∀ {k : List Frame}, Scoped insts k → Live insts k x → x < insts.length := by
  intro k hs hl
  rcases hl with ⟨inst, e, h1, -⟩ | h | ⟨v, h⟩
  · exact (List.getElem?_eq_some_iff.mp h1).1
  · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem h
    obtain ⟨-, ⟨-, inst, -, -, h1, -⟩, -⟩ := scoped_append (pre := l1) hs
    exact (List.getElem?_eq_some_iff.mp h1).1
  · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem h
    obtain ⟨-, ⟨-, inst, -, -, h1, -⟩, -⟩ := scoped_append (pre := l1) hs
    exact (List.getElem?_eq_some_iff.mp h1).1

/-- A handler in scope has its capabilities in scope. -/
theorem live_caps {insts : List Inst} {i : Nat} {inst : Inst} {h : HandlerDecl} {caps : List Nat}
    (hi : insts[i]? = some inst) (hk : inst.kind = .user h caps) :
    ∀ {k : List Frame}, Scoped insts k → Live insts k i → ∀ x ∈ caps, Live insts k x := by
  intro k hs hl x hx
  rcases hl with ⟨inst', e, h1, h2⟩ | h | ⟨v, h⟩
  · rw [hi] at h1; cases h1; rw [hk] at h2; cases h2
  · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem h
    obtain ⟨-, ⟨-, inst', h', caps', h1, h2, h3⟩, -⟩ := scoped_append (pre := l1) hs
    rw [hi] at h1; cases h1; rw [hk] at h2; cases h2
    have := live_append (insts := insts) (pre := l1 ++ [.withOuter i]) (h3 x hx)
    rwa [List.append_assoc, List.singleton_append] at this
  · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem h
    obtain ⟨-, ⟨-, inst', h', caps', h1, h2, h3⟩, -⟩ := scoped_append (pre := l1) hs
    rw [hi] at h1; cases h1; rw [hk] at h2; cases h2
    have := live_append (insts := insts) (pre := l1 ++ [.finally i v]) (h3 x hx)
    rwa [List.append_assoc, List.singleton_append] at this

theorem getElem?_upd_some {α : Type} {l : List α} {n m : Nat} {f : α → α} {a : α}
    (h : (upd l n f)[m]? = some a) : ∃ b, l[m]? = some b ∧ (m = n → a = f b) ∧ (m ≠ n → a = b) := by
  rw [getElem?_upd] at h
  split at h
  · rename_i hm
    cases hb : l[m]? with
    | none => rw [hb] at h; cases h
    | some b => rw [hb] at h; cases h; exact ⟨b, rfl, fun _ => rfl, fun h' => absurd hm h'⟩
  · rename_i hm; exact ⟨a, h, fun h' => absurd h' hm, fun _ => rfl⟩

theorem frame_mem_tail {f g : Frame} {k : List Frame} (hm : f ∈ g :: k) (hne : f ≠ g) : f ∈ k := by
  rcases List.mem_cons.mp hm with h | h
  · exact absurd h hne
  · exact h

/-- A `withOuter` frame below frames that belong to no instance. -/
theorem withOuter_of_push {x : Nat} {push base : List Frame} (hp : ∀ g ∈ push, frameInst g = [])
    (h : Frame.withOuter x ∈ push ++ base) : Frame.withOuter x ∈ base := by
  rcases List.mem_append.mp h with h | h
  · exact absurd (hp _ h) (by simp [frameInst])
  · exact h

/-- What `finishWith` does to an instance: it is no longer active, and its fields are empty. -/
def finishInst (x : Inst) : Inst :=
  { x with active := false, fields := x.fields.map fun (n, _) => (n, none) }

@[simp] theorem finishInst_kind (x : Inst) : (finishInst x).kind = x.kind := rfl
@[simp] theorem finishInst_loan (x : Inst) : (finishInst x).loan = x.loan := rfl
@[simp] theorem finishInst_active (x : Inst) : (finishInst x).active = false := rfl
@[simp] theorem finishInst_fields (x : Inst) :
    (finishInst x).fields = x.fields.map fun (n, _) => (n, none) := rfl

theorem finishInst_names (x : Inst) : (finishInst x).fields.map (·.1) = x.fields.map (·.1) := by
  simp only [finishInst_fields, List.map_map]
  congr 1

theorem fieldAt_finishInst (x : Inst) (f : String) : FieldAt (finishInst x) f = none := by
  unfold FieldAt
  cases h : (finishInst x).fields.find? (·.1 == f) with
  | none => rfl
  | some e =>
    have hm := List.mem_of_find?_eq_some h
    rw [finishInst_fields, List.mem_map] at hm
    obtain ⟨⟨n, w⟩, -, rfl⟩ := hm
    rfl

/-- A finished instance holds no object. -/
theorem fieldObjs_finishInst (x : Inst) : fieldObjs (finishInst x) = [] :=
  fieldObjs_none _ fun f hf => by
    rw [finishInst_fields, List.mem_map] at hf
    obtain ⟨⟨n, w⟩, -, rfl⟩ := hf
    rfl

/-- Deactivating instance `i` changes its state only, and leaves it no field value. -/
theorem instsAgreeE_finish {p : Program} {σ σ' : Store} {i : Nat}
    (h : σ'.insts = upd σ.insts i finishInst) : InstsAgreeE p (· = i) σ σ' :=
  InstsAgreeE.upd h fun _ _ _ _ _ _ _ hm => by simp [finishInst] at hm

/-- An update that keeps every instance's kind, fields and activity (a loan flag, an entry
count): what `fieldInv_of` asks of the instances. -/
theorem insts_upd_same {insts insts' : List Inst} {i : Nat} {f : Inst → Inst}
    (h : insts' = upd insts i f)
    (hf : ∀ x, (f x).kind = x.kind ∧ (f x).fields = x.fields ∧ (f x).active = x.active) :
    ∀ (x : Nat) (a : Inst), insts'[x]? = some a → ∃ b : Inst, insts[x]? = some b ∧
      a.kind = b.kind ∧ a.fields = b.fields ∧ (a.active = true → b.active = true) := by
  intro x a h1
  obtain ⟨b, hb, hb1, hb2⟩ := getElem?_upd_some (h ▸ h1)
  by_cases hx : x = i
  · rw [hb1 hx]; exact ⟨b, hb, (hf b).1, (hf b).2.1, fun ha => (hf b).2.2 ▸ ha⟩
  · rw [hb2 hx]; exact ⟨b, hb, rfl, rfl, id⟩

private theorem find_zip_names : ∀ (fs : List Param) (vs : List Value) (j : Nat) (q : Param),
    vs.length = fs.length → (fs.map (·.name)).Nodup → fs[j]? = some q →
    ∃ v, vs[j]? = some v ∧
      (((fs.map (·.name)).zip (vs.map some)).find? (·.1 == q.name)).bind (·.2) = some v
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | f :: fs, v :: vs, 0, q, _, _, h => by
    simp at h; subst h
    exact ⟨v, rfl, by simp⟩
  | f :: fs, v :: vs, j + 1, q, hl, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨w, hw, hf⟩ := find_zip_names fs vs j q hl hnd.2 h
    have hne : (f.name == q.name) = false := by
      have : f.name ≠ q.name := fun he =>
        hnd.1 (he ▸ List.mem_map_of_mem (List.mem_of_getElem? h))
      simpa using this
    refine ⟨w, by simpa using hw, ?_⟩
    simp only [List.map_cons, List.zip_cons_cons, List.find?_cons, hne]
    exact hf

/-- The fields `with` sets: the handler's names zipped with the operand values. With distinct
names, field `q` holds its operand. -/
theorem fieldAt_zip {fs : List Param} {vs : List Value} {x : Inst}
    (hfld : x.fields = (fs.map (·.name)).zip (vs.map some)) (hlen : vs.length = fs.length)
    (hnd : (fs.map (·.name)).Nodup) {j : Nat} {q : Param} (hq : fs[j]? = some q) :
    ∃ v, vs[j]? = some v ∧ FieldAt x q.name = some v := by
  unfold FieldAt; rw [hfld]
  exact find_zip_names fs vs j q hlen hnd hq

/-- A new instance whose fields `with` set from operands of the handler's field types satisfies
`FieldInv` (every field present). -/
theorem newInst_fields {p : Program} {σ : Store} {x : Inst} {h : HandlerDecl} {vs : List Value}
    (hfld : x.fields = (h.fields.map (·.name)).zip (vs.map some)) (hlen : vs.length = h.fields.length)
    (hnd : (h.fields.map (·.name)).Nodup)
    (hvs : ∀ (j : Nat) (q : Param) (v : Value), h.fields[j]? = some q → vs[j]? = some v →
      VTy p σ v q.ty) :
    x.fields.map (·.1) = h.fields.map (·.name) ∧
      (∀ q ∈ h.fields, ∀ v, FieldAt x q.name = some v → VTy p σ v q.ty) ∧
      ∀ q ∈ h.fields, ∃ v, FieldAt x q.name = some v := by
  refine ⟨?_, fun q hq v hv => ?_, fun q hq => ?_⟩
  · rw [hfld, List.map_fst_zip]; simp [hlen]
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
    obtain ⟨w, hw, hf⟩ := fieldAt_zip hfld hlen hnd hj
    rw [hv] at hf; cases hf
    exact hvs j q v hj hw
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
    obtain ⟨w, -, hf⟩ := fieldAt_zip hfld hlen hnd hj
    exact ⟨w, hf⟩

/-- What entering a clause does to its instance: it counts the entry, and an exclusive one
(`ex`) takes the loan (`callClause`'s `excl := !h.shared`). -/
def enterInst (ex : Bool) (x : Inst) : Inst :=
  { x with loan := ex || x.loan, entries := x.entries + 1 }

/-- What a clause's exit does to its instance: an exclusive one gives the loan back. -/
def exitInst (ex : Bool) (x : Inst) : Inst := { x with loan := !ex && x.loan }

@[simp] theorem enterInst_kind (ex : Bool) (x : Inst) : (enterInst ex x).kind = x.kind := rfl
@[simp] theorem enterInst_fields (ex : Bool) (x : Inst) : (enterInst ex x).fields = x.fields := rfl
@[simp] theorem enterInst_active (ex : Bool) (x : Inst) : (enterInst ex x).active = x.active := rfl
@[simp] theorem exitInst_kind (ex : Bool) (x : Inst) : (exitInst ex x).kind = x.kind := rfl
@[simp] theorem exitInst_fields (ex : Bool) (x : Inst) : (exitInst ex x).fields = x.fields := rfl
@[simp] theorem exitInst_active (ex : Bool) (x : Inst) : (exitInst ex x).active = x.active := rfl

/-! ## Scope steps -/

/-- `with` installs instance `i`, new and active, whose capabilities the code names. -/
theorem invV_with {s s' : State} {i : Nat} {new : Inst} {h : HandlerDecl} {ids : List Nat}
    {vs : List Value}
    (hsc : ScopeV s) (hi : s'.insts = s.insts ++ [new]) (hidx : i = s.insts.length)
    (hk : s'.k = .withBody i :: .withOuter i :: s.k) (hkind : new.kind = .user h ids)
    (hact : new.active = true) (hloan : new.loan = false)
    (hfld : new.fields = (h.fields.map (·.name)).zip (vs.map some))
    (hlen : vs.length = h.fields.length) (hnd : (h.fields.map (·.name)).Nodup)
    (hvs : ∀ (j : Nat) (q : Param) (v : Value), h.fields[j]? = some q → vs[j]? = some v →
      VTy s'.prog (s'.store Ghost.none) v q.ty)
    (hids : ∀ x ∈ ids, x ∈ modeCaps s.mode)
    (hmode : ∀ x ∈ modeCaps s'.mode, x = i ∨ x ∈ modeCaps s.mode) (hkept : StoreKept s s') :
    ScopeV s' := by
  obtain ⟨⟨hst, hmo, hac, hbe⟩, ⟨hlo, hab⟩, hfl⟩ := hsc
  have hsame : InstsSame s.insts s'.insts := hi ▸ instsSame_append _ (by rw [hkind]; intro e h; cases h)
  have hnew : s'.insts[i]? = some new := by rw [hi, hidx]; simp
  have hold : ∀ x, x < s.insts.length → s'.insts[x]? = s.insts[x]? := by
    intro x hx; rw [hi, List.getElem?_append_left hx]
  have hcases : ∀ x a, s'.insts[x]? = some a → (x < s.insts.length ∧ s.insts[x]? = some a) ∨
      (x = i ∧ a = new) := by
    intro x a hx
    by_cases hlt : x < s.insts.length
    · exact .inl ⟨hlt, by rw [← hold x hlt]; exact hx⟩
    · rw [hi, List.getElem?_append_right (by omega)] at hx
      cases hh : x - s.insts.length with
      | zero => rw [hh] at hx; simp at hx; exact .inr ⟨by omega, hx.symm⟩
      | succ m => rw [hh] at hx; simp at hx
  have hnl : ¬ Live s.insts s.k i := fun hl => by have := live_lt hst hl; omega
  have hlive : ∀ x, Live s'.insts s'.k x ↔ x = i ∨ Live s.insts s.k x := by
    intro x
    rw [hk]
    constructor
    · rintro (hr | hw | ⟨v, hf⟩)
      · exact .inr ((live_same hsame).mpr (.inl hr))
      · simp only [List.mem_cons, reduceCtorEq, Frame.withOuter.injEq, false_or] at hw
        rcases hw with rfl | hw
        · exact .inl rfl
        · exact .inr ((live_same hsame).mpr (.inr (.inl hw)))
      · simp only [List.mem_cons, reduceCtorEq, false_or] at hf
        exact .inr ((live_same hsame).mpr (.inr (.inr ⟨v, hf⟩)))
    · rintro (rfl | hl)
      · exact .inr (.inl (by simp))
      · exact live_append (pre := [_, _]) ((live_same hsame).mp hl)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hk]
    refine ⟨by simp [frameCaps], by simp [FrameScoped], by simp [frameCaps], ?_, scoped_same hsame hst⟩
    exact ⟨fun hl => hnl ((live_same hsame).mpr hl), new, h, ids, hnew, hkind,
      fun x hx => (live_same hsame).mp (hmo x (hids x hx))⟩
  · intro x hx
    rcases hmode x hx with rfl | hx
    · exact (hlive _).mpr (.inl rfl)
    · exact (hlive x).mpr (.inr (hmo x hx))
  · intro x hx
    rcases (hlive x).mp hx with rfl | hx
    · exact ⟨new, hnew, hact⟩
    · obtain ⟨inst, h1, h2⟩ := hac x hx
      exact ⟨inst, by rw [hold x (List.getElem?_eq_some_iff.mp h1).1]; exact h1, h2⟩
  · intro x inst h' caps h1 h2 y hy
    rcases hcases x inst h1 with ⟨-, h1⟩ | ⟨rfl, rfl⟩
    · exact hbe x inst h' caps h1 h2 y hy
    · rw [hkind] at h2; cases h2
      have := live_lt hst (hmo y (hids y hy)); omega
  · intro x inst h' caps' h1 hk1 hsh h2
    rcases hcases x inst h1 with ⟨-, h1⟩ | ⟨rfl, rfl⟩
    · obtain ⟨op, cs, ex, hm⟩ := hlo x inst h' caps' h1 hk1 hsh h2
      exact ⟨op, cs, ex, by rw [hk]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)⟩
    · rw [hloan] at h2; cases h2
  · intro pre j op cs ex post hs
    rw [hk] at hs
    match pre, hs with
    | [], hs => simp at hs
    | [_], hs => simp at hs
    | a :: b :: pre0, hs =>
      simp only [List.cons_append, List.cons.injEq] at hs
      obtain ⟨rfl, rfl, hs⟩ := hs
      obtain ⟨N, h1, h2, h3, h4, h5⟩ := hab pre0 j op cs ex post hs
      refine ⟨N, h1, by rw [hi]; simp; omega, fun f hf x hx => ?_, fun x hx => ?_,
        fun x inst h' caps hx h6 h7 y hy => ?_⟩
      · simp only [List.mem_cons] at hf
        rcases hf with rfl | rfl | hf
        · simp [frameCaps, frameInst] at hx; omega
        · simp [frameCaps, frameInst] at hx; omega
        · exact h3 f hf x hx
      · rcases hmode x hx with rfl | hx
        · exact .inr (by omega)
        · exact h4 x hx
      · rcases hcases x inst h6 with ⟨-, h6⟩ | ⟨rfl, rfl⟩
        · exact h5 x inst h' caps hx h6 h7 y hy
        · rw [hkind] at h7; cases h7
          exact h4 y (hids y hy)
  · intro x inst h1
    rcases hcases x inst h1 with ⟨hlt, h1⟩ | ⟨rfl, rfl⟩
    · refine fieldInvAt_of hkept (by rw [hi]; simp) rfl rfl id (fun hw => ?_) (hfl x inst h1)
      rw [hk] at hw
      rcases List.mem_cons.mp hw with hw | hw
      · cases hw
      rcases List.mem_cons.mp hw with hw | hw
      · cases hw; omega
      · exact hw
    · simp only [hkind]
      obtain ⟨hn, hty, hall⟩ := newInst_fields hfld hlen hnd hvs
      exact ⟨hn, hnd, hty, fun _ q hq _ => hall q hq, fun _ q hq => hall q hq,
        fun _ _ q hq => hall q hq⟩

/-- No clause of an exclusive instance the frame on top names, or belongs to, holds its loan. -/
theorem loanV_free {s : State} {top : Frame} {base : List Frame} {i : Nat} {inst : Inst}
    {h : HandlerDecl} {caps : List Nat}
    (hsc : ScopeV s) (hk : s.k = top :: base) (htop : liveFree top = true)
    (hit : i ∈ frameCaps top ++ frameInst top) (hii : s.insts[i]? = some inst)
    (hkind : inst.kind = .user h caps) (hsh : h.shared = false) : inst.loan = false := by
  cases hl : inst.loan
  · rfl
  · obtain ⟨op, cs, ex, hm⟩ := hsc.loans.loan i inst h caps hii hkind hsh hl
    rw [hk] at hm
    have hm' := frame_mem_tail hm (by intro h; subst h; simp [liveFree] at htop)
    obtain ⟨l1, l2, hb⟩ := List.append_of_mem hm'
    obtain ⟨N, h1, -, h3, -⟩ := hsc.loans.above (top :: l1) i op cs ex l2 (by rw [hk, hb]; rfl)
    have := h3 top (by simp) i hit
    omega

/-- A clause of instance `i`, in scope below the frame on top, which names it or belongs to it, is
entered: it counts the entry (an exclusive one takes the loan), and its code names `i`'s
capabilities. -/
theorem invV_enter {s s' : State} {top : Frame} {base push : List Frame} {i : Nat} {inst : Inst}
    {h : HandlerDecl} {caps : List Nat} {op : String} {cs : List Nat} {ex : Bool}
    (hsc : ScopeV s) (hk : s.k = top :: base) (htop : liveFree top = true)
    (hit : i ∈ frameCaps top ++ frameInst top) (hil : Live s.insts base i)
    (hii : s.insts[i]? = some inst) (hkind : inst.kind = .user h caps)
    (hi : s'.insts = upd s.insts i (enterInst ex))
    (hk' : s'.k = .clause i op cs ex :: push ++ base)
    (hpush : ∀ g ∈ push, frameInst g = [] ∧ frameCaps g = [])
    (hmode : ∀ x ∈ modeCaps s'.mode, x ∈ caps) (hkept : StoreKept s s') : ScopeV s' := by
  obtain ⟨⟨hst, hmo, hac, hbe⟩, ⟨hlo, hab⟩, hfl⟩ := hsc
  have hsame : InstsSame s.insts s'.insts := hi ▸ instsSame_upd _ _ (fun _ => rfl)
  rw [hk] at hst
  have hstb : Scoped s.insts base := hst.2.2
  have hil : Live s.insts base i := hil
  have hcl : ∀ x ∈ caps, Live s.insts base x := live_caps hii hkind hstb hil
  have hpl : ∀ g ∈ push, frameInst g = [] := fun g hg => (hpush g hg).1
  have hlive : ∀ x, Live s'.insts s'.k x ↔ Live s.insts base x := fun x => by
    rw [hk']
    exact live_cons_clause.trans ((live_append_plain hpl).trans (live_same hsame).symm)
  have hlive0 : ∀ x, Live s.insts base x → Live s.insts s.k x := fun x hx => by
    rw [hk]; exact live_append (pre := [top]) hx
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hk']
    refine ⟨by simp [frameCaps], trivial, ?_⟩
    exact scoped_push hpl (fun g hg x hx => by simp [(hpush g hg).2] at hx) (scoped_same hsame hstb)
  · intro x hx; exact (hlive x).mpr (hcl x (hmode x hx))
  · intro x hx
    obtain ⟨a, h1, h2⟩ := hac x (hlive0 x ((hlive x).mp hx))
    refine ⟨if x = i then enterInst ex a else a, ?_, ?_⟩
    · rw [hi, getElem?_upd, h1]; split <;> rfl
    · split <;> exact h2
  · intro x a h' cs' h1 h2 y hy
    obtain ⟨b, hb, hb1, hb2⟩ := getElem?_upd_some (hi ▸ h1)
    have : b.kind = a.kind := by by_cases hx : x = i <;> simp_all
    exact hbe x b h' cs' hb (this.trans h2) y hy
  · intro x a h'' caps'' h1 hk1 hsh h2
    obtain ⟨b, hb, hb1, hb2⟩ := getElem?_upd_some (hi ▸ h1)
    by_cases hx : x = i
    · subst hx; exact ⟨op, cs, ex, by rw [hk']; simp⟩
    · rw [hb2 hx] at h2 hk1
      obtain ⟨op', cs', ex', hm⟩ := hlo x b h'' caps'' hb hk1 hsh h2
      rw [hk] at hm
      have hm' := frame_mem_tail hm (by intro h; subst h; simp [liveFree] at htop)
      exact ⟨op', cs', ex', by rw [hk']; simp [hm']⟩
  · intro pre j op' cs' ex' post hs
    rw [hk'] at hs
    match pre, hs with
    | [], hs =>
      simp only [List.nil_append] at hs
      obtain ⟨⟨rfl, -, -, -⟩, -⟩ := hs
      refine ⟨s.insts.length, (List.getElem?_eq_some_iff.mp hii).1,
        by rw [hi, length_upd]; exact Nat.le_refl _,
        fun f hf => by simp at hf, fun x hx => .inl (hbe _ inst h caps hii hkind x (hmode x hx)),
        fun x a h' cs'' hx h1 => ?_⟩
      rw [hi] at h1
      have := (List.getElem?_eq_some_iff.mp h1).1
      rw [length_upd] at this; omega
    | g :: pre1, hs =>
      simp only [List.cons_append, List.cons.injEq] at hs
      obtain ⟨rfl, hs⟩ := hs
      obtain ⟨preB, hb, hpre⟩ := split_plain (a := .clause j op' cs' ex') (by simp [frameInst]) hpl
        hs.symm
      obtain ⟨N, h1, h2, h3, h4, h5⟩ := hab (top :: preB) j op' cs' ex' post (by rw [hk, hb]; rfl)
      have hiN := h3 top (by simp) i hit
      refine ⟨N, h1, by rw [hi, length_upd]; exact h2, fun f hf x hx => ?_, fun x hx => ?_,
        fun x a h' cs'' hx h6 h7 y hy => ?_⟩
      · rw [List.mem_cons, hpre, List.mem_append] at hf
        rcases hf with rfl | hf | hf
        · simp [frameCaps, frameInst] at hx; subst hx; exact hiN
        · simp [(hpush f hf).1, (hpush f hf).2] at hx
        · exact h3 f (List.mem_cons_of_mem _ hf) x hx
      · have hx' := hmode x hx
        rcases hiN with hlt | hle
        · exact .inl (Nat.lt_trans (hbe i inst h caps hii hkind x hx') hlt)
        · exact h5 i inst h caps hle hii hkind x hx'
      · obtain ⟨b, hb', hb1, hb2⟩ := getElem?_upd_some (hi ▸ h6)
        have : b.kind = a.kind := by by_cases hx : x = i <;> simp_all
        exact h5 x b h' cs'' hx hb' (this.trans h7) y hy
  · refine fieldInv_of hkept (by rw [hi, length_upd]; exact Nat.le_refl _)
      (insts_upd_same hi fun _ => ⟨rfl, rfl, rfl⟩) (fun x hw => ?_) hfl
    rw [hk'] at hw; rw [hk]
    rcases List.mem_cons.mp hw with hw | hw
    · cases hw
    · exact List.mem_cons_of_mem _ (withOuter_of_push hpl hw)

/-- A clause of instance `i` exits; an exclusive one gives its loan back. -/
theorem invV_exit {s s' : State} {base : List Frame} {i : Nat} {op : String} {cs : List Nat}
    {ex : Bool} (hsc : ScopeV s) (hk : s.k = .clause i op cs ex :: base)
    (hex : ∀ inst h caps, s.insts[i]? = some inst → inst.kind = .user h caps → ex = !h.shared)
    (hi : s'.insts = upd s.insts i (exitInst ex)) (hk' : s'.k = base)
    (hmode : modeCaps s'.mode = []) (hkept : StoreKept s s') : ScopeV s' := by
  obtain ⟨⟨hst, hmo, hac, hbe⟩, ⟨hlo, hab⟩, hfl⟩ := hsc
  have hsame : InstsSame s.insts s'.insts := hi ▸ instsSame_upd _ _ (fun _ => rfl)
  rw [hk] at hst
  have hlive : ∀ x, Live s'.insts s'.k x ↔ Live s.insts s.k x := fun x => by
    rw [hk', hk]; exact (live_same hsame).symm.trans live_cons_clause.symm
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hk']; exact scoped_same hsame hst.2.2
  · intro x hx; rw [hmode] at hx; cases hx
  · intro x hx
    obtain ⟨a, h1, h2⟩ := hac x ((hlive x).mp hx)
    refine ⟨if x = i then exitInst ex a else a, ?_, ?_⟩
    · rw [hi, getElem?_upd, h1]; split <;> rfl
    · split <;> exact h2
  · intro x a h' cs' h1 h2 y hy
    obtain ⟨b, hb, hb1, hb2⟩ := getElem?_upd_some (hi ▸ h1)
    have : b.kind = a.kind := by by_cases hx : x = i <;> simp_all
    exact hbe x b h' cs' hb (this.trans h2) y hy
  · intro x a h' caps' h1 hk1 hsh h2
    obtain ⟨b, hb, hb1, hb2⟩ := getElem?_upd_some (hi ▸ h1)
    by_cases hx : x = i
    · subst hx
      rw [hb1 rfl] at h2 hk1
      have he := hex b h' caps' hb hk1
      rw [hsh] at he; subst he
      simp [exitInst] at h2
    · rw [hb2 hx] at h2 hk1
      obtain ⟨op', cs', ex', hm⟩ := hlo x b h' caps' hb hk1 hsh h2
      rw [hk] at hm
      exact ⟨op', cs', ex', by
        rw [hk']; exact frame_mem_tail hm (by intro h; cases h; exact hx rfl)⟩
  · intro pre j op' cs' ex' post hs
    rw [hk'] at hs
    obtain ⟨N, h1, h2, h3, h4, h5⟩ := hab (.clause i op cs ex :: pre) j op' cs' ex' post
      (by rw [hk, hs]; rfl)
    refine ⟨N, h1, by rw [hi, length_upd]; exact h2, fun f hf => h3 f (List.mem_cons_of_mem _ hf),
      (fun x hx => by simp [hmode] at hx), fun x a h' cs'' hx h6 h7 y hy => ?_⟩
    obtain ⟨b, hb', hb1, hb2⟩ := getElem?_upd_some (hi ▸ h6)
    have : b.kind = a.kind := by by_cases hx : x = i <;> simp_all
    exact h5 x b h' cs'' hx hb' (this.trans h7) y hy
  · refine fieldInv_of hkept (by rw [hi, length_upd]; exact Nat.le_refl _)
      (insts_upd_same hi fun _ => ⟨rfl, rfl, rfl⟩) (fun x hw => ?_) hfl
    rw [hk'] at hw; rw [hk]
    exact List.mem_cons_of_mem _ hw

/-- The frame that kept instance `i` in scope leaves and `finishWith` deactivates `i`. -/
theorem invV_finish {s s' : State} {top : Frame} {base push : List Frame} {i : Nat}
    (hsc : ScopeV s) (hk : s.k = top :: base)
    (htop : top = .withOuter i ∨ ∃ v, top = .finally i v)
    (hi : s'.insts = upd s.insts i finishInst)
    (hk' : s'.k = push ++ base) (hpush : ∀ g ∈ push, frameInst g = [] ∧ frameCaps g = [])
    (hmode : modeCaps s'.mode = []) (hkept : StoreKept s s') : ScopeV s' := by
  obtain ⟨⟨hst, hmo, hac, hbe⟩, ⟨hlo, hab⟩, hfl⟩ := hsc
  have hsame : InstsSame s.insts s'.insts := hi ▸ instsSame_upd _ _ (fun _ => rfl)
  rw [hk] at hst
  have hnl : ¬ Live s.insts base i := by
    rcases htop with rfl | ⟨v, rfl⟩ <;> exact hst.2.1.1
  have hpl : ∀ g ∈ push, frameInst g = [] := fun g hg => (hpush g hg).1
  have htc : ∀ op cs ex, top ≠ .clause i op cs ex := by
    intro op cs ex h; rcases htop with rfl | ⟨v, rfl⟩ <;> cases h
  have hlive : ∀ x, Live s'.insts s'.k x ↔ Live s.insts base x := fun x => by
    rw [hk', live_append_plain hpl, live_same hsame]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hk']
    exact scoped_push hpl (fun g hg x hx => by simp [(hpush g hg).2] at hx)
      (scoped_same hsame hst.2.2)
  · intro x hx; rw [hmode] at hx; cases hx
  · intro x hx
    have hb := (hlive x).mp hx
    have hxi : x ≠ i := fun h => hnl (h ▸ hb)
    obtain ⟨a, h1, h2⟩ := hac x (by rw [hk]; exact live_append (pre := [top]) hb)
    exact ⟨a, by rw [hi, getElem?_upd, ite_eq_right hxi]; exact h1, h2⟩
  · intro x a h' cs' h1 h2 y hy
    obtain ⟨b, hb, hb1, hb2⟩ := getElem?_upd_some (hi ▸ h1)
    have : b.kind = a.kind := by by_cases hx : x = i <;> simp_all
    exact hbe x b h' cs' hb (this.trans h2) y hy
  · intro x a h' caps' h1 hk1 hsh h2
    obtain ⟨b, hb, hb1, hb2⟩ := getElem?_upd_some (hi ▸ h1)
    have hab : b.loan = a.loan ∧ b.kind = a.kind := by
      by_cases hx : x = i
      · rw [hb1 hx]; exact ⟨rfl, rfl⟩
      · rw [hb2 hx]; exact ⟨rfl, rfl⟩
    obtain ⟨this, hkb⟩ := hab
    obtain ⟨op', cs', ex', hm⟩ := hlo x b h' caps' hb (hkb.trans hk1) hsh (this.trans h2)
    rw [hk] at hm
    have hm' := frame_mem_tail hm (by
      intro h; rcases htop with rfl | ⟨v, rfl⟩ <;> cases h)
    exact ⟨op', cs', ex', by rw [hk']; exact List.mem_append_right _ hm'⟩
  · intro pre j op' cs' ex' post hs
    rw [hk'] at hs
    obtain ⟨preB, hb, hpre⟩ := split_plain (a := .clause j op' cs' ex') (by simp [frameInst]) hpl
      hs.symm
    obtain ⟨N, h1, h2, h3, h4, h5⟩ := hab (top :: preB) j op' cs' ex' post (by rw [hk, hb]; rfl)
    refine ⟨N, h1, by rw [hi, length_upd]; exact h2, fun f hf x hx => ?_,
      (fun x hx => by simp [hmode] at hx), fun x a h' cs'' hx h6 h7 y hy => ?_⟩
    · rw [hpre, List.mem_append] at hf
      rcases hf with hf | hf
      · simp [(hpush f hf).1, (hpush f hf).2] at hx
      · exact h3 f (List.mem_cons_of_mem _ hf) x hx
    · obtain ⟨b, hb', hb1, hb2⟩ := getElem?_upd_some (hi ▸ h6)
      have : b.kind = a.kind := by by_cases hx : x = i <;> simp_all
      exact h5 x b h' cs'' hx hb' (this.trans h7) y hy
  · intro x a h1
    obtain ⟨b, hb, hb1, hb2⟩ := getElem?_upd_some (hi ▸ h1)
    have hlen : s.insts.length ≤ s'.insts.length := by rw [hi, length_upd]; exact Nat.le_refl _
    by_cases hx : x = i
    · show FieldInvAt s' x a
      rw [hb1 hx]
      have hf : FieldInvAt s x b := hfl x b hb
      unfold FieldInvAt at hf ⊢
      rw [finishInst_kind]
      cases hkk : b.kind with
      | root e => simp only [hkk] at hf; rw [finishInst_fields, hf]; rfl
      | user hd caps =>
        simp only [hkk] at hf
        obtain ⟨h1', h2', -, -, -, -⟩ := hf
        refine ⟨(finishInst_names b).trans h1', h2', fun q _ v hv => ?_, fun ha => ?_,
          fun hw => absurd (.inr (.inl ?_)) hnl, fun ha => by simp at ha⟩
        · rw [fieldAt_finishInst] at hv; cases hv
        · simp at ha
        · rw [hk'] at hw; exact hx ▸ withOuter_of_push hpl hw
    · rw [hb2 hx]
      refine fieldInvAt_of hkept hlen rfl rfl id (fun hw => ?_) (hfl x b hb)
      rw [hk'] at hw; rw [hk]
      exact List.mem_cons_of_mem _ (withOuter_of_push hpl hw)

/-- `with` exits: its `finally` runs under a `finally` frame that keeps `i` in scope, and names
`i` and `i`'s capabilities. -/
theorem invV_fin {s s' : State} {base push : List Frame} {i : Nat} {v : Value} {inst : Inst}
    {h : HandlerDecl} {caps : List Nat}
    (hsc : ScopeV s) (hk : s.k = .withOuter i :: base) (hi : s'.insts = s.insts)
    (hii : s.insts[i]? = some inst) (hkind : inst.kind = .user h caps)
    (hk' : s'.k = .finally i v :: push ++ base)
    (hpush : ∀ g ∈ push, frameInst g = [] ∧ frameCaps g = [])
    (hmode : ∀ x ∈ modeCaps s'.mode, x = i ∨ x ∈ caps) (hkept : StoreKept s s') : ScopeV s' := by
  obtain ⟨⟨hst, hmo, hac, hbe⟩, ⟨hlo, hab⟩, hfl⟩ := hsc
  rw [hk] at hst
  obtain ⟨-, ⟨hnl, inst', h', caps', h1, h2, hcl⟩, hstb⟩ := hst
  rw [hii] at h1; cases h1; rw [hkind] at h2; cases h2
  have hpl : ∀ g ∈ push, frameInst g = [] := fun g hg => (hpush g hg).1
  have hlive : ∀ x, Live s'.insts s'.k x ↔ Live s.insts s.k x := fun x => by
    rw [hk', hk, hi]
    exact (live_cons_finally.trans (or_congr_right (live_append_plain hpl))).trans
      live_cons_withOuter.symm
  have hlb : ∀ x, Live s.insts base x → Live s'.insts s'.k x := fun x hx => by
    rw [hk', hi]; exact live_append (pre := .finally i v :: push) hx
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hk', hi]
    refine ⟨by simp [frameCaps], ⟨fun hl => hnl ((live_append_plain hpl).mp hl), inst, h, caps, hii,
      hkind, fun x hx => (live_append_plain hpl).mpr (hcl x hx)⟩, ?_⟩
    exact scoped_push hpl (fun g hg x hx => by simp [(hpush g hg).2] at hx) hstb
  · intro x hx
    rcases hmode x hx with rfl | hx
    · rw [hk', hi]; exact .inr (.inr ⟨v, by simp⟩)
    · exact hlb x (hcl x hx)
  · intro x hx; rw [hi]; exact hac x ((hlive x).mp hx)
  · intro x a h' cs' h1; exact hbe x a h' cs' (hi ▸ h1)
  · intro x a h' caps' h1 hk1 hsh h2
    rw [hi] at h1
    obtain ⟨op', cs', ex', hm⟩ := hlo x a h' caps' h1 hk1 hsh h2
    rw [hk] at hm
    have hm' := frame_mem_tail hm (by intro h; cases h)
    exact ⟨op', cs', ex', by rw [hk']; simp [hm']⟩
  · intro pre j op' cs' ex' post hs
    rw [hk'] at hs
    match pre, hs with
    | [], hs => simp at hs
    | g :: pre1, hs =>
      simp only [List.cons_append, List.cons.injEq] at hs
      obtain ⟨rfl, hs⟩ := hs
      obtain ⟨preB, hb, hpre⟩ := split_plain (a := .clause j op' cs' ex') (by simp [frameInst]) hpl
        hs.symm
      obtain ⟨N, h1, h2, h3, h4, h5⟩ := hab (.withOuter i :: preB) j op' cs' ex' post
        (by rw [hk, hb]; rfl)
      have hiN := h3 (.withOuter i) (by simp) i (by simp [frameInst])
      refine ⟨N, h1, by rw [hi]; exact h2, fun f hf x hx => ?_, fun x hx => ?_,
        fun x a h' cs'' hx h6 h7 y hy => h5 x a h' cs'' hx (hi ▸ h6) h7 y hy⟩
      · rw [List.mem_cons, hpre, List.mem_append] at hf
        rcases hf with rfl | hf | hf
        · simp [frameCaps, frameInst] at hx; subst hx; exact hiN
        · simp [(hpush f hf).1, (hpush f hf).2] at hx
        · exact h3 f (List.mem_cons_of_mem _ hf) x hx
      · rcases hmode x hx with rfl | hx
        · exact hiN
        · rcases hiN with hlt | hle
          · exact .inl (Nat.lt_trans (hbe i inst h caps hii hkind x hx) hlt)
          · exact h5 i inst h caps hle hii hkind x hx
  · refine fieldInv_of hkept (by rw [hi]; exact Nat.le_refl _)
      (fun x a h1 => ⟨a, hi ▸ h1, rfl, rfl, id⟩) (fun x hw => ?_) hfl
    rw [hk'] at hw; rw [hk]
    rcases List.mem_cons.mp hw with hw | hw
    · cases hw
    · exact List.mem_cons_of_mem _ (withOuter_of_push hpl hw)

/-- A `resumeRet` leaves (W₃): its instance gets back the loan it saved, and the clause that
resumed takes the place of the ghost `withBody` that stood for it in the logical stack. Nothing
above the clause names anything. -/
theorem invV_bridge {s s' : State} {i : Nat} {l cn : Bool} {CP base : List Frame} {op : String}
    {cs : List Nat} {ex : Bool}
    (hsc : ScopeV s) (hk : s.k = .resumeRet i l cn :: .withBody i :: base)
    (hCP : ∀ f ∈ CP, ∃ cs', f = .cells cs')
    (hi : s'.insts = upd s.insts i fun x => { x with loan := l })
    (hk' : s'.k = CP ++ .clause i op cs ex :: base) (hmode : modeCaps s'.mode = [])
    (hkept : StoreKept s s') : ScopeV s' := by
  obtain ⟨⟨hst, hmo, hac, hbe⟩, ⟨hlo, hab⟩, hfl⟩ := hsc
  have hsame : InstsSame s.insts s'.insts := hi ▸ instsSame_upd _ _ (fun _ => rfl)
  rw [hk] at hst
  have hwo : Frame.withOuter i ∈ base := hst.2.2.2.1
  have hstb : Scoped s.insts base := hst.2.2.2.2
  have hpl : ∀ g ∈ CP, frameInst g = [] := fun g hg => by
    obtain ⟨cs', rfl⟩ := hCP g hg; rfl
  have hpc : ∀ g ∈ CP, frameCaps g = [] := fun g hg => by
    obtain ⟨cs', rfl⟩ := hCP g hg; rfl
  have hlive : ∀ x, Live s'.insts s'.k x ↔ Live s.insts s.k x := fun x => by
    rw [hk', hk, live_append_plain hpl, live_cons_clause, live_same hsame,
      live_cons_free (f := .resumeRet i l cn) rfl, live_cons_free (f := .withBody i) rfl]
  have hii : ∃ a, s.insts[i]? = some a := by
    obtain ⟨a, h1, -⟩ := hac i (by rw [hk]; exact live_append (pre := [_, _]) (.inr (.inl hwo)))
    exact ⟨a, h1⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hk']
    exact scoped_push hpl (fun g hg x hx => by simp [hpc g hg] at hx)
      ⟨by simp [frameCaps], trivial, scoped_same hsame hstb⟩
  · intro x hx; rw [hmode] at hx; cases hx
  · intro x hx
    obtain ⟨a, h1, h2⟩ := hac x ((hlive x).mp hx)
    refine ⟨if x = i then { a with loan := l } else a, ?_, ?_⟩
    · rw [hi, getElem?_upd, h1]; split <;> rfl
    · split <;> exact h2
  · intro x a h' cs' h1 h2 y hy
    obtain ⟨b, hb, hb1, hb2⟩ := getElem?_upd_some (hi ▸ h1)
    have : b.kind = a.kind := by by_cases hx : x = i <;> simp_all
    exact hbe x b h' cs' hb (this.trans h2) y hy
  · intro x a h' caps' h1 hk1 hsh h2
    by_cases hx : x = i
    · subst hx; exact ⟨op, cs, ex, by rw [hk']; simp⟩
    · obtain ⟨b, hb, hb1, hb2⟩ := getElem?_upd_some (hi ▸ h1)
      rw [hb2 hx] at h2 hk1
      obtain ⟨op', cs', ex', hm⟩ := hlo x b h' caps' hb hk1 hsh h2
      rw [hk] at hm
      have hm' := frame_mem_tail (frame_mem_tail hm (by intro h; cases h)) (by intro h; cases h)
      exact ⟨op', cs', ex', by rw [hk']; simp [hm']⟩
  · intro pre j op' cs' ex' post hs
    rw [hk'] at hs
    obtain ⟨preB, hb, hpre⟩ := split_plain (a := .clause j op' cs' ex') (by simp [frameInst]) hpl
      hs.symm
    match preB, hb with
    | [], hb =>
      simp only [List.nil_append, List.cons.injEq, Frame.clause.injEq] at hb
      obtain ⟨⟨rfl, -, -, -⟩, -⟩ := hb
      obtain ⟨a, ha⟩ := hii
      refine ⟨s.insts.length, (List.getElem?_eq_some_iff.mp ha).1,
        by rw [hi, length_upd]; exact Nat.le_refl _, fun f hf x hx => ?_,
        fun x hx => by simp [hmode] at hx, fun x a h' cs'' hx h6 => ?_⟩
      · rw [hpre, List.append_nil] at hf
        simp [hpl f hf, hpc f hf] at hx
      · rw [hi] at h6
        have := (List.getElem?_eq_some_iff.mp h6).1
        rw [length_upd] at this; omega
    | g :: preB', hb =>
      simp only [List.cons_append, List.cons.injEq] at hb
      obtain ⟨rfl, hb⟩ := hb
      obtain ⟨N, h1, h2, h3, h4, h5⟩ := hab (.resumeRet i l cn :: .withBody i :: preB') j op' cs'
        ex' post (by rw [hk, hb]; rfl)
      have hiN := h3 (.withBody i) (by simp) i (by simp [frameCaps, frameInst])
      refine ⟨N, h1, by rw [hi, length_upd]; exact h2, fun f hf x hx => ?_,
        (fun x hx => by simp [hmode] at hx), fun x a h' cs'' hx h6 h7 y hy => ?_⟩
      · rw [hpre, List.mem_append] at hf
        rcases hf with hf | hf
        · simp [hpl f hf, hpc f hf] at hx
        · rcases List.mem_cons.mp hf with rfl | hf
          · simp [frameCaps, frameInst] at hx; subst hx; exact hiN
          · exact h3 f (by simp [hf]) x hx
      · obtain ⟨b, hb', hb1, hb2⟩ := getElem?_upd_some (hi ▸ h6)
        have : b.kind = a.kind := by by_cases hx : x = i <;> simp_all
        exact h5 x b h' cs'' hx hb' (this.trans h7) y hy
  · refine fieldInv_of hkept (by rw [hi, length_upd]; exact Nat.le_refl _)
      (insts_upd_same hi fun _ => ⟨rfl, rfl, rfl⟩) (fun x hw => ?_) hfl
    rw [hk'] at hw; rw [hk]
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨cs', h'⟩ := hCP _ hw; cases h'
    rcases List.mem_cons.mp hw with hw | hw
    · cases hw
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)

/-! ## Scope steps on the logical stack -/

theorem InstsKept.of_same {s s' : State} (hs : InstsSame s.insts s'.insts) : InstsKept s s' := by
  refine ⟨hs.kind, fun i inst' h hlt => ?_⟩
  obtain ⟨inst, hi⟩ : ∃ inst, s.insts[i]? = some inst := ⟨_, List.getElem?_eq_getElem hlt⟩
  obtain ⟨inst'', h1, h2⟩ := hs.kind i inst hi
  rw [h] at h1; cases h1
  exact ⟨inst, hi, h2.symm⟩

/-- A step that replaces frames `pop` on top of the stack by `push`, all of them frames the
logical stack keeps, and keeps the continuations and their cells: the scoping of the logical
stack follows from that of the virtual stacks with the same frames on top. -/
theorem scopeInv_virtual {s s' : State} {pop push base : List Frame}
    (hk : s.k = pop ++ base) (hk' : s'.k = push ++ base)
    (hpopP : ∀ f ∈ pop, PlainF s f) (hpushP : ∀ f ∈ push, PlainF s' f)
    (hpushA : ∀ f ∈ push, ClauseAlloc s' f)
    (hkept : Kept s s') (hik : InstsKept s s') (hlen : s.insts.length ≤ s'.insts.length)
    (hsc : ScopeInv s)
    (hV : ∀ Lb, Expand s base Lb → ScopeV { s with k := pop ++ Lb } →
      ScopeV { s' with k := push ++ Lb }) :
    ScopeInv s' := by
  obtain ⟨L, hE, hSV, hci, hG⟩ := hsc
  rw [hk] at hE
  obtain ⟨Lb, rfl, hEb⟩ := expand_append_plain hE hpopP
  refine ⟨push ++ Lb, ?_, hV Lb hEb hSV, fun c F i h => ?_, kept_contBound hkept hG⟩
  · rw [hk']; exact expand_push (expand_mono hkept hik hci hEb) hpushP hpushA
  · exact Nat.lt_of_lt_of_le (hci c F i (by rw [← hkept.conts]; exact h)) hlen

/-- `with` installs instance `i`, whose fields are the handler's names zipped with the operand
values `vs` (one per field, of its type; the names distinct). -/
theorem inv_with {s s' : State} {i : Nat} {new : Inst} {h : HandlerDecl} {ids : List Nat}
    {vs : List Value}
    (hsc : ScopeInv s) (hi : s'.insts = s.insts ++ [new]) (hidx : i = s.insts.length)
    (hk : s'.k = .withBody i :: .withOuter i :: s.k) (hkind : new.kind = .user h ids)
    (hact : new.active = true) (hloan : new.loan = false)
    (hfld : new.fields = (h.fields.map (·.name)).zip (vs.map some))
    (hlen : vs.length = h.fields.length) (hnd : (h.fields.map (·.name)).Nodup)
    (hvs : ∀ (j : Nat) (q : Param) (v : Value), h.fields[j]? = some q → vs[j]? = some v →
      VTy s'.prog (s'.store Ghost.none) v q.ty)
    (hids : ∀ x ∈ ids, x ∈ modeCaps s.mode)
    (hmode : ∀ x ∈ modeCaps s'.mode, x = i ∨ x ∈ modeCaps s.mode) (hkept : Kept s s') :
    ScopeInv s' :=
  scopeInv_virtual (pop := []) (push := [.withBody i, .withOuter i]) (base := s.k) rfl hk
    (by simp) (by simp [PlainF, FreshAt]) (by simp [ClauseAlloc]) hkept
    (InstsKept.of_same (hi ▸ instsSame_append _ (by rw [hkind]; intro e h; cases h)))
    (by rw [hi]; simp) hsc fun Lb _ hV =>
      invV_with (s := { s with k := Lb }) (s' := { s' with k := _ }) hV hi hidx rfl hkind hact
        hloan hfld hlen hnd hvs hids hmode (hkept.store.virt _ _)

theorem loan_free {s : State} {top : Frame} {base : List Frame} {i : Nat} {inst : Inst}
    {h : HandlerDecl} {caps : List Nat}
    (hsc : ScopeInv s) (hk : s.k = top :: base) (htop : liveFree top = true)
    (htopR : ∀ j l cn, top ≠ .resumeRet j l cn)
    (hit : i ∈ frameCaps top ++ frameInst top) (hii : s.insts[i]? = some inst)
    (hkind : inst.kind = .user h caps) (hsh : h.shared = false) : inst.loan = false := by
  obtain ⟨L, hE, hSV, -⟩ := hsc
  rw [hk] at hE
  obtain ⟨Lb, rfl, -⟩ := expand_cons_plain hE (plainF_of (.inr htop) htopR)
  exact loanV_free (s := { s with k := top :: Lb }) hSV rfl htop hit hii hkind hsh

theorem inv_enter {s s' : State} {top : Frame} {base push : List Frame} {i : Nat} {inst : Inst}
    {h : HandlerDecl} {caps : List Nat} {op : String} {cs : List Nat} {ex : Bool}
    (hsc : ScopeInv s) (hk : s.k = top :: base) (htop : liveFree top = true)
    (htopR : ∀ j l cn, top ≠ .resumeRet j l cn)
    (hit : i ∈ frameCaps top ++ frameInst top)
    (hii : s.insts[i]? = some inst) (hkind : inst.kind = .user h caps)
    (hi : s'.insts = upd s.insts i (enterInst ex))
    (hk' : s'.k = .clause i op cs ex :: push ++ base)
    (hpush : ∀ g ∈ push, frameInst g = [] ∧ frameCaps g = [])
    (hpushR : ∀ g ∈ push, ∀ j l cn, g ≠ .resumeRet j l cn)
    (hmode : ∀ x ∈ modeCaps s'.mode, x ∈ caps) (hns : ¬ SuspAt s'.insts i op)
    (halloc : ∀ c ∈ cs, c < s'.cells.length) (hkept : Kept s s') : ScopeInv s' := by
  have hsame : InstsSame s.insts s'.insts := hi ▸ instsSame_upd _ _ (fun _ => rfl)
  refine scopeInv_virtual (pop := [top]) (push := .clause i op cs ex :: push) (base := base)
    (by rw [hk]; rfl) hk' (by simpa using plainF_of (.inr htop) htopR) ?_ ?_ hkept
    (InstsKept.of_same hsame) hsame.len hsc fun Lb _ hV =>
      invV_enter (s := { s with k := top :: Lb }) (s' := { s' with k := _ }) hV rfl htop hit
        (by
          rcases List.mem_append.mp hit with hc | hc
          · exact hV.ambient.stack.1 i hc
          · cases top with
            | withBody j =>
              simp only [frameInst, List.mem_singleton] at hc; subst hc
              exact .inr (.inl hV.ambient.stack.2.1)
            | withOuter _ | «finally» _ _ | clause _ _ _ _ => simp [liveFree] at htop
            | _ => simp [frameInst] at hc)
        hii hkind hi rfl hpush hmode (hkept.store.virt _ _)
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨(fun _ _ _ h => nomatch h), fun F ⟨_, _, _, _, _, _, he, hs, _⟩ => by
        cases he; exact hns hs⟩
    · exact plainF_of (.inl (hpush f hf).1) (hpushR f hf)
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · intro _ _ _ _ he; cases he; exact halloc
    · exact clauseAlloc_of (.inl (hpush f hf).1)

theorem inv_exit {s s' : State} {base : List Frame} {i : Nat} {op : String} {cs : List Nat}
    {ex : Bool} (hsc : ScopeInv s) (hk : s.k = .clause i op cs ex :: base)
    (hex : ∀ inst h caps, s.insts[i]? = some inst → inst.kind = .user h caps → ex = !h.shared)
    (hi : s'.insts = upd s.insts i (exitInst ex)) (hk' : s'.k = base)
    (hmode : modeCaps s'.mode = []) (hfr : ∀ F, ¬ FreshAt s (.clause i op cs ex) F)
    (hkept : Kept s s') : ScopeInv s' := by
  have hsame : InstsSame s.insts s'.insts := hi ▸ instsSame_upd _ _ (fun _ => rfl)
  exact scopeInv_virtual (pop := [.clause i op cs ex]) (push := []) (base := base)
    (by rw [hk]; rfl) (by rw [hk']; rfl) (by simpa using ⟨(fun _ _ _ h => nomatch h), hfr⟩)
    (by simp) (by simp) hkept (InstsKept.of_same hsame) hsame.len hsc fun Lb _ hV =>
      invV_exit (s := { s with k := _ :: Lb }) (s' := { s' with k := Lb }) hV rfl hex hi rfl hmode
        (hkept.store.virt _ _)

theorem inv_finish {s s' : State} {top : Frame} {base push : List Frame} {i : Nat}
    (hsc : ScopeInv s) (hk : s.k = top :: base)
    (htop : top = .withOuter i ∨ ∃ v, top = .finally i v)
    (hi : s'.insts = upd s.insts i finishInst)
    (hk' : s'.k = push ++ base) (hpush : ∀ g ∈ push, frameInst g = [] ∧ frameCaps g = [])
    (hpushR : ∀ g ∈ push, ∀ j l cn, g ≠ .resumeRet j l cn)
    (hmode : modeCaps s'.mode = []) (hkept : Kept s s') : ScopeInv s' := by
  have hsame : InstsSame s.insts s'.insts := hi ▸ instsSame_upd _ _ (fun _ => rfl)
  have htopP : PlainF s top := by
    constructor
    · intro _ _ _ h; rcases htop with rfl | ⟨v, rfl⟩ <;> cases h
    · rintro F ⟨_, _, _, _, _, _, he, _⟩; rcases htop with rfl | ⟨v, rfl⟩ <;> cases he
  exact scopeInv_virtual (pop := [top]) (push := push) (base := base) (by rw [hk]; rfl) hk'
    (by simpa using htopP) (fun f hf => plainF_of (.inl (hpush f hf).1) (hpushR f hf))
    (fun f hf => clauseAlloc_of (.inl (hpush f hf).1)) hkept
    (InstsKept.of_same hsame) hsame.len hsc fun Lb _ hV =>
      invV_finish (s := { s with k := top :: Lb }) (s' := { s' with k := _ }) hV rfl htop hi rfl
        hpush hmode (hkept.store.virt _ _)

theorem inv_fin {s s' : State} {base push : List Frame} {i : Nat} {v : Value} {inst : Inst}
    {h : HandlerDecl} {caps : List Nat}
    (hsc : ScopeInv s) (hk : s.k = .withOuter i :: base) (hi : s'.insts = s.insts)
    (hii : s.insts[i]? = some inst) (hkind : inst.kind = .user h caps)
    (hk' : s'.k = .finally i v :: push ++ base)
    (hpush : ∀ g ∈ push, frameInst g = [] ∧ frameCaps g = [])
    (hpushR : ∀ g ∈ push, ∀ j l cn, g ≠ .resumeRet j l cn)
    (hmode : ∀ x ∈ modeCaps s'.mode, x = i ∨ x ∈ caps) (hkept : Kept s s') : ScopeInv s' := by
  refine scopeInv_virtual (pop := [.withOuter i]) (push := .finally i v :: push) (base := base)
    (by rw [hk]; rfl) hk' (by simp [PlainF, FreshAt]) ?_ ?_ hkept (InstsKept.of_eq hi)
    (by simp [hi]) hsc fun Lb _ hV =>
      invV_fin (s := { s with k := _ :: Lb }) (s' := { s' with k := _ }) hV rfl hi hii hkind rfl
        hpush hmode (hkept.store.virt _ _)
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · simp [PlainF, FreshAt]
    · exact plainF_of (.inl (hpush f hf).1) (hpushR f hf)
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · intro _ _ _ _ he; cases he
    · exact clauseAlloc_of (.inl (hpush f hf).1)

/-- Below a `resumeRet` are the scope ends of the clause that resumed, and its frame, whose binder
holds no fresh continuation. -/
theorem expand_resumeRet {s : State} {i : Nat} {l cn : Bool} {k0 L : List Frame}
    (h : Expand s (.resumeRet i l cn :: k0) L) :
    ∃ CP op cs ex k Lk, k0 = CP ++ .clause i op cs ex :: k ∧ (∀ f ∈ CP, ∃ cs', f = .cells cs') ∧
      (∀ F, ¬ FreshAt s (.clause i op cs ex) F) ∧ ClauseAlloc s (.clause i op cs ex) ∧
      Expand s k Lk ∧ L = .resumeRet i l cn :: .withBody i :: Lk := by
  generalize hx : Frame.resumeRet i l cn :: k0 = x at h
  cases h with
  | nil => cases hx
  | plain h1 _ _ _ => injection hx with h1' _; subst h1'; exact absurd rfl (h1 _ _ _)
  | fresh hF _ _ _ =>
    injection hx with h1' _; subst h1'
    obtain ⟨_, _, _, _, _, _, he, _⟩ := hF; cases he
  | bridge hCP hnf hA hEk =>
    injection hx with h1' h2'; cases h1'; subst h2'
    exact ⟨_, _, _, _, _, _, rfl, hCP, hnf, hA, hEk, rfl⟩

/-- A `resumeRet` leaves the stack: the clause below it is a plain frame again. -/
theorem inv_bridge {s s' : State} {i : Nat} {l cn : Bool} {k0 : List Frame}
    (hsc : ScopeInv s) (hk : s.k = .resumeRet i l cn :: k0)
    (hi : s'.insts = upd s.insts i fun x => { x with loan := l }) (hk' : s'.k = k0)
    (hmode : modeCaps s'.mode = []) (hkept : Kept s s') : ScopeInv s' := by
  obtain ⟨L, hE, hV, hci, hG⟩ := hsc
  rw [hk] at hE
  obtain ⟨CP, op, cs, ex, k, Lk, rfl, hCP, hnf, hA, hEk, rfl⟩ := expand_resumeRet hE
  have hsame : InstsSame s.insts s'.insts := hi ▸ instsSame_upd _ _ (fun _ => rfl)
  have hik := InstsKept.of_same hsame
  refine ⟨CP ++ .clause i op cs ex :: Lk, ?_,
    invV_bridge (s := { s with k := _ }) (s' := { s' with k := _ }) hV rfl hCP hi rfl hmode
      (hkept.store.virt _ _),
    fun c F j h => Nat.lt_of_lt_of_le (hci c F j (by rw [← hkept.conts]; exact h)) hsame.len,
    kept_contBound hkept hG⟩
  rw [hk']
  refine expand_push (.plain (f := .clause i op cs ex) (fun _ _ _ h => nomatch h) (fun F hF => hnf F
    (freshAt_back hkept hik hci hF)) (hA.mono hkept.len) (expand_mono hkept hik hci hEk))
    (fun f hf => ?_) (fun f hf => ?_)
  · obtain ⟨cs', rfl⟩ := hCP f hf
    exact plainF_of (.inl rfl) (fun _ _ _ h => nomatch h)
  · obtain ⟨cs', rfl⟩ := hCP f hf
    exact clauseAlloc_of (.inl rfl)

/-! ## Machine helpers -/

section
variable {s : State}

theorem upd_upd {α : Type} (f g : α → α) : ∀ (l : List α) (i : Nat), upd (upd l i f) i g = upd l i (g ∘ f)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, n + 1 => by simp only [upd]; rw [upd_upd f g l n]

theorem upd_self {α : Type} : ∀ (l : List α) (i : Nat), upd l i (fun x => x) = l
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, n + 1 => by simp only [upd]; rw [upd_self l n]

/-- A `shared` clause's exit leaves its instance as it was. -/
theorem upd_exitInst_false (l : List Inst) (i : Nat) : upd l i (exitInst false) = l :=
  upd_self l i

theorem wp_modifyInst (i : Nat) (f : Inst → Inst) {Q : Unit → State → Prop}
    (h : Q () { s with insts := upd s.insts i f }) : WP (modifyInst i f) s Q := h

/-- A clause frame's exit gives an exclusive handler's loan back (`exitInst`), then goes on with
`m`. -/
theorem wp_exitLoan {Q : Mode → State → Prop} (i : Nat) (ex : Bool) (m : Mode)
    (h : Q m { s with insts := upd s.insts i (exitInst ex) }) :
    WP (if ex = true then do modifyInst i (fun x => { x with loan := false }); pure m
      else pure m) s Q := by
  cases ex
  · rw [upd_exitInst_false] at h
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [wp_pure]; exact h
  · simp only [↓reduceIte]
    rw [wp_bind]
    refine wp_modifyInst _ _ ?_
    rw [wp_pure]; exact h

/-- A clause frame's loan flag, read off its instance's handler. -/
theorem ExOK.shared_eq {σ : Store} {i : Nat} {ex : Bool} (h : ExOK σ i ex) :
    ∀ inst hd caps, σ.insts[i]? = some inst → inst.kind = .user hd caps → ex = !hd.shared := by
  obtain ⟨inst, hd, caps, h1, h2, h3⟩ := h
  intro inst' hd' caps' h1' h2'
  rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'; exact h3

/-- The environment a clause or `finally` of instance `i` starts from. -/
def instEnv (i : Nat) (h : HandlerDecl) (caps : List Nat) : Env :=
  ("self", .selfInst i) :: (h.caps.zip caps).foldl (fun e (p, c) => (p.name, Bind.cap c) :: e) []

/-- The environment `finally` runs in: its own capability, if named, then `instEnv`. -/
def finEnv (i : Nat) (h : HandlerDecl) (caps : List Nat) : Env :=
  (h.finallyCap.map fun c => (c, Bind.cap i)).toList ++ instEnv i h caps

theorem wp_handlerEnv {Q : Env → State → Prop} {i : Nat} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} (hi : s.insts[i]? = some inst) (hk : inst.kind = .user h caps)
    (hq : Q (instEnv i h caps) s) : WP (handlerEnv i) s Q := by
  unfold handlerEnv
  rw [wp_bind]
  refine wp_instAt i fun inst' hi' => ?_
  rw [hi] at hi'; cases hi'
  rw [hk]
  exact hq

theorem wp_checkLoan {Q : Unit → State → Prop} {i : Nat} {inst : Inst} (op : String)
    (hi : s.insts[i]? = some inst) (hl : inst.loan = false) (hq : Q () s) :
    WP (checkLoan i op) s Q := by
  unfold checkLoan
  rw [wp_bind]
  refine wp_instAt i fun inst' hi' => ?_
  rw [hi] at hi'; cases hi'
  split
  · simp only [hl, Bool.and_false, Bool.false_eq_true, ite_false]; exact hq
  · exact hq

/-- A clause entry's loan check passes on a user instance whose loan is free if it is
exclusive: a `shared` handler's flag is never read. -/
theorem wp_checkLoan_user {Q : Unit → State → Prop} {i : Nat} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} (op : String) (hi : s.insts[i]? = some inst) (hk : inst.kind = .user h caps)
    (hl : h.shared = false → inst.loan = false) (hq : Q () s) : WP (checkLoan i op) s Q := by
  cases hsh : h.shared
  · exact wp_checkLoan op hi (hl hsh) hq
  · unfold checkLoan
    rw [wp_bind]
    refine wp_instAt i fun inst' hi' => ?_
    rw [hi] at hi'; cases hi'
    rw [hk]
    simp only [hsh, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hq

/-- A clause entered with its handler's loan free if it is exclusive: it counts the entry (an
exclusive one takes the loan), binds its parameters, and runs under a `clause` frame that holds
the loan exactly when the handler is exclusive. -/
theorem wp_callClause {Q : Mode → State → Prop} {i : Nat} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} {cl : Clause} {args : List Value} (hi : s.insts[i]? = some inst)
    (hk : inst.kind = .user h caps) (hl : h.shared = false → inst.loan = false)
    (hlen : cl.params.length = args.length)
    (hnb : (∀ v ∈ args, ∀ o, v ≠ .box o) ∧ ∀ v ∈ args, holdsBox v = false)
    (hq : WP (if cl.cont.isNone then
          naEnter cl.op cl.params
            (bindLoop (cl.params.zip args) s.cells.length (instEnv i h caps) []).2
        else pure ())
      { s with insts := upd s.insts i (enterInst (!h.shared)),
               cells := s.cells ++ newCells (cl.params.zip args) }
      fun _ s' => Q (.eval cl.body (bindLoop (cl.params.zip args) s.cells.length (instEnv i h caps) []).1)
        { s' with
            k := .clause i cl.op
              (bindLoop (cl.params.zip args) s.cells.length (instEnv i h caps) []).2
              (!h.shared) :: s'.k }) :
    WP (callClause i h cl args none) s Q := by
  unfold callClause
  cases hsh : h.shared
  · rw [hsh] at hq
    simp only [Bool.not_false, ite_true]
    rw [wp_bind]
    refine wp_checkLoan cl.op hi (hl hsh) ?_
    rw [wp_bind]
    refine wp_modifyInst _ _ ?_
    rw [wp_bind]
    refine wp_modifyInst _ _ ?_
    rw [wp_bind]
    have hi' : (upd (upd s.insts i fun x => { x with loan := true }) i
        fun x => { x with entries := x.entries + 1 })[i]? =
        some { inst with loan := true, entries := inst.entries + 1 } := by
      rw [upd_upd, getElem?_upd, ite_eq_left rfl, hi]; rfl
    refine wp_handlerEnv (inst := { inst with loan := true, entries := inst.entries + 1 }) hi' hk ?_
    rw [wp_bind]
    refine wp_bindParams _ _ _ hlen ?_
    rw [wp_bind, noteParamOwners_eq hnb.1 hnb.2, wp_pure, upd_upd]
    cases hc : cl.cont.isNone
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hq ⊢
      rw [wp_pure] at hq
      split
      · rename_i hcc; simp at hcc
      · rw [wp_bind, wp_pure, wp_bind]; refine wp_push _ ?_; rw [wp_pure]; exact hq
    · simp only [hc, ↓reduceIte] at hq ⊢
      rw [wp_bind]
      refine wp_mono hq fun _ s' hs' => ?_
      split
      · rename_i hcc; simp at hcc
      · rw [wp_bind, wp_pure, wp_bind]; refine wp_push _ ?_; rw [wp_pure]; exact hs'
  · rw [hsh] at hq
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [wp_bind]
    refine wp_modifyInst _ _ ?_
    rw [wp_bind]
    have hi' : (upd s.insts i fun x => { x with entries := x.entries + 1 })[i]? =
        some { inst with entries := inst.entries + 1 } := by
      rw [getElem?_upd, ite_eq_left rfl, hi]; rfl
    refine wp_handlerEnv (inst := { inst with entries := inst.entries + 1 }) hi' hk ?_
    rw [wp_bind]
    refine wp_bindParams _ _ _ hlen ?_
    rw [wp_bind, noteParamOwners_eq hnb.1 hnb.2, wp_pure]
    cases hc : cl.cont.isNone
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hq ⊢
      rw [wp_pure] at hq
      split
      · rename_i hcc; simp at hcc
      · rw [wp_bind, wp_pure, wp_bind]; refine wp_push _ ?_; rw [wp_pure]; exact hq
    · simp only [hc, ↓reduceIte] at hq ⊢
      rw [wp_bind]
      refine wp_mono hq fun _ s' hs' => ?_
      split
      · rename_i hcc; simp at hcc
      · rw [wp_bind, wp_pure, wp_bind]; refine wp_push _ ?_; rw [wp_pure]; exact hs'

/-- A perform on a user instance enters the op's clause; a `terminal` clause first pushes the
`terminal` marker that its return would hit; a `raise` op unwinds to its `with`; a `linear` or
`once` op suspends (W₃). -/
theorem wp_perform_user {Q : Mode → State → Prop} {i : Nat} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} {cl : Clause} (op : String) (args : List Value)
    (hi : s.insts[i]? = some inst) (ha : inst.active = true) (hk : inst.kind = .user h caps)
    (hcl : h.clauses.find? (·.op == op) = some cl)
    (htail : cl.kind = .tail ∨ cl.kind = .fallible → WP (callClause i h cl args none) s Q)
    (hraise : cl.kind = .raise → Q (.unwind ⟨i, .raise op args⟩) s)
    (hterm : cl.kind = .terminal →
      WP (callClause i h cl args none) { s with k := .terminal op :: s.k } Q)
    (hsusp : kindS cl.kind = true → WP (suspend i h cl args) s Q) :
    WP (perform i op args) s Q := by
  unfold perform
  rw [wp_bind]
  refine wp_instAt i fun inst' hi' => ?_
  rw [hi] at hi'; cases hi'
  simp only [ha, Bool.not_true, Bool.false_eq_true, ite_false, hk, hcl]
  cases hck : cl.kind with
  | tail => exact htail (.inl hck)
  | fallible => exact htail (.inr hck)
  | raise => rw [wp_pure]; exact hraise hck
  | terminal => rw [wp_bind]; exact wp_push _ (hterm hck)
  | linear => exact hsusp (by rw [hck]; rfl)
  | once => exact hsusp (by rw [hck]; rfl)

/-- `finishWith` deactivates instance `i`, empties its fields, and drops what they held: each
value needs no destruction, so no monitor fires. -/
theorem wp_finishWith {Q : Unit → State → Prop} {i : Nat} {inst : Inst} (p : Program)
    {g : Ghost} (hi : s.insts[i]? = some inst) (hp : s.prog = p)
    (hd : ∀ n v, (n, some v) ∈ inst.fields → DropOK p (s.store g) v)
    (hq : Q () { s with insts := upd s.insts i finishInst }) :
    WP (finishWith i) s Q := by
  unfold finishWith
  rw [wp_bind]
  refine wp_instAt i fun inst' hi' => ?_
  rw [hi] at hi'; cases hi'
  rw [wp_bind]
  refine wp_modifyInst _ _ ?_
  show WP _ { s with insts := upd s.insts i finishInst } Q
  rw [wp_bind]
  have hp' : ({ s with insts := upd s.insts i finishInst } : State).prog = p := hp
  have hd' : ∀ n v, (n, some v) ∈ inst.fields →
      DropOK p (({ s with insts := upd s.insts i finishInst } : State).store g) v := hd
  have hq' : WP (pure () : M Unit) { s with insts := upd s.insts i finishInst } Q := hq
  generalize ({ s with insts := upd s.insts i finishInst } : State) = s1 at hq' hp' hd' ⊢
  generalize hQ : (fun (_ : PUnit) s' => WP (pure () : M Unit) s' Q) = Q'
  have hq'' : Q' () s1 := by subst hQ; exact hq'
  clear hQ hq'
  generalize inst.fields = l at hd' ⊢
  induction l with
  | nil => exact hq''
  | cons e l ih =>
    obtain ⟨n, v⟩ := e
    rw [List.forIn_cons, wp_bind]
    cases v with
    | none =>
      exact ih fun n' v' h => hd' n' v' (List.mem_cons_of_mem _ h)
    | some v =>
      rw [wp_bind]
      exact wp_dropped p _ v hp' (hd' n v (List.mem_cons_self ..))
        (ih fun n' v' h => hd' n' v' (List.mem_cons_of_mem _ h))

/-- Leaving a `with`: without `finally` the instance is deactivated, with one `finally` runs
under a `finally` frame holding the `with`'s value. -/
theorem wp_exitWith {Q : Mode → State → Prop} {i : Nat} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} (v : Value) (hi : s.insts[i]? = some inst) (hk : inst.kind = .user h caps)
    (hnone : h.finBody = none → WP (finishWith i) s fun _ s' => Q (.ret v) s')
    (hsome : ∀ fb, h.finBody = some fb →
      Q (.eval fb (finEnv i h caps)) { s with k := .finally i v :: s.k }) :
    WP (exitWith i v) s Q := by
  unfold exitWith
  rw [wp_bind]
  refine wp_instAt i fun inst' hi' => ?_
  rw [hi] at hi'; cases hi'
  rw [hk]
  simp only
  split
  · rename_i hn
    rw [wp_bind]
    exact wp_mono (hnone hn) fun _ _ h => h
  · rename_i fb hfb
    rw [wp_bind]
    refine wp_handlerEnv hi hk ?_
    rw [wp_bind]
    refine wp_push _ ?_
    have := hsome fb hfb
    rw [wp_pure]
    cases hc : h.finallyCap <;> simpa [hc, finEnv] using this
end

/-! ## Handlers in the typing -/

section
variable {p : Program} {C : Cert} {g : Ghost}

theorem check₂_spec (h : check₂ p C = true) :
    (∀ fd ∈ p.fns, fnOk p C fd = true) ∧ (∀ sd ∈ p.structs, glueOk p C sd = true) ∧
      mainOk p C = true ∧ ∀ ce ∈ C.handlers, certOk p C ce = true := by
  simp only [check₂, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩

theorem check₂_enums (h : check₂ p C = true) : (p.enums.map fun e => e.name).Nodup := by
  simp only [check₂, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem check₂_variants (h : check₂ p C = true) :
    (p.enums.flatMap fun e => e.variants.map fun v => v.name).Nodup := by
  simp only [check₂, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem kindLe_refl (k : Kind) : kindLe k k = true := by cases k <;> rfl

theorem findHandler_name {hn : String} {h : HandlerDecl} (hf : findHandler p hn = some h) :
    h.name = hn := by
  unfold findHandler at hf; simpa using List.find?_some hf

theorem handlerOk_clauses {h : HandlerDecl} {sigs : List Sig} {wty : Ty}
    {esc : List (String × Nat × String)}
    (hh : handlerOk p C h sigs wty esc = true) :
    (∀ od ∈ effOps p h.effect, ∃ cl, h.clauses.find? (·.op == od.name) = some cl) ∧
      ∀ cl ∈ h.clauses, clauseOk p C h sigs wty esc cl = true := by
  simp only [handlerOk, Bool.and_eq_true, List.all_eq_true, Option.isSome_iff_exists] at hh
  exact ⟨hh.1.2, hh.2⟩

theorem handlerOk_spec {h : HandlerDecl} {sigs : List Sig} {wty : Ty}
    {esc : List (String × Nat × String)}
    (hh : handlerOk p C h sigs wty esc = true) :
    sigs.length = h.caps.length ∧
      (∀ od ∈ effOps p h.effect, ∃ cl, h.clauses.find? (·.op == od.name) = some cl) ∧
      ∀ cl ∈ h.clauses, clauseOk p C h sigs wty esc cl = true := by
  simp only [handlerOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Option.isSome_iff_exists] at hh
  obtain ⟨⟨⟨-, h3⟩, h4⟩, h5⟩ := hh
  exact ⟨h3, h4, h5⟩

theorem certOk_spec {ce : HCert} (hc : certOk p C ce = true) :
    ∃ h, findHandler p ce.handler = some h ∧ handlerOk p C h ce.sigs ce.wty ce.escs = true ∧
      ∀ fb, h.finBody = some fb → ∃ o, chk p C (finCtxW p C h ce.sigs) fb = some o ∧
        (o.ab = true → ce.finAb = true) ∧ (o.ty ≠ .never → md p o.ty = false) ∧
        ∀ r ∈ o.arr, clauseArrOk h ce.wty (finOps ce.finEscs) false r = true ∧
          h.finallyCap ≠ some r.cap := by
  unfold certOk at hc
  split at hc
  · contradiction
  · rename_i h hf
    rw [Bool.and_eq_true] at hc
    refine ⟨h, hf, hc.1, fun fb hfb => ?_⟩
    have h2 := hc.2
    rw [hfb] at h2
    simp only at h2
    split at h2
    · contradiction
    · rename_i o ho
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
        Bool.not_eq_true', List.all_eq_true, bne_iff_ne, ne_eq] at h2
      obtain ⟨⟨⟨h1, h3⟩, h4⟩, -⟩ := h2
      refine ⟨o, ho, fun ha => ?_, fun hn => h3.resolve_left hn,
        fun r hr => ⟨(h4 r hr).1, (h4 r hr).2⟩⟩
      rcases h1 with h1 | h1
      · rw [ha] at h1; cases h1
      · exact h1

theorem clauseOk_spec {h : HandlerDecl} {sigs : List Sig} {wty : Ty}
    {esc : List (String × Nat × String)} {cl : Clause}
    (hc : clauseOk p C h sigs wty esc cl = true) :
    ∃ od, findOp p h.effect cl.op = some od ∧ kindLe od.kind cl.kind = true ∧
      cl.params.map (·.ty) = od.params.map (·.ty) ∧
      ∃ o, chk p C (clauseCtxW p C h sigs cl) cl.body = some o ∧
        clauseOutOk p h wty (escOps esc [cl.op]) od cl.kind o = true := by
  unfold clauseOk at hc
  split at hc
  · contradiction
  · rename_i od hod
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, -⟩, h3⟩ := hc
    refine ⟨od, hod, h1, h2, ?_⟩
    split at h3
    · contradiction
    · rename_i o ho
      exact ⟨o, ho, (Bool.and_eq_true _ _ ▸ h3).1⟩

/-- A checked clause's value borrows only what `clauseOsOk` lists. -/
theorem clauseOk_os {h : HandlerDecl} {sigs : List Sig} {wty : Ty}
    {esc : List (String × Nat × String)} {cl : Clause}
    {o : Out} (hc : clauseOk p C h sigs wty esc cl = true)
    (ho : chk p C (clauseCtxW p C h sigs cl) cl.body = some o) : clauseOsOk C h sigs cl o = true := by
  unfold clauseOk at hc
  split at hc
  · contradiction
  · simp only [Bool.and_eq_true, ho] at hc
    exact hc.2.2

theorem subset_reachF (Γ : Ctx) : ∀ (k : Nat) (os : List Node), os ⊆ Γ.reachF k os
  | 0, _ => fun _ h => h
  | _ + 1, _ => fun _ h => List.mem_append_left _ h

/-- A `raise` clause's value, which reaches the `with`, borrows nothing. -/
theorem clauseOsOk_raise {h : HandlerDecl} {sigs : List Sig} {cl : Clause} {o : Out}
    (hc : clauseOsOk C h sigs cl o = true) (hr : cl.kind = .raise) (ht : isRefTy o.ty = true) :
    o.os = [] := by
  unfold clauseOsOk at hc
  rw [List.all_eq_true] at hc
  refine List.eq_nil_iff_forall_not_mem.mpr fun n hn => ?_
  have := hc n (subset_reachF _ _ _ (by simpa [tyOs, ht] using hn))
  cases n <;> simp [hr] at this <;> exact absurd this.1 (by decide)

/-- A clause's borrow value has live origins that are no local's and no outer variant:
`clauseOsOk` lists only state, fields and `frame` (5c-op-b, 6c). -/
theorem clauseOsOk_handOs {h : HandlerDecl} {sigs : List Sig} {cl : Clause} {o : Out}
    (hc : clauseOsOk C h sigs cl o = true) (ht : isRefTy o.ty = true)
    (hb : OsBnd o.ctx.length o.os) : HandOs o.ctx.length o.os := by
  unfold clauseOsOk at hc
  rw [List.all_eq_true] at hc
  have key : ∀ n ∈ o.os, (∃ m, n = .state m) ∨ (∃ m f, n = .field m f) ∨ n = .frame :=
    fun n hn => by
      have := hc n (subset_reachF _ _ _ (by simpa [tyOs, ht] using hn))
      cases n <;> simp at this ⊢
  refine ⟨⟨fun hn => ?_, hb⟩, fun m hm => ?_, fun hm => ?_, fun m g hm => ?_⟩
  · rcases key _ hn with ⟨m, h⟩ | ⟨m, f, h⟩ | h <;> cases h
  · rcases key _ hm with ⟨m', h⟩ | ⟨m', f, h⟩ | h <;> cases h
  · rcases key _ hm with ⟨m', h⟩ | ⟨m', f, h⟩ | h <;> cases h
  · rcases key _ hm with ⟨m', h⟩ | ⟨m', f, h⟩ | h <;> cases h

/-- A `state` origin of a clause's borrow value names its `self` (level `h.caps.length`) where the
pair's results flag `state`, or a capability of its handler (below it) where they flag `inst`
(`clauseOsOk`, 5c-op-c). -/
theorem clauseOsOk_state {h : HandlerDecl} {sigs : List Sig} {cl : Clause} {o : Out}
    (hc : clauseOsOk C h sigs cl o = true) (ht : isRefTy o.ty = true) {m : Nat}
    (hm : Node.state m ∈ o.os) :
    (m = h.caps.length ∧ (((((findCert C h.name sigs).map (·.results)).getD []).lookup
        cl.op).getD ({} : OpRes)).state = true) ∨
      (m < h.caps.length ∧ (((((findCert C h.name sigs).map (·.results)).getD []).lookup
        cl.op).getD ({} : OpRes)).inst = true) := by
  unfold clauseOsOk at hc
  rw [List.all_eq_true] at hc
  have := hc _ (subset_reachF _ _ _ (by simpa [tyOs, ht] using hm))
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact this.2

/-- An instance installed from a certificate pair serves every signature that names only its
handler's own clause kinds. -/
theorem serves_handlerSub {σ : Store} {i : Nat} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} {ce : HCert} (hi : σ.insts[i]? = some inst) (hk : inst.kind = .user h caps)
    (hf : findHandler p h.name = some h) (hce : ce ∈ C.handlers) (hceh : ce.handler = h.name)
    (hl : caps.length = h.caps.length)
    (hs : ∀ (j : Nat) (s' : Sig) (c : Nat), ce.sigs[j]? = some s' → caps[j]? = some c →
      Serves p C σ s' c)
    (hok : handlerOk p C h ce.sigs ce.wty ce.escs = true) (hg : σ.pairs i = some ce)
    (hfc : findCert C h.name ce.sigs = some ce) (hmo : InstModes p σ caps ce)
    (hlo : InstLoans p σ caps ce) {s : Sig}
    (he : s.effect = h.effect)
    (hsub : ∀ x ∈ s.kinds, x ∈ (handlerSig p h).kinds) : Serves p C σ s i := by
  refine .user hi hk hf hce hceh hl hs he (fun op k hlk => ?_) hg hfc hmo hlo
  have hm := hsub _ (lookup_mem hlk)
  simp only [handlerSig, List.mem_map] at hm
  obtain ⟨od, hod, he⟩ := hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨cl, hcl⟩ := (handlerOk_clauses hok).1 od hod
  exact ⟨cl, hcl, by simp [hcl, kindLe_refl]⟩

/-- An instance installed from a certificate pair serves its handler's own signature. -/
theorem serves_handlerSig {σ : Store} {i : Nat} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} {ce : HCert} (hi : σ.insts[i]? = some inst) (hk : inst.kind = .user h caps)
    (hf : findHandler p h.name = some h) (hce : ce ∈ C.handlers) (hceh : ce.handler = h.name)
    (hl : caps.length = h.caps.length)
    (hs : ∀ (j : Nat) (s' : Sig) (c : Nat), ce.sigs[j]? = some s' → caps[j]? = some c →
      Serves p C σ s' c)
    (hok : handlerOk p C h ce.sigs ce.wty ce.escs = true) (hg : σ.pairs i = some ce)
    (hfc : findCert C h.name ce.sigs = some ce) (hmo : InstModes p σ caps ce)
    (hlo : InstLoans p σ caps ce) :
    Serves p C σ (handlerSig p h) i :=
  serves_handlerSub hi hk hf hce hceh hl hs hok hg hfc hmo hlo rfl fun _ hx => hx

theorem real_instEnv {σ : Store} {i : Nat} {h : HandlerDecl} {caps : List Nat} {sigs : List Sig}
    (hl1 : sigs.length = h.caps.length) (hl2 : caps.length = h.caps.length)
    (hs : ∀ (j : Nat) (s' : Sig) (c : Nat), sigs[j]? = some s' → caps[j]? = some c →
      Serves p C σ s' c) (hi : ∃ inst, σ.insts[i]? = some inst ∧ inst.active = true) :
    Real p C σ (("self", .other) :: capsCtx h.caps sigs) (instEnv i h caps) := by
  refine ⟨rfl, hi, ?_⟩
  have := real_reverse (real_caps (p := p) (C := C) (σ := σ) h.caps sigs caps hl1.symm hl2.symm hs)
  simp only [capEnv_foldl, List.append_nil, capsCtx, List.map_reverse]
  exact this

theorem cellsOf_instEnv (i : Nat) (h : HandlerDecl) (caps : List Nat) :
    cellsOf (instEnv i h caps) = [] := by
  simp only [instEnv, cellsOf, capEnv_foldl, List.append_nil, cellsOf_caps]

theorem envCaps_instEnv {i : Nat} {h : HandlerDecl} {caps : List Nat} {x : Nat}
    (hx : x ∈ envCaps (instEnv i h caps)) : x ∈ caps := by
  simp only [instEnv, envCaps, capEnv_foldl, List.append_nil] at hx
  obtain ⟨q, hq⟩ := mem_envCaps_caps _ hx
  exact (List.of_mem_zip hq).2

theorem cellsOf_finEnv (i : Nat) (h : HandlerDecl) (caps : List Nat) :
    cellsOf (finEnv i h caps) = [] := by
  unfold finEnv
  cases h.finallyCap <;> simp [cellsOf, cellsOf_instEnv]

theorem envCaps_finEnv {i : Nat} {h : HandlerDecl} {caps : List Nat} {x : Nat}
    (hx : x ∈ envCaps (finEnv i h caps)) : x = i ∨ x ∈ caps := by
  unfold finEnv at hx
  cases hc : h.finallyCap with
  | none => rw [hc] at hx; exact .inr (envCaps_instEnv (by simpa using hx))
  | some c =>
    rw [hc] at hx
    simp only [Option.map_some, Option.toList_some, List.singleton_append, envCaps,
      List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact .inl rfl
    · exact .inr (envCaps_instEnv hx)

/-- `finally`'s environment realizes the context `certOk` checked it in. -/
theorem real_finEnv {σ : Store} {i : Nat} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} {ce : HCert} (hi : σ.insts[i]? = some inst) (ha : inst.active = true)
    (hk : inst.kind = .user h caps)
    (hf : findHandler p h.name = some h) (hce : ce ∈ C.handlers) (hceh : ce.handler = h.name)
    (hl : caps.length = h.caps.length)
    (hs : ∀ (j : Nat) (s' : Sig) (c : Nat), ce.sigs[j]? = some s' → caps[j]? = some c →
      Serves p C σ s' c)
    (hsl : ce.sigs.length = h.caps.length) (hok : handlerOk p C h ce.sigs ce.wty ce.escs = true)
    (hg : σ.pairs i = some ce) (hfc : findCert C h.name ce.sigs = some ce)
    (hmo : InstModes p σ caps ce) (hlo : InstLoans p σ caps ce) :
    Real p C σ (finCtx p h ce.sigs) (finEnv i h caps) := by
  have hr := real_instEnv (p := p) (C := C) (σ := σ) (i := i) hsl hl hs ⟨inst, hi, ha⟩
  unfold finCtx finEnv
  cases h.finallyCap with
  | none => simpa using hr
  | some c =>
    exact ⟨rfl, serves_handlerSub hi hk hf hce hceh hl hs hok hg hfc hmo hlo rfl
      (fun x hx => (List.mem_filter.mp hx).1), hr⟩

theorem InstsLe.length {σ σ' : Store} (hi : InstsLe σ σ') : σ.insts.length ≤ σ'.insts.length := by
  cases hl : σ.insts.length with
  | zero => exact Nat.zero_le _
  | succ n =>
    obtain ⟨inst', h', -⟩ := hi n (σ.insts[n]'(by omega)) (List.getElem?_eq_getElem _)
    exact (List.getElem?_eq_some_iff.mp h').1

theorem storeAgree_insts {S : Nat → Prop} {σ σ' : Store} (hc : σ'.cells = σ.cells)
    (ho : σ'.objs = σ.objs) (hi : InstsLe σ σ') (hk : σ'.conts = σ.conts)
    (hh : σ'.gh.hops = σ.gh.hops := by rfl) (hwr : σ'.writes = σ.writes := by rfl) :
    StoreAgree S σ σ' :=
  ⟨fun c _ => by rw [hc], ObjsLe.of_objs ho (by rw [hc]; exact Nat.le_refl _) hi.length, hi,
    fun c cell h => ⟨cell, by rw [hc]; exact h, .inl rfl⟩,
    fun o ob h => ⟨ob, by rw [ho]; exact h, id, id⟩, hk, fun c cell _ h _ _ => by rw [hc]; exact h,
    fun c cell _ h _ => ⟨cell, by rw [← hc]; exact h, rfl⟩,
    fun x _ => ⟨fun c u h => by rw [← hh]; exact h, fun _ c u h => by rw [hh]; exact h⟩,
    ⟨[], hwr, fun _ h => nomatch h⟩⟩

theorem instsLe_upd {σ σ' : Store} {i : Nat} {f : Inst → Inst} (hf : ∀ x, (f x).kind = x.kind)
    (h : σ'.insts = upd σ.insts i f) (hp : σ'.pairs = σ.pairs) : InstsLe σ σ' :=
  fun x inst hx => by
    obtain ⟨inst', h1, h2⟩ := (instsSame_upd σ.insts i hf).kind x inst hx
    exact ⟨inst', h ▸ h1, h2, by rw [hp]⟩


/-! ## Handler state in the typing (W₄) -/

/-- `certOk`'s handler-state conditions: without `finally` no field needs destruction; after
`finally` completes, no `self` of its context owes a field (`selfOwes`). -/
theorem certOk_state {ce : HCert} {h : HandlerDecl} (hc : certOk p C ce = true)
    (hf : findHandler p ce.handler = some h) :
    (h.finBody = none → ∀ q ∈ h.fields, md p q.ty = false) ∧
    ∀ fb o, h.finBody = some fb → chk p C (finCtxW p C h ce.sigs) fb = some o → o.ty ≠ .never →
      ∀ y hn fs, (y, Entry.selfS hn (some fs)) ∈ o.ctx → selfOwes p hn fs = false := by
  unfold certOk at hc
  rw [hf] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨-, hc⟩ := hc
  refine ⟨fun hb q hq => ?_, fun fb o hb ho hT y hn fs hm => ?_⟩
  · rw [hb] at hc
    simp only [List.all_eq_true, Bool.not_eq_true'] at hc
    exact hc q hq
  · rw [hb] at hc
    simp only [ho, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    rcases hc.2 with hn' | hn'
    · exact absurd hn' hT
    · rw [List.any_eq_false] at hn'
      have := hn' _ hm
      simpa using this

/-- An instance's fields are its handler's, in order: a present one is named among them. -/
theorem fieldAt_name {inst : Inst} {f : String} {v : Value} (h : FieldAt inst f = some v) :
    f ∈ inst.fields.map (·.1) := by
  unfold FieldAt at h
  cases hfind : inst.fields.find? (·.1 == f) with
  | none => rw [hfind] at h; cases h
  | some e =>
    have hm := List.mem_of_find?_eq_some hfind
    have he : e.1 = f := by simpa using List.find?_some hfind
    exact he ▸ List.mem_map_of_mem hm

/-- With distinct names, a member's lookup finds it. -/
theorem find?_fst_of_mem {α : Type} : ∀ {l : List (String × α)} {f : String} {a : α},
    (l.map (·.1)).Nodup → (f, a) ∈ l → l.find? (·.1 == f) = some (f, a)
  | [], _, _, _, h => by simp at h
  | (n, b) :: l, f, a, hnd, hm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with h | h
    · cases h; simp
    · have hne : n ≠ f := fun he => hnd.1 (he ▸ List.mem_map_of_mem (f := (·.1)) h)
      have : (n == f) = false := by simpa using hne
      simp only [List.find?_cons, this]
      exact find?_fst_of_mem hnd.2 h

/-- A present field of an instance `FieldInv` covers, read off its field list. -/
theorem fieldAt_of_mem {s : State} (hf : FieldInv s) {x : Nat} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} (hx : s.insts[x]? = some inst) (hk : inst.kind = .user h caps)
    {n : String} {v : Value} (hm : (n, some v) ∈ inst.fields) :
    FieldAt inst n = some v ∧ ∃ q ∈ h.fields, q.name = n := by
  have hfi := hf x inst hx
  simp only [hk] at hfi
  obtain ⟨h1, h2, -, -, -⟩ := hfi
  have hnd : (inst.fields.map (·.1)).Nodup := h1 ▸ h2
  refine ⟨by unfold FieldAt; rw [find?_fst_of_mem hnd hm]; rfl, ?_⟩
  have hfm : n ∈ h.fields.map (·.name) := h1 ▸ List.mem_map_of_mem (f := (·.1)) hm
  obtain ⟨q, hq, he⟩ := List.mem_map.mp hfm
  exact ⟨q, hq, he⟩

/-- `FieldInv`'s instances hold present field values of their declared types (`FieldsTy`), in
any store with the same objects and no fewer cells or instances. -/
theorem fieldsTy_of_fieldInv {s : State} {σ : Store} (hf : FieldInv s)
    (ho : ObjsLe (s.store Ghost.none) σ) {x : Nat} {inst : Inst}
    (hx : s.insts[x]? = some inst) : FieldsTy s.prog σ inst := by
  intro h caps hk n v hm
  obtain ⟨hfa, q, hq, rfl⟩ := fieldAt_of_mem hf hx hk hm
  have hfi := hf x inst hx
  simp only [hk] at hfi
  exact ⟨q, hq, rfl, vty_mono ho (hfi.2.2.1 q hq v hfa)⟩

/-- `finishWith` drops instance `i`'s present field values: each is of its declared type
(`FieldInv`), so one of a type that needs no destruction fires no monitor. -/
theorem finish_dropOK {s : State} (hf : FieldInv s) {i : Nat} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} (hi : s.insts[i]? = some inst) (hk : inst.kind = .user h caps)
    (hmd : ∀ f v, FieldAt inst f = some v → ∃ q ∈ h.fields, q.name = f ∧ md s.prog q.ty = false)
    (g : Ghost) :
    ∀ n v, (n, some v) ∈ inst.fields → DropOK s.prog (s.store g) v := by
  intro n v hm
  obtain ⟨hfa, -⟩ := fieldAt_of_mem hf hi hk hm
  obtain ⟨q, hq, hqn, hmq⟩ := hmd n v hfa
  have hfi := hf i inst hi
  simp only [hk] at hfi
  have hv := hfi.2.2.1 q hq v (hqn ▸ hfa)
  exact dropOK_of_vty (vty_mono (ObjsLe.of_objs (σ := s.store Ghost.none) (σ' := s.store g) rfl
    (Nat.le_refl _) (Nat.le_refl _)) hv) hmq

/-- Without fields, `finishWith` drops nothing. -/
theorem finish_dropOK_nil {s : State} (hf : FieldInv s) {i : Nat} {inst : Inst}
    {h : HandlerDecl} {caps : List Nat} (hi : s.insts[i]? = some inst)
    (hk : inst.kind = .user h caps) (hnil : h.fields = []) (g : Ghost) :
    ∀ n v, (n, some v) ∈ inst.fields → DropOK s.prog (s.store g) v := by
  intro n v hm
  obtain ⟨-, q, hq, -⟩ := fieldAt_of_mem hf hi hk hm
  rw [hnil] at hq; cases hq

/-- `FinSelfAt` names a `self` the context binds. -/
theorem FinSelfAt.mem {i : Nat} {hn : String} {fs : List (String × Bool)} :
    ∀ {Γ : Ctx} {env : Env}, FinSelfAt Γ env i hn fs → ∃ y, (y, Entry.selfS hn (some fs)) ∈ Γ
  | [], _, h => absurd h FinSelfAt.nil_left
  | _ :: _, [], h => absurd h FinSelfAt.nil_right
  | (x, e) :: Γ, (y, b) :: env, h => by
    rw [FinSelfAt.cons_iff] at h
    rcases h with ⟨rfl, -⟩ | h
    · exact ⟨x, List.mem_cons_self ..⟩
    · obtain ⟨y', hm⟩ := FinSelfAt.mem h
      exact ⟨y', List.mem_cons_of_mem _ hm⟩

/-- The `self` `FinSelfAt` names is realized. -/
theorem real_finSelfAt {σ : Store} {i : Nat} {hn : String} {fs : List (String × Bool)} :
    ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env → FinSelfAt Γ env i hn fs →
      SelfReal p σ hn (some fs) i
  | [], _, _, h => absurd h FinSelfAt.nil_left
  | _ :: _, [], hr, _ => absurd hr id
  | (x, e) :: Γ, (y, b) :: env, ⟨_, he, hr⟩, h => by
    rw [FinSelfAt.cons_iff] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact he
    · exact real_finSelfAt hr h

/-- A `finally` done with its fields (`FinDone`), in a context the environment realizes: every
present field of its instance is of a type that needs no destruction (owned ones by
`selfOwes = false`, the others by `SelfReal`). -/
theorem finDone_md {σ : Store} {Γ : Ctx} {env : Env} {i : Nat} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} (hr : Real p C σ Γ env) (hd : FinDone p σ Γ env i)
    (hi : σ.insts[i]? = some inst) (hk : inst.kind = .user h caps) (hne : h.fields ≠ []) :
    ∀ f v, FieldAt inst f = some v → ∃ q ∈ h.fields, q.name = f ∧ md p q.ty = false := by
  obtain ⟨hn, fs, hfs, hso⟩ := hd inst h caps hi hk hne
  obtain ⟨inst', hd', caps', h1, h2, h3, -, h4, -⟩ := real_finSelfAt hr hfs
  rw [hi] at h1; cases h1
  rw [hk] at h2; cases h2
  intro f v hv
  obtain ⟨hf1, -, hf3, -⟩ := h4 fs rfl
  rcases hf3 f v hv with ho | hm
  · exact selfOwns_or_md h3 hso hf1 ho
  · exact hm

/-- `finishWith` after `finally` completed (`FinDone`): every present field value is dropped
without a monitor. -/
theorem finish_dropOK_fin {s : State} (hf : FieldInv s) {Γ : Ctx} {env : Env} {i : Nat}
    {inst : Inst} {h : HandlerDecl} {caps : List Nat} {g : Ghost}
    (hr : Real s.prog C (s.store g) Γ env) (hd : FinDone s.prog (s.store g) Γ env i)
    (hi : s.insts[i]? = some inst) (hk : inst.kind = .user h caps) :
    ∀ n v, (n, some v) ∈ inst.fields → DropOK s.prog (s.store g) v := by
  by_cases hne : h.fields = []
  · exact finish_dropOK_nil hf hi hk hne g
  · exact finish_dropOK hf hi hk (finDone_md hr hd hi hk hne) g

/-- An association list of owned names looks each of them up as owned. -/
theorem lookup_owned {l : List Param} {q : Param} (hq : q ∈ l) :
    (l.map fun q => (q.name, true)).lookup q.name = some true := by
  induction l with
  | nil => simp at hq
  | cons a l ih =>
    by_cases ha : a.name = q.name
    · simp [ha]
    · have hb : (q.name == a.name) = false := by simpa using Ne.symm ha
      rcases List.mem_cons.mp hq with rfl | hq
      · exact absurd rfl ha
      · simp only [List.map_cons, List.lookup, hb]; exact ih hq

/-- The fragment's enums need no destruction: not linear, with scalar payloads. -/
theorem md_enum_frag (hfr : Frag p) (n : String) : md p (.enum n) = false := by
  simp only [md, Check.mustDestroy, Check.isLinear, Check.destr, Check.needsDrop, Check.mayBox,
    Bool.or_false, Bool.or_eq_false_iff]
  constructor
  · cases hf : Check.enumDecl p n with
    | none => rfl
    | some e =>
      have := (frag_enum hfr e (List.mem_of_find?_eq_some hf)).1
      simp [this]; try decide
  · unfold Check.enumAny
    cases p.enums.length with
    | zero => rfl
    | succ k =>
      simp only [Check.enumAny.go]
      cases hf : Check.enumDecl p n with
      | none => rfl
      | some e =>
        have hpay := (frag_enum hfr e (List.mem_of_find?_eq_some hf)).2
        simp only [Option.any_some, List.any_eq_false]
        intro v hv hany
        obtain ⟨t, ht, hT⟩ := List.any_eq_true.mp hany
        have := hpay v hv t ht
        revert hT this; cases t <;> simp [W2.payloadW2]

/-- A bitcopy struct is neither linear nor glued (`glueOk`). -/
private theorem ownsOne_bitcopy (hck : check₂ p C = true) {n : String} (h : bitcopy p n = true) :
    Check.ownsOne p (.struct n) = false := by
  simp only [bitcopy] at h
  cases hf : findStruct p n with
  | none => simp [hf] at h
  | some sd =>
    simp only [hf, Option.any_some] at h
    have hg := (check₂_spec hck).2.1 sd (List.mem_of_find?_eq_some hf)
    unfold glueOk at hg
    simp only [h, Bool.and_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hg
    obtain ⟨⟨-, hdes, hnone⟩, -⟩ := hg
    have hs : Check.structDecl p n = some sd := hf
    simp [Check.ownsOne, hs, hdes, Option.isNone_iff_eq_none.mp hnone]; decide

/-- A bitcopy struct holds nothing that must be destroyed: its fields are scalars or bitcopy
structs (`W4.fieldsF`). -/
private theorem namedAny_bitcopy (hck : check₂ p C = true) (hfr : Frag p) :
    ∀ (k : Nat) {n : String}, bitcopy p n = true →
      Check.namedAny p (Check.ownsOne p) k (.struct n) = false
  | 0, _, _ => by simp [Check.namedAny]
  | k + 1, n, h => by
    have h' := h
    simp only [bitcopy] at h'
    cases hf : findStruct p n with
    | none => simp [hf] at h'
    | some sd =>
      simp only [hf, Option.any_some] at h'
      have hs : Check.structDecl p n = some sd := hf
      have hF := (frag_fieldsF hfr (List.mem_of_find?_eq_some hf)).1
      simp only [W4.fieldsF, h', Bool.not_true, Bool.false_or, Bool.and_eq_true,
        List.all_eq_true] at hF
      obtain ⟨⟨⟨⟨⟨⟨-, -⟩, hc⟩, -⟩, -⟩, -⟩, -⟩ := hF
      simp only [Check.namedAny, hs, Option.any_some, List.any_eq_false]
      intro d hd
      have hd' := hc d hd
      revert hd'
      cases d.ty with
      | struct m =>
        intro hm
        simp [ownsOne_bitcopy hck hm, namedAny_bitcopy hck hfr k hm]
      | _ =>
        intro hd'
        first | (simp at hd'; done) | (cases k <;> simp [Check.namedAny, Check.ownsOne])

/-- A copy type needs no destruction: a bitcopy struct is `forget` without drop glue (R-Kinds,
`glueOk`) and holds only scalars and bitcopy structs (`W4.fieldsF`), and the fragment's enums
need none. -/
theorem md_of_copyTy (hck : check₂ p C = true) (hfr : Frag p) {t : Ty} (h : copyTy p t = true) :
    md p t = false := by
  cases t with
  | struct n =>
    simp only [copyTy] at h
    have hh : Check.heldAny p (Check.ownsOne p) (.struct n) = false := namedAny_bitcopy hck hfr _ h
    simp only [bitcopy] at h
    cases hf : findStruct p n with
    | none => simp [hf] at h
    | some sd =>
      simp only [hf, Option.any_some] at h
      have hg := (check₂_spec hck).2.1 sd (List.mem_of_find?_eq_some hf)
      unfold glueOk at hg
      simp only [h, Bool.and_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hg
      obtain ⟨⟨-, hdes, hnone⟩, -⟩ := hg
      simp [md, isLinear, needsDrop, hf, hdes, Option.isNone_iff_eq_none.mp hnone, hh]; try decide
  | enum n => exact md_enum_frag hfr n
  | _ => first | rfl | simp [copyTy] at h

/-- At `finally`'s entry its `self` (`selfE p h true`) is realized by its instance: active, every
field present (its `with` just exited: `FieldInv`'s `withOuter` clause), each owned (non-copy)
or of a copy type, which needs no destruction (`md_of_copyTy`). -/
theorem entryReal_selfFin {σ : Store} {i : Nat} {inst : Inst} {h : HandlerDecl} {caps : List Nat}
    (hi : σ.insts[i]? = some inst) (hk : inst.kind = .user h caps)
    (hf : findHandler p h.name = some h) (ha : inst.active = true)
    (hnames : inst.fields.map (·.1) = h.fields.map (·.name))
    (hall : ∀ q ∈ h.fields, ∃ v, FieldAt inst q.name = some v)
    (hcopy : ∀ q ∈ h.fields, copyTy p q.ty = true → md p q.ty = false)
    (hfb : h.finBody.isSome = true) :
    EntryReal p C σ (selfE p h true) (.selfInst i) := by
  unfold selfE
  split
  · exact ⟨inst, hi, ha⟩
  · simp only [ite_true, EntryReal]
    refine ⟨inst, h, caps, hi, hk, hf, ha, fun fs hfs => ?_, fun _ => hfb⟩
    cases hfs
    refine ⟨fun f hf' => ?_, fun f ho => ?_, fun f v hv => ?_, fun q hq hl => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf'
      exact ⟨q, (List.mem_filter.mp hq).1, rfl⟩
    · obtain ⟨q, hq, he⟩ := List.mem_map.mp (mem_of_lookup ho)
      simp only [Prod.mk.injEq] at he
      rw [← he.1]
      exact hall q (List.mem_filter.mp hq).1
    · have hm := fieldAt_name hv
      rw [hnames] at hm
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
      by_cases hc : copyTy p q.ty = true
      · exact .inr ⟨q, hq, rfl, hcopy q hq hc⟩
      · exact .inl (lookup_owned (List.mem_filter.mpr ⟨hq, by simpa using hc⟩))
    · by_cases hc : copyTy p q.ty = true
      · exact hc
      · rw [lookup_owned (List.mem_filter.mpr ⟨hq, by simpa using hc⟩)] at hl; cases hl

theorem selfE_fin {h : HandlerDecl} (hne : h.fields ≠ []) :
    selfE p h true = .selfS h.name
      (some ((h.fields.filter fun q => !copyTy p q.ty).map fun q => (q.name, true))) := by
  unfold selfE; simp [List.isEmpty_iff, hne]

/-- `self` below the context's head, where `finally`'s context has it (`GLe` keeps entries in
place): still `finally`'s, and an abort through a name bound below it found it guarded. -/
private theorem finSelf_head {Γ Δ : Ctx} {hn : String} {fs0 : List (String × Bool)} {i : Nat}
    {env : Env} {c : String} (hg : Ctx.GLe p Γ (("self", .selfS hn (some fs0)) :: Δ)) :
    ∃ fs, FinSelfAt Γ (("self", .selfInst i) :: env) i hn fs ∧
      (c ≠ "self" → Γ.abortFreeTo p c = true → selfOwes p hn fs = false) := by
  cases Γ with
  | nil => exact absurd hg id
  | cons ye Γ' =>
    obtain ⟨y, e⟩ := ye
    obtain ⟨hy, he, -⟩ := hg
    subst hy
    cases e with
    | selfS g a =>
      obtain ⟨rfl, hnm, -⟩ := he
      cases a with
      | none => cases hnm
      | some fs =>
        refine ⟨fs, FinSelfAt.cons_iff.mpr (.inl ⟨rfl, rfl⟩), fun hc hf => ?_⟩
        have hb : ("self" == c) = false := by simpa using Ne.symm hc
        simp only [Ctx.abortFreeTo, hb, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hf
        simpa [Entry.guarded] using hf.1
    | _ => simp [Entry.GLe] at he

/-- A context below `finally`'s (`finCtxW`) binds `finally`'s `self` in place, owning some fields;
an abort through a name other than `self` and `finally`'s own capability found it owing none. -/
theorem finCtxW_self {Γ : Ctx} {h : HandlerDecl} {sigs : List Sig} {i : Nat} {caps : List Nat}
    (hg : Ctx.GLe p Γ (finCtxW p C h sigs)) (hne : h.fields ≠ []) (c : String) :
    ∃ fs, FinSelfAt Γ (finEnv i h caps) i h.name fs ∧
      (c ≠ "self" → h.finallyCap ≠ some c → Γ.abortFreeTo p c = true →
        selfOwes p h.name fs = false) := by
  unfold finCtxW at hg
  rw [selfE_fin hne] at hg
  unfold finEnv instEnv
  cases hfc : h.finallyCap with
  | none =>
    simp only [hfc, Option.map_none, Option.toList_none, List.nil_append] at hg ⊢
    obtain ⟨fs, h1, h2⟩ := finSelf_head (p := p) (i := i)
      (env := (h.caps.zip caps).foldl (fun e (p, c) => (p.name, Bind.cap c) :: e) []) (c := c) hg
    exact ⟨fs, h1, fun hc _ hf => h2 hc hf⟩
  | some fc =>
    simp only [hfc, Option.map_some, Option.toList_some, List.singleton_append] at hg ⊢
    cases Γ with
    | nil => exact absurd hg id
    | cons ye Γ' =>
      obtain ⟨y0, e0⟩ := ye
      obtain ⟨hy0, -, hg'⟩ := hg
      obtain ⟨fs, h1, h2⟩ := finSelf_head (p := p) (i := i)
        (env := (h.caps.zip caps).foldl (fun e (p, c) => (p.name, Bind.cap c) :: e) []) (c := c) hg'
      refine ⟨fs, FinSelfAt.cons_iff.mpr (.inr h1), fun hc hfc' hf => h2 hc ?_⟩
      have hb : (y0 == c) = false := by
        subst hy0; simpa using fun h => hfc' (by rw [h])
      simp only [Ctx.abortFreeTo, hb, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hf
      exact hf.2

/-- An unwind out of `finally` (an abort through a capability of its handler, not `self` and not
its own capability) leaves a context done with its fields. -/
theorem finDone_abort {σ : Store} {Γ : Ctx} {h : HandlerDecl} {sigs : List Sig} {i : Nat}
    {caps : List Nat} {inst : Inst} {c : String}
    (hi : σ.insts[i]? = some inst) (hk : inst.kind = .user h caps)
    (hg : Ctx.GLe p Γ (finCtxW p C h sigs)) (hc : c ≠ "self") (hfc : h.finallyCap ≠ some c)
    (hf : Γ.abortFreeTo p c = true) : FinDone p σ Γ (finEnv i h caps) i := by
  intro inst' h' caps' hi' hk' hne
  rw [hi] at hi'; cases hi'
  rw [hk] at hk'; cases hk'
  obtain ⟨fs, h1, h2⟩ := finCtxW_self (i := i) (caps := caps) hg hne c
  exact ⟨h.name, fs, h1, h2 hc hfc hf⟩

/-- `finally` completed in a context below its own (`certOk`'s end condition: no `self` it binds
owes a field): it is done with its fields. -/
theorem finDone_end {σ : Store} {Γ : Ctx} {h : HandlerDecl} {sigs : List Sig} {i : Nat}
    {caps : List Nat} {inst : Inst}
    (hi : σ.insts[i]? = some inst) (hk : inst.kind = .user h caps)
    (hg : Ctx.GLe p Γ (finCtxW p C h sigs))
    (hend : ∀ y hn fs, (y, Entry.selfS hn (some fs)) ∈ Γ → selfOwes p hn fs = false) :
    FinDone p σ Γ (finEnv i h caps) i := by
  intro inst' h' caps' hi' hk' hne
  rw [hi] at hi'; cases hi'
  rw [hk] at hk'; cases hk'
  obtain ⟨fs, h1, -⟩ := finCtxW_self (i := i) (caps := caps) hg hne "self"
  obtain ⟨y, hm⟩ := FinSelfAt.mem h1
  exact ⟨h.name, fs, h1, hend y h.name fs hm⟩

/-- `FinSelfAt` of a context below another (`GLe` keeps `self` entries in place, owning some
fields): the same `self`, owning possibly fewer. -/
theorem FinSelfAt.gle {i : Nat} {hn : String} :
    ∀ {Γ Δ : Ctx} {env : Env} {fs : List (String × Bool)}, Ctx.GLe p Γ Δ →
      FinSelfAt Δ env i hn fs → ∃ fs', FinSelfAt Γ env i hn fs'
  | [], [], _, _, _, h => absurd h FinSelfAt.nil_left
  | _ :: _, _ :: _, [], _, _, h => absurd h FinSelfAt.nil_right
  | (_, a) :: Γ, (_, b) :: Δ, (_, bd) :: env, fs, ⟨_, hab, hl⟩, h => by
    rw [FinSelfAt.cons_iff] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · cases a with
      | selfS g a0 =>
        obtain ⟨rfl, hnm, -⟩ := hab
        cases a0 with
        | none => cases hnm
        | some fs' => exact ⟨fs', FinSelfAt.cons_iff.mpr (.inl ⟨rfl, rfl⟩)⟩
      | _ => simp [Entry.GLe] at hab
    · obtain ⟨fs', h'⟩ := FinSelfAt.gle hl h
      exact ⟨fs', FinSelfAt.cons_iff.mpr (.inr h')⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => absurd h id
end

/-! ## What `NaPos` reads going forward (`NaFw`) -/

/-- A held continuation of cells appended to whose new cells hold none was held before. -/
theorem holdsCont_app_back {cells X : List Cell} (hX : ∀ cell ∈ X, ∀ k, cell.val ≠ some (.cont k))
    {b c : Nat} (h : HoldsCont (cells ++ X) b c) : HoldsCont cells b c := by
  obtain ⟨cell, hb, hv⟩ := h
  by_cases hlt : b < cells.length
  · exact ⟨cell, by rw [List.getElem?_append_left hlt] at hb; exact hb, hv⟩
  · rw [List.getElem?_append_right (by omega)] at hb
    exact absurd hv (hX cell (List.mem_of_getElem? hb) c)

/-- Instances kept at their kind (fresh continuations' instances among the old ones), cells
appended to with no continuation, and continuations unchanged. -/
theorem NaFw.grow {s s' : State} {X : List Cell} (hi : InstsSame s.insts s'.insts)
    (hc : s'.cells = s.cells ++ X) (hX : ∀ cell ∈ X, ∀ k, cell.val ≠ some (.cont k))
    (hn : s'.conts = s.conts)
    (hcI : ∀ (c : Nat) (F : List Frame) (j : Nat), s.conts[c]? = some ⟨some F, j, .fresh⟩ →
      j < s.insts.length) : NaFw s s' := by
  refine ⟨hi.kind, fun b c ⟨cell, hb, hv⟩ => ⟨cell, ?_, hv⟩, fun _ _ _ h => hn ▸ h,
    fun g F hF => ?_⟩
  · rw [hc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1, hb]
  · obtain ⟨i, op, cs, ex, b, c, rfl, ⟨inst', h', caps, cl, hi', hk', hc', hs'⟩, hb, hh, hcn⟩ := hF
    rw [hn] at hcn
    have hlt := hcI c F i hcn
    obtain ⟨inst0, hi0⟩ : ∃ inst0, s.insts[i]? = some inst0 := ⟨_, List.getElem?_eq_getElem hlt⟩
    obtain ⟨inst'', hi'', hk''⟩ := hi.kind i inst0 hi0
    rw [hi'] at hi''; cases hi''
    exact ⟨i, op, cs, ex, b, c, rfl, ⟨inst0, h', caps, cl, hi0, hk''.symm.trans hk', hc', hs'⟩, hb,
      holdsCont_app_back hX (hc ▸ hh), hcn⟩

/-- Cells appended to with no continuation, instances and continuations unchanged. -/
theorem NaFw.app {s s' : State} {X : List Cell} (hc : s'.cells = s.cells ++ X)
    (hX : ∀ cell ∈ X, ∀ k, cell.val ≠ some (.cont k))
    (hi : s'.insts = s.insts) (hn : s'.conts = s.conts) : NaFw s s' :=
  ⟨fun _ inst h => ⟨inst, hi ▸ h, rfl⟩,
    fun b c ⟨cell, hb, hv⟩ => ⟨cell, by
      rw [hc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1, hb], hv⟩,
    fun _ _ _ h => hn ▸ h,
    fun _ _ => FreshAt.back (fun _ inst h => ⟨inst, hi ▸ h, rfl⟩)
      (fun _ _ h => holdsCont_app_back hX (hc ▸ h)) (fun _ _ _ h => hn ▸ h)⟩

/-- Instances kept at their kind (fresh continuations' instances among the old ones), cells and
continuations unchanged. -/
theorem NaFw.insts {s s' : State} (hi : InstsSame s.insts s'.insts) (hc : s'.cells = s.cells)
    (hn : s'.conts = s.conts)
    (hcI : ∀ (c : Nat) (F : List Frame) (j : Nat), s.conts[c]? = some ⟨some F, j, .fresh⟩ →
      j < s.insts.length) : NaFw s s' :=
  NaFw.grow (X := []) hi (by simp [hc]) (by simp) hn hcI

/-- Killing cells that hold no continuation (`CellSafe`), instances and continuations unchanged. -/
theorem NaFw.kill {p : Program} {g : Ghost} {s s' : State} {l : List Nat}
    (hc : s'.cells = killCells s.cells l) (hsafe : ∀ c ∈ l, CellSafe p (s.store g) c)
    (hi : s'.insts = s.insts) (hn : s'.conts = s.conts) : NaFw s s' := by
  refine ⟨fun _ inst h => ⟨inst, hi ▸ h, rfl⟩, fun b c ⟨cell, hb, hv⟩ => ?_, fun _ _ _ h => hn ▸ h,
    fun _ _ => FreshAt.back (fun _ inst h => ⟨inst, hi ▸ h, rfl⟩) (fun b c ⟨cell', hb', hv'⟩ => ?_)
      (fun _ _ _ h => hn ▸ h)⟩
  · by_cases hbl : b ∈ l
    · obtain ⟨cell', hb', hd⟩ := hsafe b hbl
      have hb'' : s.cells[b]? = some cell' := hb'
      rw [hb] at hb''; cases hb''
      exact absurd (hd _ hv).1 id
    · exact ⟨cell, by rw [hc, killCells_other _ _ _ hbl]; exact hb, hv⟩
  · rw [hc] at hb'
    have hlt : b < s.cells.length := by
      have := (List.getElem?_eq_some_iff.mp hb').1; rwa [length_killCells] at this
    obtain ⟨cell, hcell, hval, -⟩ :=
      killCells_spec l s.cells b _ (List.getElem?_eq_getElem hlt)
    rw [hb'] at hcell; cases hcell
    rcases hval with h | h
    · exact ⟨_, List.getElem?_eq_getElem hlt, h ▸ hv'⟩
    · rw [h] at hv'; cases hv'

/-- `NaPos` past a top frame that ends no activation of `cs0`'s and, if a suspending clause's, has
a binder holding no continuation. -/
theorem NaPos.pop1 {s : State} {a : Act} {cs0 : List Nat} {f : Frame} {k : List Frame}
    (h : NaPos s a cs0 (f :: k)) (hE : ¬ f.Ends s cs0)
    (hC : ∀ i op cs' ex b c, f = .clause i op cs' ex → SuspAt s.insts i op → cs'.getLast? = some b →
      ¬ HoldsCont s.cells b c) : NaPos s a cs0 k := by
  generalize hfk : f :: k = k0 at h
  cases h with
  | @here pre post g hg hca hfr =>
    cases pre with
    | nil => cases hfk; exact absurd hg hE
    | cons x pre' =>
      simp only [List.cons_append, List.cons.injEq] at hfk
      obtain ⟨rfl, rfl⟩ := hfk
      exact .here hg (fun r hr f' hf' => hca r hr f' (List.mem_cons_of_mem _ hf'))
        (hfr.sub fun _ h => List.mem_cons_of_mem _ h)
  | @cont pre post F i c b op cs' ex hca hfr hsp hb hh hcn hF =>
    cases pre with
    | nil => cases hfk; exact absurd hh (hC _ _ _ _ _ _ rfl hsp hb)
    | cons x pre' =>
      simp only [List.cons_append, List.cons.injEq] at hfk
      obtain ⟨rfl, rfl⟩ := hfk
      exact .cont (fun r hr f' hf' => hca r hr f' (List.mem_cons_of_mem _ hf'))
        (hfr.sub fun _ h => List.mem_cons_of_mem _ h) hsp hb hh hcn hF

/-- `NaBnd` over popping a top frame: each activation after it is one before it, with its cell and
referent, that the frame does not end. -/
theorem NaBnd.pop1 {s s' : State} {f : Frame} {k : List Frame} (h : NaBnd s) (hk : s.k = f :: k)
    (hk' : s'.k = k) (hf : NaFw s s')
    (hC : ∀ i op cs' ex b c, f = .clause i op cs' ex → SuspAt s.insts i op →
      cs'.getLast? = some b → ¬ HoldsCont s.cells b c)
    (ha : ∀ a' ∈ s'.acts, ∃ a ∈ s.acts, a'.cell = a.cell ∧ a'.loc = a.loc ∧
      ∀ cs0, a.cell ∈ cs0 → ¬ f.Ends s cs0) : NaBnd s' := by
  intro a' ha'
  obtain ⟨a, hm, hc, hl, hE⟩ := ha a' ha'
  obtain ⟨cs0, hcs, hp⟩ := h a hm
  rw [hk] at hp
  exact ⟨cs0, hc ▸ hcs, hk' ▸ ((hp.pop1 (hE cs0 hcs) hC).fw hf hl)⟩

/-- What an exit frame `.call cs` ends: activations of cells among `cs` only. -/
theorem Frame.Ends.call_not {s : State} {cs cs0 : List Nat} {c : Nat} (hc : c ∈ cs0) (hn : c ∉ cs) :
    ¬ (Frame.call cs).Ends s cs0 := by
  simp only [Frame.Ends]; rintro rfl; exact hn hc

/-- A frame without parameters ends no activation. -/
theorem Frame.Ends.none {s : State} {cs0 : List Nat} {f : Frame} (hf : f.params? = none) :
    ¬ f.Ends s cs0 := by cases f <;> simp_all [Frame.Ends, Frame.params?]

/-- `NaBnd` over popping a top frame without parameters, activations kept or dropped. -/
theorem NaBnd.pop0 {s s' : State} {f : Frame} {k : List Frame} (h : NaBnd s) (hk : s.k = f :: k)
    (hk' : s'.k = k) (hf : NaFw s s') (hfp : f.params? = none)
    (ha : ∀ a' ∈ s'.acts, a' ∈ s.acts) : NaBnd s' :=
  h.pop1 hk hk' hf (fun _ _ _ _ _ _ he => by subst he; simp [Frame.params?] at hfp)
    fun a' h' => ⟨a', ha a' h', rfl, rfl, fun _ _ => Frame.Ends.none hfp⟩

/-- `NaBnd` over popping an exit `.call cs` whose activations `endCells cs` dropped. -/
theorem NaBnd.popCall {s s' : State} {cs : List Nat} {k : List Frame} (h : NaBnd s)
    (hk : s.k = .call cs :: k) (hk' : s'.k = k) (hf : NaFw s s')
    (ha : s'.acts = s.acts.filter fun a => !cs.contains a.cell) : NaBnd s' :=
  h.pop1 hk hk' hf (fun _ _ _ _ _ _ he => by cases he) fun a' h' => by
    rw [ha, List.mem_filter] at h'
    refine ⟨a', h'.1, rfl, rfl, fun _ hc => Frame.Ends.call_not hc ?_⟩
    simpa using h'.2

/-- `NaBnd` over popping a clause's exit whose cells hold no continuation (`CellSafe`) and whose
activations `endCells cs` dropped. -/
theorem NaBnd.popClause {p : Program} {g : Ghost} {s s' : State} {i : Nat} {op : String}
    {cs : List Nat} {ex : Bool} {k : List Frame} (h : NaBnd s) (hk : s.k = .clause i op cs ex :: k)
    (hk' : s'.k = k) (hf : NaFw s s') (hsafe : ∀ c ∈ cs, CellSafe p (s.store g) c)
    (ha : s'.acts = s.acts.filter fun a => !cs.contains a.cell) : NaBnd s' :=
  h.pop1 hk hk' hf (fun i' op' cs' ex' b c he _ hb ⟨cell, hcell, hv⟩ => by
      cases he
      obtain ⟨cell', hc', hd⟩ := hsafe b (List.mem_of_getLast? hb)
      have hc'' : s.cells[b]? = some cell' := hc'
      rw [hcell] at hc''; cases hc''
      exact (hd _ hv).1)
    fun a' h' => by
      rw [ha, List.mem_filter] at h'
      refine ⟨a', h'.1, rfl, rfl, fun cs0 hc he => ?_⟩
      simp only [Frame.Ends] at he
      obtain ⟨rfl, -⟩ := he
      simp_all

/-! ## Capture: activations around a suspending clause's continuation -/

/-- A clause frame's fresh continuation is the one its binder holds. -/
theorem FreshAt.uniq {s : State} {g : Frame} {F F' : List Frame} (h : FreshAt s g F)
    (h' : FreshAt s g F') : F = F' := by
  obtain ⟨i, op, cs, ex, b, c, rfl, -, hb, ⟨cell, hcl, hv⟩, hcn⟩ := h
  obtain ⟨i', op', cs', ex', b', c', he, -, hb', ⟨cell', hcl', hv'⟩, hcn'⟩ := h'
  cases he
  rw [hb] at hb'; cases hb'
  rw [hcl] at hcl'; cases hcl'
  rw [hv] at hv'; cases hv'
  rw [hcn] at hcn'; cases hcn'
  rfl

/-- The scoping expands the continuation a frame of the stack holds fresh. -/
theorem Expand.at_fresh {s : State} : ∀ {k L : List Frame}, Expand s k L →
    ∀ (pre : List Frame) (g : Frame) (post F : List Frame), k = pre ++ g :: post →
      FreshAt s g F → ∃ LF, Expand s F LF := by
  intro k L h
  induction h with
  | nil => intro pre g post F hk; cases pre <;> cases hk
  | plain _ hnf _ _ ih =>
    intro pre g post F hk hF
    cases pre with
    | nil => cases hk; exact absurd hF (hnf F)
    | cons x pre' =>
      simp only [List.cons_append, List.cons.injEq] at hk
      exact ih pre' g post F hk.2 hF
  | @bridge i l cn CP op cs ex k' L' hCP hnf _ _ ih =>
    intro pre g post F hk hF
    have hcl : ∀ f ∈ CP, ∀ F, ¬ FreshAt s f F := fun f hf F ⟨_, _, _, _, _, _, he, _⟩ => by
      obtain ⟨_, rfl⟩ := hCP f hf; cases he
    cases pre with
    | nil =>
      cases hk
      obtain ⟨_, _, _, _, _, _, he, _⟩ := hF; cases he
    | cons x pre' =>
      simp only [List.cons_append, List.cons.injEq] at hk
      obtain ⟨-, hk⟩ := hk
      rcases List.append_eq_append_iff.mp hk.symm with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
      · cases a' with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h2
          obtain ⟨rfl, -⟩ := h2; exact absurd hF (hnf F)
        | cons y a'' =>
          simp only [List.cons_append, List.cons.injEq] at h2
          obtain ⟨rfl, -⟩ := h2
          exact absurd hF (hcl _ (by rw [h1]; simp) F)
      · cases c' with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h2
          obtain ⟨rfl, -⟩ := h2; exact absurd hF (hnf F)
        | cons y c'' =>
          simp only [List.cons_append, List.cons.injEq] at h2
          exact ih c'' g post F h2.2 hF
  | @fresh f F0 k' LF L' hF0 _ hEF _ _ ih =>
    intro pre g post F hk hF
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hk
      obtain ⟨rfl, -⟩ := hk
      exact ⟨LF, (FreshAt.uniq hF0 hF) ▸ hEF⟩
    | cons x pre' =>
      simp only [List.cons_append, List.cons.injEq] at hk
      exact ih pre' g post F hk.2 hF

/-- Frames lying in a stack the scoping expands. -/
def InExp (s : State) (fs : List Frame) : Prop := ∃ Q R L, Expand s (Q ++ fs ++ R) L

theorem InExp.sub {s : State} {Q fs R : List Frame} (h : InExp s (Q ++ fs ++ R)) : InExp s fs := by
  obtain ⟨Q', R', L, hE⟩ := h
  exact ⟨Q' ++ Q, R ++ R', L, by simpa [List.append_assoc] using hE⟩

theorem InExp.alloc {s : State} {fs : List Frame} (h : InExp s fs) : ∀ g ∈ fs, ClauseAlloc s g := by
  obtain ⟨Q, R, L, hE⟩ := h
  exact fun g hg => hE.clauseAlloc g (by simp [hg])

theorem InExp.fresh {s : State} {fs : List Frame} (h : InExp s fs) {g : Frame} (hg : g ∈ fs)
    {F : List Frame} (hF : FreshAt s g F) : InExp s F := by
  obtain ⟨Q, R, L, hE⟩ := h
  obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hg
  obtain ⟨LF, hEF⟩ := hE.at_fresh (Q ++ p1) g (p2 ++ R) F (by simp) hF
  exact ⟨[], [], LF, by simpa using hEF⟩

section
variable {s s' : State} {a a' : Act}
  (hi : ∀ (i : Nat) (inst : Inst), s.insts[i]? = some inst →
    ∃ inst', s'.insts[i]? = some inst' ∧ inst'.kind = inst.kind)
  (hc : ∀ b c, HoldsCont s.cells b c → HoldsCont s'.cells b c)
  (hn : ∀ (c : Nat) (F : List Frame) (j : Nat), s.conts[c]? = some ⟨some F, j, .fresh⟩ →
    s'.conts[c]? = some ⟨some F, j, .fresh⟩)
  (hback : ∀ g F, ClauseAlloc s g → FreshAt s' g F → FreshAt s g F)
  (hl : a'.loc = a.loc)

include hback hl in
/-- `FreshAbove` forward over frames the scoping expands, fresh continuations held anew only by
clause frames naming cells that did not exist. -/
theorem FreshAbove.move : ∀ {fs : List Frame}, FreshAbove s a fs → InExp s fs →
    FreshAbove s' a' fs := by
  intro fs h
  induction h with
  | mk h1 _ ih =>
    intro hE
    refine .mk (fun g hg F hF => ?_) fun g hg F hF => ?_
    · have hF0 := hback g F (hE.alloc g hg) hF
      exact fun r hr => h1 g hg F hF0 r (hl ▸ hr)
    · have hF0 := hback g F (hE.alloc g hg) hF
      exact ih g hg F hF0 (hE.fresh hg hF0)

include hi hc hn hback hl in
/-- `NaPos` forward over frames the scoping expands. -/
theorem NaPos.move {cs : List Nat} : ∀ {k : List Frame}, NaPos s a cs k → InExp s k →
    NaPos s' a' cs k := by
  intro k h
  induction h with
  | @here pre post g hg hca hfr =>
    intro hE
    have hg' : g.Ends s' cs := by
      cases g <;> simp only [Frame.Ends] at hg ⊢
      · exact hg
      · obtain ⟨h1, inst, h', caps, cl, hi0, hk0, hc0, hs0⟩ := hg
        obtain ⟨inst', hi', hk'⟩ := hi _ inst hi0
        exact ⟨h1, inst', h', caps, cl, hi', hk'.trans hk0, hc0, hs0⟩
    exact .here hg' (fun r hr => hca r (hl ▸ hr))
      (FreshAbove.move hback hl hfr (InExp.sub (Q := []) (R := g :: post) (by simpa using hE)))
  | @cont pre post F i c b op cs' ex hca hfr hsp hb hh hcn _ ih =>
    intro hE
    obtain ⟨inst, h', caps, cl, hi0, hk0, hc0, hs0⟩ := hsp
    obtain ⟨inst', hi', hk'⟩ := hi _ inst hi0
    have hfr0 : FreshAt s (.clause i op cs' ex) F :=
      ⟨i, op, cs', ex, b, c, rfl, ⟨inst, h', caps, cl, hi0, hk0, hc0, hs0⟩, hb, hh, hcn⟩
    exact .cont (fun r hr => hca r (hl ▸ hr))
      (FreshAbove.move hback hl hfr (InExp.sub (Q := []) (R := _ :: post) (by simpa using hE)))
      ⟨inst', h', caps, cl, hi', hk'.trans hk0, hc0, hs0⟩ hb (hc _ _ hh) (hn _ _ _ hcn)
      (ih (hE.fresh (by simp) hfr0))

end

/-- `NaPos` in `A ++ B`: in `A`, or below it, every exit frame and fresh continuation of `A`
newer than the referent. -/
theorem NaPos.split {s : State} {a : Act} {cs : List Nat} {A B : List Frame}
    (h : NaPos s a cs (A ++ B)) :
    NaPos s a cs A ∨ (CellsAboveA a A ∧ FreshAbove s a A ∧ NaPos s a cs B) := by
  generalize hk : A ++ B = k at h
  have hs : ∀ {X Y : List Frame} {f : Frame}, f ∈ X → f ∈ X ++ Y := fun h => List.mem_append_left _ h
  cases h with
  | @here pre post g hg hca hfr =>
    rcases List.append_eq_append_iff.mp hk with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · subst h1
      rw [h2]
      refine .inr ⟨fun r hr f hf => hca r hr f (by simp [hf]), hfr.sub fun f hf => by simp [hf],
        NaPos.here hg (fun r hr f hf => hca r hr f ?_) (hfr.sub fun f hf => by simp [hf])⟩
      rcases List.mem_append.mp hf with hf | hf <;> simp [hf]
    · cases c' with
      | nil =>
        simp only [List.append_nil, List.nil_append] at h1 h2
        subst h1 h2
        exact .inr ⟨fun r hr f hf => hca r hr f (hs hf), hfr,
          NaPos.here (pre := []) hg (fun r hr f hf => hca r hr f (by simp_all)) .nil⟩
      | cons y c'' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        subst h1
        exact .inl (NaPos.here hg hca hfr)
  | @cont pre post F i c b op cs' ex hca hfr hsp hb hh hcn hF =>
    rcases List.append_eq_append_iff.mp hk with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · subst h1
      rw [h2]
      refine .inr ⟨fun r hr f hf => hca r hr f (by simp [hf]), hfr.sub fun f hf => by simp [hf],
        NaPos.cont (fun r hr f hf => hca r hr f ?_) (hfr.sub fun f hf => by simp [hf])
          hsp hb hh hcn hF⟩
      rcases List.mem_append.mp hf with hf | hf <;> simp [hf]
    · cases c' with
      | nil =>
        simp only [List.append_nil, List.nil_append] at h1 h2
        subst h1 h2
        exact .inr ⟨fun r hr f hf => hca r hr f (hs hf), hfr,
          NaPos.cont (pre := []) (fun r hr f hf => hca r hr f (by simp_all)) .nil hsp hb hh hcn hF⟩
      | cons y c'' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        subst h1
        exact .inl (NaPos.cont hca hfr hsp hb hh hcn hF)

/-- `NaPos` below frames `X` whose exit frames and fresh continuations are newer than the
referent. -/
theorem NaPos.prepend {s : State} {a : Act} {cs : List Nat} {X B : List Frame}
    (h : NaPos s a cs B) (hX : CellsAboveA a X) (hXF : FreshAbove s a X) :
    NaPos s a cs (X ++ B) := by
  cases h with
  | @here pre post g hg hca hfr =>
    rw [← List.append_assoc]
    exact .here hg (fun r hr f hf => by
      rcases List.mem_append.mp hf with hf | hf
      · rcases List.mem_append.mp hf with hf | hf
        · exact hX r hr f hf
        · exact hca r hr f (List.mem_append_left _ hf)
      · exact hca r hr f (List.mem_append_right _ hf)) (hXF.append hfr)
  | @cont pre post F i c b op cs' ex hca hfr hsp hb hh hcn hF =>
    rw [← List.append_assoc]
    exact .cont (fun r hr f hf => by
      rcases List.mem_append.mp hf with hf | hf
      · rcases List.mem_append.mp hf with hf | hf
        · exact hX r hr f hf
        · exact hca r hr f (List.mem_append_left _ hf)
      · exact hca r hr f (List.mem_append_right _ hf)) (hXF.append hfr) hsp hb hh hcn hF

theorem upd_kind_fw {insts : List Inst} {i : Nat} {f : Inst → Inst} (hf : ∀ x, (f x).kind = x.kind) :
    ∀ (j : Nat) (inst : Inst), insts[j]? = some inst →
      ∃ inst', (upd insts i f)[j]? = some inst' ∧ inst'.kind = inst.kind := by
  intro j inst h
  rw [getElem?_upd, h]
  split
  · exact ⟨f inst, rfl, hf inst⟩
  · exact ⟨inst, rfl, rfl⟩

theorem upd_kind_bw {insts : List Inst} {i : Nat} {f : Inst → Inst} (hf : ∀ x, (f x).kind = x.kind) :
    ∀ (j : Nat) (inst' : Inst), (upd insts i f)[j]? = some inst' →
      ∃ inst, insts[j]? = some inst ∧ inst.kind = inst'.kind := by
  intro j inst' h
  rw [getElem?_upd] at h
  split at h
  · obtain ⟨inst0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨inst0, h0, (hf inst0).symm⟩
  · exact ⟨inst', h, rfl⟩

/-- The scoping reads of a state only its cells, continuations and instances. -/
theorem Expand.congr {s t : State} (hc : t.cells = s.cells) (hn : t.conts = s.conts)
    (hi : t.insts = s.insts) {k L : List Frame} (h : Expand t k L) : Expand s k L := by
  have hF : ∀ f F, FreshAt t f F ↔ FreshAt s f F := fun f F => by
    unfold FreshAt HoldsCont SuspAt; rw [hc, hn, hi]
  have hA : ∀ f, ClauseAlloc t f ↔ ClauseAlloc s f := fun f => by
    unfold ClauseAlloc; rw [hc]
  induction h with
  | nil => exact .nil
  | plain h1 h2 h3 _ ih => exact .plain h1 (fun F h => h2 F ((hF _ F).mpr h)) ((hA _).mp h3) ih
  | bridge h1 h2 h3 _ ih => exact .bridge h1 (fun F h => h2 F ((hF _ F).mpr h)) ((hA _).mp h3) ih
  | fresh h1 h2 _ _ ih1 ih2 => exact .fresh ((hF _ _).mp h1) ((hA _).mp h2) ih1 ih2

/-- Below a top frame holding no fresh continuation and no bridge, the scoping expands the rest. -/
theorem Expand.of_top {s : State} {f : Frame} {k L : List Frame} (h : Expand s (f :: k) L)
    (hf : ∀ F, ¬ FreshAt s f F) (hr : ∀ i l cn, f ≠ .resumeRet i l cn) : ∃ L', Expand s k L' := by
  cases h with
  | plain _ _ _ h => exact ⟨_, h⟩
  | bridge => exact absurd rfl (hr _ _ _)
  | fresh h1 _ _ _ => exact absurd h1 (hf _)

/-- A suspending clause's entry (`suspend`): the frames `pre ++ [.withBody i]` move into a fresh
continuation `c` its binder `nb` (its last cell, every cell of it new) holds. An activation lying
in them lies through the clause frame; one below stays, the frames and the continuation above it
newer than its referent, which is older than every cell made. -/
theorem NaBnd.capture {s s' : State} {pre post : List Frame} {i : Nat} {op : String}
    {cs : List Nat} {ex : Bool} {nb c : Nat} {X : List Cell} {bcell : Cell}
    (h : NaBnd s) {t : State} {top : Frame} (hsc : ScopeInv t) (htk : t.k = top :: s.k)
    (htop : ∀ F, ¬ FreshAt t top F) (htopR : ∀ i l cn, top ≠ .resumeRet i l cn)
    (htc : t.cells = s.cells) (htn : t.conts = s.conts) (hti : t.insts = s.insts)
    (hk : s.k = pre ++ .withBody i :: post)
    (hk' : s'.k = .clause i op cs ex :: post)
    (hcells : s'.cells = s.cells ++ X ++ [bcell])
    (hbv : bcell.val = some (.cont c))
    (hnb : nb = s.cells.length + X.length) (hlast : cs.getLast? = some nb)
    (hcsge : ∀ x ∈ cs, s.cells.length ≤ x) (hc : c = s.conts.length)
    (hconts : s'.conts = s.conts ++ [⟨some (pre ++ [.withBody i]), i, .fresh⟩])
    (hi : ∀ (j : Nat) (inst : Inst), s.insts[j]? = some inst →
      ∃ inst', s'.insts[j]? = some inst' ∧ inst'.kind = inst.kind)
    (hib : ∀ (j : Nat) (inst' : Inst), s'.insts[j]? = some inst' →
      ∃ inst, s.insts[j]? = some inst ∧ inst.kind = inst'.kind)
    (hsusp : SuspAt s'.insts i op) (hacts : s'.acts = s.acts)
    (hlt : ∀ a ∈ s.acts, ∀ r, a.loc.root = .cell r → r < s.cells.length) : NaBnd s' := by
  obtain ⟨L0, hE0, -, -, hcl0⟩ := hsc
  rw [htk] at hE0
  obtain ⟨L, hE⟩ := hE0.of_top htop htopR
  replace hE := hE.congr htc htn hti
  have hcl : ∀ (b : Nat) (cell : Cell) (c : Nat), s.cells[b]? = some cell →
      cell.val = some (.cont c) → c < s.conts.length := fun b cell c h1 h2 => by
    rw [← htn]; exact hcl0 b cell c (by rw [htc]; exact h1) h2
  have hlt' : ∀ b, b < s.cells.length → s'.cells[b]? = s.cells[b]? := fun b hb => by
    rw [hcells, List.append_assoc, List.getElem?_append_left hb]
  have hcf : ∀ c', c' < s.conts.length → s'.conts[c']? = s.conts[c']? := fun c' hc' => by
    rw [hconts, List.getElem?_append_left hc']
  have hc' : ∀ b c, HoldsCont s.cells b c → HoldsCont s'.cells b c := fun b c ⟨cell, hb, hv⟩ =>
    ⟨cell, by rw [hlt' b (List.getElem?_eq_some_iff.mp hb).1]; exact hb, hv⟩
  have hn : ∀ (c : Nat) (F : List Frame) (j : Nat), s.conts[c]? = some ⟨some F, j, .fresh⟩ →
      s'.conts[c]? = some ⟨some F, j, .fresh⟩ := fun c F j h0 => by
    rw [hcf c (List.getElem?_eq_some_iff.mp h0).1]; exact h0
  have hback : ∀ g F, ClauseAlloc s g → FreshAt s' g F → FreshAt s g F := by
    intro g F ha ⟨i', op', cs', ex', b', c', hg, ⟨inst', h', caps, cl, hi', hk', hc0, hs0⟩, hb',
      ⟨cell, hcell, hv⟩, hcn⟩
    subst hg
    have hb'lt := ha i' op' cs' ex' rfl b' (List.mem_of_getLast? hb')
    rw [hlt' b' hb'lt] at hcell
    have hc'lt := hcl b' cell c' hcell hv
    rw [hcf c' hc'lt] at hcn
    obtain ⟨inst, hi0, hk0⟩ := hib i' inst' hi'
    exact ⟨i', op', cs', ex', b', c', rfl, ⟨inst, h', caps, cl, hi0, hk0.trans hk', hc0, hs0⟩, hb',
      ⟨cell, hcell, hv⟩, hcn⟩
  have hE' : InExp s ((pre ++ [.withBody i]) ++ post) := ⟨[], [], L, by simpa [hk] using hE⟩
  have hbin : HoldsCont s'.cells nb c :=
    ⟨bcell, by rw [hcells, hnb]; simp, hbv⟩
  have hcn : s'.conts[c]? = some ⟨some (pre ++ [.withBody i]), i, .fresh⟩ := by
    rw [hconts, hc]; simp
  have hfr : FreshAt s' (.clause i op cs ex) (pre ++ [.withBody i]) :=
    ⟨i, op, cs, ex, nb, c, rfl, hsusp, hlast, hbin, hcn⟩
  intro a ha
  rw [hacts] at ha
  obtain ⟨cs0, hcs0, hp⟩ := h a ha
  have hcab : CellsAboveA a [.clause i op cs ex] := fun r hr f hf cs1 hcs1 x hx => by
    simp only [List.mem_singleton] at hf; subst hf
    simp only [Frame.params?, Option.some.injEq] at hcs1; subst hcs1
    exact Nat.lt_of_lt_of_le (hlt a ha r hr) (hcsge x hx)
  refine ⟨cs0, hcs0, ?_⟩
  rw [hk']
  rw [hk, show pre ++ Frame.withBody i :: post = (pre ++ [.withBody i]) ++ post by simp] at hp
  rcases hp.split with hin | ⟨hca, hfa, hpost⟩
  · exact NaPos.cont (pre := []) (by simpa using hcab) .nil hsusp hlast hbin hcn
      (NaPos.move hi hc' hn hback rfl hin (InExp.sub (Q := []) (R := post) (by simpa using hE')))
  · have hpost' := NaPos.move hi hc' hn hback rfl hpost
      (InExp.sub (Q := pre ++ [.withBody i]) (R := []) (by simpa using hE'))
    have hfa' := FreshAbove.move hback rfl hfa (InExp.sub (Q := []) (R := post) (by simpa using hE'))
    exact NaPos.prepend (X := [.clause i op cs ex]) hpost' hcab
      (.mk (fun g hg F hF => by
          simp only [List.mem_singleton] at hg; subst hg
          rw [← FreshAt.uniq hfr hF]; exact hca)
        fun g hg F hF => by
          simp only [List.mem_singleton] at hg; subst hg
          rw [← FreshAt.uniq hfr hF]; exact hfa')

/-- Every live activation's referent is rooted below the watermark of a stack `KTy` types, so
below every cell (`NaPos.root_lt`, `kty_pinWalk`). -/
theorem NaBnd.roots_lt {p : Program} {C : Cert} {s : State} {σ : Store} {Γ : Ctx} {env : Env}
    {T : Ty} {os : List Node} {ab : Bool} {w n : Nat} (h : NaBnd s) (hσi : σ.insts = s.insts)
    (hσc : σ.cells = s.cells) (hk : KTy p C σ Γ env T os ab w n s.k) (hw : w ≤ s.cells.length) :
    ∀ a ∈ s.acts, ∀ r, a.loc.root = .cell r → r < s.cells.length := fun a ha r hr => by
  obtain ⟨cs, hcs, hp⟩ := h a ha
  exact Nat.lt_of_lt_of_le (hp.root_lt hσi hσc hcs (kty_pinWalk hk) r hr) hw

/-- `NaBnd` over pushing a frame holding no fresh continuation whose parameter cells are newer
than every live activation's referent, activations kept. -/
theorem NaBnd.push1 {s s' : State} {f : Frame} (h : NaBnd s) (hk' : s'.k = f :: s.k)
    (hf : NaFw s s') (hacts : s'.acts = s.acts) (hfr : ∀ F, ¬ FreshAt s' f F)
    (hlt : ∀ a ∈ s.acts, ∀ r, a.loc.root = .cell r → ∀ cs, f.params? = some cs → ∀ c ∈ cs, r < c) :
    NaBnd s' :=
  h.stepA (pop := []) (push := [f]) (base := s.k) rfl hk' (by simp) hf fun a' ha' =>
    .inl ⟨a', hacts ▸ ha', rfl, rfl, fun r hr g hg cs hcs c hc => by
      simp only [List.mem_singleton] at hg; subst hg
      exact hlt a' (hacts ▸ ha') r hr cs hcs c hc,
      FreshAbove.of_not fun g hg F hF => by
        simp only [List.mem_singleton] at hg; subst hg; exact hfr F hF⟩

end KW.Soundness
