/-
Assignment and handler fields (W₄): `q = e` evaluates `e` above an `assign` frame, and a value
returning to that frame is written into the cell of a local the context owns, or of a borrow local
(which then borrows what the value's origins reach, `Ctx.assignTo`), or into field `f` of `self`,
whose old value needs no destruction and is dropped. `self.f` is read in place (a copy field) or
moved out (a non-copy one, by `finally`, which owns it). `*b = e` writes through a `match &mut`
binder `b` (step 6b), which holds a borrow into a payload of a local's enum (`CellRooted.mu`,
`PayRoot`): the payload takes the value, the enum keeps its variant (`VarOK`) and its type.
-/
module

public import KW.Soundness.EvalFacts
public import KW.Soundness.Walk
public import KW.Soundness.StepBorrow

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert} {g : Ghost} {s : State} {v : Value}
  {k : List Frame} {Γ : Ctx} {env : Env} {T : Ty} {os : List Node} {ab : Bool} {w n : Nat}

/-! ## Handler fields -/

theorem eq_of_nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => nomatch ha
  | x :: l, hn, a, b, ha, hb, he => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (he ▸ List.mem_map_of_mem hb') hn.1
    · exact absurd (he.symm ▸ List.mem_map_of_mem ha') hn.1
    · exact eq_of_nodup_map hn.2 ha' hb' he

theorem fieldAt_mem_names {inst : Inst} {f : String} {v : Value} (h : FieldAt inst f = some v) :
    f ∈ inst.fields.map (·.1) := by
  unfold FieldAt at h
  obtain ⟨x, hx, -⟩ := Option.bind_eq_some_iff.mp h
  exact List.mem_map.mpr ⟨x, List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx⟩

theorem fieldAt_setFieldInst_none_self (g : String) (x : Inst) :
    FieldAt (setFieldInst g none x) g = none := by
  rw [fieldAt_setFieldInst]
  cases x.fields.find? (·.1 == g) <;> simp

private theorem count_takeField_list (o : Nat) (g : String) :
    ∀ fs : List (String × Option Value), (fs.map (·.1)).Nodup → g ∈ fs.map (·.1) →
      ((fs.map fun (n, old) => if n == g then (n, (none : Option Value)) else (n, old)).flatMap
          fun f => optObjs f.2).count o +
        (optObjs ((fs.find? (·.1 == g)).bind (·.2))).count o =
      (fs.flatMap fun f => optObjs f.2).count o
  | [], _, h => by simp at h
  | (n, old) :: fs, hnd, hg => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases hn : n = g
    · subst hn
      have htail : (fs.map fun (n', old') =>
          if n' == n then (n', (none : Option Value)) else (n', old')) = fs := by
        refine (List.map_congr_left fun e he => ?_).trans (List.map_id fs)
        obtain ⟨n', old'⟩ := e
        have : n' ≠ n := fun h => hnd.1 (h ▸ List.mem_map_of_mem (f := (·.1)) he)
        simp [this]
      simp only [List.map_cons, beq_self_eq_true, ite_true, htail, List.flatMap_cons,
        List.find?_cons, Option.bind_some, List.count_append, optObjs]
      simp
      omega
    · have hng : (n == g) = false := by simpa using hn
      have hg' : g ∈ fs.map (·.1) := by
        simp only [List.map_cons, List.mem_cons] at hg
        exact hg.resolve_left (Ne.symm hn)
      have ih := count_takeField_list o g fs hnd.2 hg'
      simp only [List.map_cons, hng, Bool.false_eq_true, ite_false, List.flatMap_cons,
        List.find?_cons, List.count_append] at ih ⊢
      omega

/-- Moving field `g` out (`setSlot (.field i g) none`): its value's objects leave the instance. -/
theorem count_fieldObjs_take (o : Nat) (g : String) (x : Inst)
    (hnd : (x.fields.map (·.1)).Nodup) (hg : g ∈ x.fields.map (·.1)) :
    (fieldObjs (setFieldInst g none x)).count o + (optObjs (FieldAt x g)).count o =
      (fieldObjs x).count o :=
  count_takeField_list o g x.fields hnd hg

/-- A `finally` frame of instance `i` on a scoped stack: `i`'s `withOuter` is not on it (it was
popped before `finally` ran, and nothing above re-installs `i`). -/
theorem scoped_fin_noOuter {insts : List Inst} {i : Nat} :
    ∀ {L : List Frame}, Scoped insts L → (∃ v, Frame.finally i v ∈ L) → Frame.withOuter i ∉ L
  | [], _, ⟨_, hv⟩ => nomatch hv
  | f :: L, ⟨_, h2, h3⟩, ⟨v, hv⟩ => by
    intro hw
    rcases List.mem_cons.mp hv with rfl | hv'
    · simp only [FrameScoped] at h2
      rcases List.mem_cons.mp hw with he | hw'
      · cases he
      · exact h2.1 (.inr (.inl hw'))
    · rcases List.mem_cons.mp hw with rfl | hw'
      · simp only [FrameScoped] at h2; exact h2.1 (.inr (.inr ⟨v, hv'⟩))
      · exact scoped_fin_noOuter h3 ⟨v, hv'⟩ hw'

/-- The logical stack keeps every `finally` frame of the machine's. -/
theorem expand_finally {s : State} {x : Nat} {v : Value} {k L : List Frame} (h : Expand s k L) :
    Frame.finally x v ∈ k → Frame.finally x v ∈ L := by
  induction h with
  | nil => exact id
  | plain _ _ _ _ ih =>
    intro hw
    rcases List.mem_cons.mp hw with h | h
    · rw [h]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)
  | bridge hCP _ _ _ ih =>
    intro hw
    rcases List.mem_cons.mp hw with h | h
    · cases h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨cs', h'⟩ := hCP _ h; cases h'
    rcases List.mem_cons.mp h with h | h
    · cases h
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h))
  | fresh hF _ _ _ _ ih2 =>
    intro hw
    rcases List.mem_cons.mp hw with h | h
    · obtain ⟨_, _, _, _, _, _, he, _⟩ := hF; rw [← h] at he; cases he
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih2 h))

/-- `setSlot (.field i g) ov` keeps the scoping (kinds, activity, loans); handler state keeps
`FieldInv` when a value written is of the field's type, and a field emptied (`finally`'s move)
is a non-copy one of an instance whose `withOuter` is gone and whose handler has a `finally`. -/
theorem invV_setField {s : State} {i : Nat} {g : String} {ov : Option Value} (hsc : ScopeV s)
    (hov : ∀ inst h caps, s.insts[i]? = some inst → inst.kind = .user h caps → ∀ q ∈ h.fields,
      q.name = g → (∀ v, ov = some v → VTy s.prog (s.store Ghost.none) v q.ty) ∧
        (ov = none → copyTy s.prog q.ty = false))
    (hwo : ov = none → Frame.withOuter i ∉ s.k)
    (hfin : ov = none → ∀ inst h caps, s.insts[i]? = some inst → inst.kind = .user h caps →
      h.finBody ≠ none) :
    ScopeV { s with insts := upd s.insts i (setFieldInst g ov) } := by
  obtain ⟨⟨hst, hmo, hac, hbe⟩, ⟨hlo, hab⟩, hfl⟩ := hsc
  have hsame : InstsSame s.insts (upd s.insts i (setFieldInst g ov)) :=
    instsSame_upd _ _ (fun _ => rfl)
  have hO : ObjsLe (s.store Ghost.none)
      ({ s with insts := upd s.insts i (setFieldInst g ov) }.store Ghost.none) :=
    ObjsLe.of_objs rfl (Nat.le_refl _) (by simp [State.store, length_upd])
  refine ⟨⟨scoped_same hsame hst, fun x hx => (live_same hsame).mp (hmo x hx), fun x hx => ?_,
    ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨a, h1, h2⟩ := hac x ((live_same hsame).mpr hx)
    refine ⟨if x = i then setFieldInst g ov a else a, ?_, ?_⟩
    · show (upd s.insts i _)[x]? = _
      rw [getElem?_upd, h1]; split <;> rfl
    · split <;> exact h2
  · intro x a h' cs' h1 h2 y hy
    obtain ⟨b, hb, hb1, hb2⟩ := getElem?_upd_some h1
    have : b.kind = a.kind := by by_cases hx : x = i <;> simp_all
    exact hbe x b h' cs' hb (this.trans h2) y hy
  · intro x a h' caps' h1 hk1 hsh h2
    obtain ⟨b, hb, hb1, hb2⟩ := getElem?_upd_some h1
    have e : a.kind = b.kind ∧ a.loan = b.loan := by
      by_cases hx : x = i
      · rw [hb1 hx]; exact ⟨rfl, rfl⟩
      · rw [hb2 hx]; exact ⟨rfl, rfl⟩
    rw [e.1] at hk1; rw [e.2] at h2
    exact hlo x b h' caps' hb hk1 hsh h2
  · intro pre j op cs ex post hs
    obtain ⟨N, h1, h2, h3, h4, h5⟩ := hab pre j op cs ex post hs
    refine ⟨N, h1, by show N ≤ (upd s.insts i _).length; rw [length_upd]; exact h2, h3, h4,
      fun x a h' cs'' hx h6 h7 y hy => ?_⟩
    obtain ⟨b, hb', hb1, hb2⟩ := getElem?_upd_some h6
    have : b.kind = a.kind := by by_cases hx : x = i <;> simp_all
    exact h5 x b h' cs'' hx hb' (this.trans h7) y hy
  · intro x a hx
    obtain ⟨b, hb, hb1, hb2⟩ := getElem?_upd_some hx
    by_cases hxi : x = i
    · subst hxi
      have ha := hb1 rfl
      subst ha
      have hfb := hfl x b hb
      show match (setFieldInst g ov b).kind with
        | .root _ => (setFieldInst g ov b).fields = []
        | .user h _ => _
      rw [setFieldInst_kind]
      cases hkb : b.kind with
      | root e =>
        rw [hkb] at hfb
        simp only at hfb ⊢
        simp [setFieldInst, hfb]
      | user h caps =>
        rw [hkb] at hfb
        obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hfb
        have hnames : (setFieldInst g ov b).fields.map (·.1) = b.fields.map (·.1) := by
          simp only [setFieldInst, List.map_map]
          congr 1; funext e; obtain ⟨n, o⟩ := e; simp only [Function.comp]; split <;> rfl
        have hfa : ∀ q ∈ h.fields, q.name ≠ g →
            FieldAt (setFieldInst g ov b) q.name = FieldAt b q.name :=
          fun q _ hq => fieldAt_setFieldInst_ne _ _ hq
        have hfg : ∀ q ∈ h.fields, q.name = g → FieldAt (setFieldInst g ov b) q.name = ov := by
          intro q hq hqg
          rw [fieldAt_setFieldInst]
          have hm : q.name ∈ b.fields.map (·.1) := by
            rw [n1]; exact List.mem_map_of_mem (f := (·.name)) hq
          obtain ⟨e, he, hen⟩ := List.mem_map.mp hm
          cases hfd : b.fields.find? (·.1 == q.name) with
          | none => exact absurd hfd (List.find?_isSome.mpr ⟨e, he, by simp [hen]⟩ |>
              Option.isSome_iff_ne_none.mp)
          | some e' => simp [hqg]
        refine ⟨hnames.trans n1, n2, fun q hq v hv => ?_, fun ha q hq hc => ?_, fun hw q hq => ?_,
          fun ha hnf q hq => ?_⟩
        · by_cases hqg : q.name = g
          · rw [hfg q hq hqg] at hv
            exact vty_mono hO ((hov b h caps hb hkb q hq hqg).1 v hv)
          · rw [hfa q hq hqg] at hv
            exact vty_mono hO (n3 q hq v hv)
        · by_cases hqg : q.name = g
          · rw [hfg q hq hqg]
            cases ov with
            | some v => exact ⟨v, rfl⟩
            | none => exact absurd hc (by rw [(hov b h caps hb hkb q hq hqg).2 rfl]; simp)
          · rw [hfa q hq hqg]; exact n4 ha q hq hc
        · by_cases hqg : q.name = g
          · rw [hfg q hq hqg]
            cases ov with
            | some v => exact ⟨v, rfl⟩
            | none => exact absurd hw (hwo rfl)
          · rw [hfa q hq hqg]; exact n5 hw q hq
        · by_cases hqg : q.name = g
          · rw [hfg q hq hqg]
            cases ov with
            | some v => exact ⟨v, rfl⟩
            | none => exact absurd hnf (hfin rfl b h caps hb hkb)
          · rw [hfa q hq hqg]
            exact n6 (by simpa [setFieldInst] using ha) hnf q hq
    · have ha := hb2 hxi
      subst ha
      exact fieldInvAt_of (s := s) (s' := { s with insts := upd s.insts i (setFieldInst g ov) })
        ⟨rfl, fun _ ob h => ⟨ob, h, rfl⟩, Nat.le_refl _⟩
        (by simp [length_upd]) rfl rfl id id (hfl x a hb)

/-- `inv_setField` on the machine's stack: an emptied field's instance has its `finally` frame on
the stack, and its handler a `finally`. -/
theorem inv_setField {s : State} {i : Nat} {g : String} {ov : Option Value} (hsc : ScopeInv s)
    (hov : ∀ inst h caps, s.insts[i]? = some inst → inst.kind = .user h caps → ∀ q ∈ h.fields,
      q.name = g → (∀ v, ov = some v → VTy s.prog (s.store Ghost.none) v q.ty) ∧
        (ov = none → copyTy s.prog q.ty = false))
    (hfin : ov = none → ∃ v, Frame.finally i v ∈ s.k)
    (hfb : ov = none → ∀ inst h caps, s.insts[i]? = some inst → inst.kind = .user h caps →
      h.finBody ≠ none) :
    ScopeInv { s with insts := upd s.insts i (setFieldInst g ov) } := by
  have hik : InstsKept s { s with insts := upd s.insts i (setFieldInst g ov) } :=
    InstsKept.of_same (instsSame_upd _ _ (fun _ => rfl))
  obtain ⟨L, hE, hV, hci, hG⟩ := hsc
  refine ⟨L, expand_mono (s := s) (s' := { s with insts := upd s.insts i (setFieldInst g ov) })
    (Kept.of_eq rfl rfl) hik hci hE,
    invV_setField (s := { s with k := L }) hV (fun inst h caps h1 h2 q hq hqg => hov inst h caps h1 h2 q hq hqg)
      (fun hn => scoped_fin_noOuter hV.ambient.stack (by
        obtain ⟨v, hv⟩ := hfin hn; exact ⟨v, expand_finally hE hv⟩)) hfb,
    fun c F j h => ?_, hG⟩
  show j < (upd s.insts i _).length
  rw [length_upd]; exact hci c F j h

/-- A context without borrow locals dereferences nothing. -/
theorem derefPlace_noRef {Γ : Ctx} (h : Ctx.NoRef Γ) : ∀ q, derefPlace p Γ q = none
  | .var x => by
    simp only [derefPlace]
    split
    · rename_i r hr; exact absurd hr (h.find_ne_ref x r)
    · rfl
  | .deref q => by simp only [derefPlace, derefPlace_noRef h q]
  | .selfField _ => rfl
  | .field _ _ => rfl
  | .gen _ _ => rfl

/-- Nothing is read through a borrow. -/
theorem chk_read_deref {Γ : Ctx} (h : Ctx.NoRef Γ) (ln : Nat) (q : Place) :
    chk p C Γ (.read ln (.deref q)) = none := by
  simp only [chk, derefPlace_noRef h]

/-- Reading field `f` of active instance `i`, present with value `v` (`readLoc` of `.field i f`):
a copy of a copyable value (a fresh object for a bitcopy struct; an `&mut` reborrowed with a fresh
tag, `copyRes`), otherwise the value moves out of the field. Restated over `copyRes`
(per-borrow-tags.md). -/
theorem wp_readField {s : State} {Q : Value → State → Prop} {i : Nat} {f : String} {inst : Inst}
    {v : Value} (hi : s.insts[i]? = some inst) (hact : inst.active = true)
    (hany : inst.fields.any (·.1 == f) = true) (hv : FieldAt inst f = some v)
    (hpl : ∀ t x ps, v = .enum t x ps → FlatPs ps) (hfobj : ∀ o fs, v ≠ .fobj o fs)
    (hbox : ∀ o, v ≠ .box o)
    (hmove : (∃ q, v = .cont q) ∨ (∃ q, v = .queue q) ∨
      (∃ t x ps, v = .enum t x ps ∧ (findEnum s.prog t).any (·.copy) = false) →
      Q v { naNote s (.field i f) 0 true with insts := upd s.insts i (setFieldInst f none) })
    (hplain : (∀ o, v ≠ .obj o) → (∀ q, v ≠ .cont q) → (∀ q, v ≠ .queue q) →
      (∀ t x ps, v = .enum t x ps → (findEnum s.prog t).any (·.copy) = true) →
      Q (copyRes (naNote s (.field i f) 0 false) v).1 (copyRes (naNote s (.field i f) 0 false) v).2)
    (hobj : ∀ o ob, v = .obj o → s.objs[o]? = some ob → bitcopy s.prog ob.ty = true →
      Q (.obj s.objs.length)
        { naNote s (.field i f) 0 false with objs := s.objs ++ [⟨ob.ty, false, false, none⟩] })
    (hobjm : ∀ o ob, v = .obj o → s.objs[o]? = some ob → bitcopy s.prog ob.ty = false →
      Q v { naNote s (.field i f) 0 true with insts := upd s.insts i (setFieldInst f none) }) :
    WP (readLoc .clear (.field i f) 0) s Q := by
  unfold readLoc walkTo
  rw [wp_bind, wp_bind]
  simp only [walk]
  rw [wp_bind]
  refine wp_checkRoot_field hi hact hany ?_
  simp only [enterZone, Loc.root]
  rw [wp_bind, wp_pure, wp_pure, wp_bind]
  refine wp_frozenAt (zoneCalm_pastHandle zoneCalm_clear) ?_
  rw [wp_pure]
  simp only [slotVal]
  rw [wp_bind, wp_bind]
  refine wp_instAt i fun inst' hi' => ?_
  rw [hi] at hi'; cases hi'
  rw [wp_pure]
  have hv' : ((inst.fields.find? (·.1 == f)).bind (·.2)) = some v := hv
  simp only [hv']
  cases v with
  | enum t x ps =>
    have hf := hpl t x ps rfl
    simp only [copyable, copyablePs_flat hf, pure_bind, Bool.and_true]
    rw [wp_bind, wp_bind, wp_get, wp_pure]
    cases hb : (findEnum s.prog t).any (·.copy)
    · simp only [Bool.false_eq_true, ite_false, naAccess]
      rw [wp_bind, wp_modify, wp_bind]
      refine wp_modifyInst _ _ ?_
      rw [wp_pure, naNote_insts]
      exact hmove (.inr (.inr ⟨t, x, ps, rfl, hb⟩))
    · simp only [ite_true, copyV_enum_flat hf, naAccess]
      rw [wp_bind, wp_modify, wp_pure]
      exact hplain (by simp) (by simp) (by simp) (by rintro t' x' ps' h; cases h; exact hb)
  | obj o =>
    simp only [copyable]
    rw [wp_bind, wp_bind, wp_get, wp_bind]
    refine wp_objAt o fun ob hob => ?_
    rw [wp_pure]
    cases hb : bitcopy s.prog ob.ty with
    | true =>
      simp only [ite_true, copyV, naAccess]
      rw [wp_bind, wp_modify, wp_bind]
      refine wp_objAt o fun ob' hob' => ?_
      rw [naNote_objs, hob] at hob'; cases hob'
      rw [wp_bind]
      refine wp_newObj _ ?_
      rw [naNote_objs]; exact hobj o ob rfl hob hb
    | false =>
      simp only [Bool.false_eq_true, ite_false, naAccess]
      rw [wp_bind, wp_modify, wp_bind]
      refine wp_modifyInst _ _ ?_
      rw [wp_pure, naNote_insts]
      exact hobjm o ob rfl hob hb
  | cont q =>
    simp only [copyable]; rw [wp_bind, wp_pure]; simp only [Bool.false_eq_true, ite_false, naAccess]
    rw [wp_bind, wp_modify, wp_bind]
    refine wp_modifyInst _ _ ?_
    rw [wp_pure, naNote_insts]
    exact hmove (.inl ⟨q, rfl⟩)
  | queue q =>
    simp only [copyable]; rw [wp_bind, wp_pure]; simp only [Bool.false_eq_true, ite_false, naAccess]
    rw [wp_bind, wp_modify, wp_bind]
    refine wp_modifyInst _ _ ?_
    rw [wp_pure, naNote_insts]
    exact hmove (.inr (.inl ⟨q, rfl⟩))
  | fobj o fs => exact absurd rfl (hfobj o fs)
  | box o => exact absurd rfl (hbox o)
  | ref l a w =>
    simp only [copyable]; rw [wp_bind, wp_pure]; simp only [ite_true, naAccess]
    rw [wp_bind, wp_modify]
    exact wp_copyV_res (by simp) (by simp) (by simp) (hplain (by simp) (by simp) (by simp) (by simp))
  | _ =>
    simp only [copyable]; rw [wp_bind, wp_pure]; simp only [ite_true, copyV, naAccess]
    rw [wp_bind, wp_modify, wp_pure]
    exact hplain (by simp) (by simp) (by simp) (by simp)

/-- Reading field `f` of active instance `i` holding a struct with fields (F1): as
`wp_readField`, a bitcopy one is copied (`copyV`, fresh objects per struct level), any other moved
out of the field. -/
theorem wp_readField_fobj {s : State} {Q : Value → State → Prop} {i : Nat} {f : String}
    {inst : Inst} {o : Nat} {fs : List (Option Value)} (hi : s.insts[i]? = some inst)
    (hact : inst.active = true) (hany : inst.fields.any (·.1 == f) = true)
    (hv : FieldAt inst f = some (.fobj o fs))
    (hcopy : ∀ ob, s.objs[o]? = some ob → bitcopy s.prog ob.ty = true →
      WP (copyV (.fobj o fs)) (naNote s (.field i f) 0 false) Q)
    (hmove : ∀ ob, s.objs[o]? = some ob → bitcopy s.prog ob.ty = false →
      Q (.fobj o fs)
        { naNote s (.field i f) 0 true with insts := upd s.insts i (setFieldInst f none) }) :
    WP (readLoc .clear (.field i f) 0) s Q := by
  unfold readLoc walkTo
  rw [wp_bind, wp_bind]
  simp only [walk]
  rw [wp_bind]
  refine wp_checkRoot_field hi hact hany ?_
  simp only [enterZone, Loc.root]
  rw [wp_bind, wp_pure, wp_pure, wp_bind]
  refine wp_frozenAt (zoneCalm_pastHandle zoneCalm_clear) ?_
  rw [wp_pure]
  simp only [slotVal]
  rw [wp_bind, wp_bind]
  refine wp_instAt i fun inst' hi' => ?_
  rw [hi] at hi'; cases hi'
  rw [wp_pure]
  have hv' : ((inst.fields.find? (·.1 == f)).bind (·.2)) = some (.fobj o fs) := hv
  simp only [hv', copyable]
  rw [wp_bind, wp_bind, wp_get, wp_bind]
  refine wp_objAt o fun ob hob => ?_
  rw [wp_pure]
  cases hb : bitcopy s.prog ob.ty with
  | true =>
    simp only [ite_true, naAccess]
    rw [wp_bind, wp_modify]
    exact hcopy ob hob hb
  | false =>
    simp only [Bool.false_eq_true, ite_false, naAccess]
    rw [wp_bind, wp_modify, wp_bind]
    refine wp_modifyInst _ _ ?_
    rw [wp_pure, naNote_insts]
    exact hmove ob hob hb

/-- The ownership list after `finally` moves field `f` out: owned elsewhere as before, never `f`. -/
theorem lookup_take (f : String) : ∀ (fs : List (String × Bool)) (g : String),
    (fs.map fun (g', o) => if g' == f then (g', false) else (g', o)).lookup g = some true →
      g ≠ f ∧ fs.lookup g = some true
  | [], _, h => by simp at h
  | (a, o) :: fs, g, h => by
    by_cases hga : g = a
    · subst hga
      by_cases hgf : g = f
      · subst hgf; simp at h
      · have hb : (g == f) = false := by simpa using hgf
        simp only [List.map_cons, hb, Bool.false_eq_true, ite_false, List.lookup,
          beq_self_eq_true] at h
        exact ⟨hgf, by simp [List.lookup, h]⟩
    · have hb : (g == a) = false := by simpa using hga
      have hf : ((if (a == f) = true then (a, false) else (a, o)).1) = a := by split <;> rfl
      have h' : (fs.map fun (g', o) => if g' == f then (g', false) else (g', o)).lookup g =
          some true := by
        revert h; simp only [List.map_cons, List.lookup]
        split
        · rename_i he; exfalso; apply hga; revert he; split <;> simp
        · exact id
      obtain ⟨h1, h2⟩ := lookup_take f fs g h'
      exact ⟨h1, by simp [List.lookup, hb, h2]⟩

theorem lookup_take_ne (f : String) : ∀ (fs : List (String × Bool)) (g : String), g ≠ f →
    fs.lookup g = some true →
      (fs.map fun (g', o) => if g' == f then (g', false) else (g', o)).lookup g = some true
  | [], _, _, h => by simp at h
  | (a, o) :: fs, g, hgf, h => by
    by_cases hga : g = a
    · subst hga
      have hb : (g == f) = false := by simpa using hgf
      simp only [List.lookup, beq_self_eq_true] at h
      simp [hgf, h]
    · have hb : (g == a) = false := by simpa using hga
      simp only [List.lookup, hb] at h
      have ih := lookup_take_ne f fs g hgf h
      have hf : ((if (a == f) = true then (a, false) else (a, o)).1) = a := by split <;> rfl
      simp only [List.map_cons, List.lookup]
      split
      · rename_i he; exfalso; apply hga; revert he; split <;> simp
      · exact ih

/-- `finally`'s `self` after it moves field `f` out of its instance. -/
theorem selfReal_take {σ σ' : Store} {i : Nat} {hn f : String} {fs : List (String × Bool)}
    (hσ : σ'.insts = upd σ.insts i (setFieldInst f none)) (h : SelfReal p σ hn (some fs) i) :
    SelfReal p σ' hn (some (fs.map fun (g', o) => if g' == f then (g', false) else (g', o))) i := by
  obtain ⟨inst, hd, caps, hi, hk, hf, ha, hown, hlink⟩ := h
  obtain ⟨n1, n2, n3, n4⟩ := hown fs rfl
  refine ⟨setFieldInst f none inst, hd, caps, by rw [hσ, getElem?_upd]; simp [hi], hk, hf, ha,
    fun fs' hfs' => ?_, fun _ => hlink rfl⟩
  simp only [Option.some.injEq] at hfs'
  subst hfs'
  refine ⟨fun x hx => ?_, fun g hg => ?_, fun g v hv => ?_, fun q hq hg => ?_⟩
  · obtain ⟨⟨a, o⟩, ha', rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, hq, hqn⟩ := n1 (a, o) ha'
    exact ⟨q, hq, by simp only at hqn ⊢; split <;> simpa using hqn⟩
  · obtain ⟨hgf, hg'⟩ := lookup_take f fs g hg
    rw [fieldAt_setFieldInst_ne _ _ hgf]; exact n2 g hg'
  · by_cases hgf : g = f
    · subst hgf; rw [fieldAt_setFieldInst_none_self] at hv; cases hv
    · rw [fieldAt_setFieldInst_ne _ _ hgf] at hv
      rcases n3 g v hv with h1 | h1
      · exact .inl (lookup_take_ne f fs g hgf h1)
      · exact .inr h1
  · refine n4 q hq (lookup_eq_none_of_keys ?_ hg)
    simp only [List.map_map]
    congr 1; funext x; obtain ⟨a, o⟩ := x; simp only [Function.comp]; split <;> rfl

/-- A context realized before `finally` moves field `f` out of its instance `i` (its only owning
`self`, `FinBound`) is realized after, with `f` no longer owned. -/
theorem real_take {σ σ' : Store} {i : Nat} {f : String} (hc : σ'.cells = σ.cells)
    (ho : σ'.objs = σ.objs) (hσ : σ'.insts = upd σ.insts i (setFieldInst f none))
    (hp : σ'.pairs = σ.pairs) :
    ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env → FinBound Γ env i →
      Real p C σ' (Γ.setField f false) env
  | [], [], _, _ => trivial
  | (y, e) :: Γ, (y', b) :: env, ⟨hy, he, hr⟩, hfb => by
    rw [FinBound.cons_iff] at hfb
    have hI : InstsLe σ σ' := instsLe_upd (f := setFieldInst f none) (fun _ => rfl) hσ hp
    have hO : ObjsLe σ σ' := ObjsLe.of_objs ho (by rw [hc]; exact Nat.le_refl _)
      (by rw [hσ, length_upd]; exact Nat.le_refl _)
    have hrest := real_take hc ho hσ hp hr hfb.2
    simp only [Ctx.setField, List.map_cons] at hrest ⊢
    cases e with
    | selfS h o =>
      cases o with
      | none =>
        refine ⟨hy, ?_, hrest⟩
        cases b <;> simp only [EntryReal] at he ⊢
        rename_i j
        obtain ⟨inst, hd, caps, h1, h2, h3, h4, -, h5⟩ := he
        obtain ⟨inst', h1', h2', -⟩ := hI j inst h1
        refine ⟨inst', hd, caps, h1', h2'.trans h2, h3, ?_, ?_, h5⟩
        · rw [hσ, getElem?_upd, h1] at h1'
          split at h1' <;> (cases h1'; simpa using h4)
        · intro fs h; cases h
      | some fs =>
        refine ⟨hy, ?_, hrest⟩
        cases b <;> simp only [EntryReal] at he ⊢
        rename_i j
        have hj := hfb.1 h fs j rfl rfl
        subst hj
        exact selfReal_take hσ he
    | other =>
      refine ⟨hy, ?_, hrest⟩
      cases b <;> simp only [EntryReal] at he ⊢
      · obtain ⟨inst, h1, ha⟩ := he
        obtain ⟨inst', h1', -⟩ := hI _ inst h1
        refine ⟨inst', h1', ?_⟩
        rw [hσ, getElem?_upd, h1] at h1'
        split at h1' <;> (cases h1'; simpa using ha)
    | _ =>
      refine ⟨hy, entryReal_mono (fun c _ => by rw [hc]) hO hI (fun j hb => ?_) he, hrest⟩
      subst hb; simp [EntryReal] at he
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

/-- The owning `self` the context finds is bound to an instance `FinAll` speaks of. -/
theorem finAll_find_self {P : Nat → Prop} {σ : Store} {hn : String} {fs : List (String × Bool)}
    {i : Nat} : ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env → FinAll P Γ env →
      Γ.find "self" = some (.selfS hn (some fs)) → lookup env "self" = some (.selfInst i) → P i
  | [], [], _, _, h, _ => by simp [Ctx.find] at h
  | (y, e) :: Γ, (y', b) :: env, ⟨hy, he, hr⟩, hfa, h, hl => by
    subst hy
    rw [FinAll.cons_iff] at hfa
    simp only [Ctx.find] at h
    by_cases hyx : y = "self"
    · subst hyx
      simp at h; subst h
      simp [lookup] at hl; subst hl
      exact hfa.1 hn fs i rfl rfl
    · have hb : (y == "self") = false := by simpa using hyx
      simp only [hb] at h
      exact finAll_find_self hr hfa.2 h (by simpa [lookup, hyx] using hl)
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => absurd h id

/-! ## Borrow locals at an assignment (step 5a) -/

private theorem lvl_cons' (y : String) (e : Entry) (Γ : Ctx) (x : String) :
    Ctx.lvl ((y, e) :: Γ) x = if y = x then some Γ.length else Γ.lvl x := by
  unfold Ctx.lvl
  rw [List.findIdx?_cons]
  by_cases h : y = x
  · simp [h]
  · simp only [h, beq_iff_eq, ite_false, List.length_cons]
    cases Γ.findIdx? (·.1 == x) with
    | none => rfl
    | some i => simp; omega

private theorem lvl_lt {x : String} : ∀ {Γ : Ctx} {n : Nat}, Γ.lvl x = some n → n < Γ.length
  | [], _, h => by simp [Ctx.lvl] at h
  | (y, e) :: Γ, n, h => by
    rw [lvl_cons'] at h
    split at h
    · cases h; simp
    · have := lvl_lt h; simp; omega

/-- The binding `find` sees is the one at the name's level, realized by the binding `lookup`
sees there. -/
private theorem assign_find_at {σ : Store} {x : String} {e : Entry} :
    ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env → Γ.find x = some e →
      ∃ n b, Γ.lvl x = some n ∧ Γ.ent n = some e ∧ envAt env n = some b ∧
        lookup env x = some b ∧ EntryReal p C σ e b
  | [], [], _, h => by simp [Ctx.find] at h
  | (y, e') :: Γ, (y', b') :: env, ⟨hy, he, hr⟩, h => by
    subst hy
    have hl := real_length hr
    by_cases hyx : y = x
    · subst hyx
      simp only [Ctx.find, beq_self_eq_true, ite_true, Option.some.injEq] at h
      subst h
      refine ⟨Γ.length, b', by rw [lvl_cons']; simp, by rw [Ctx.ent_cons]; simp,
        by rw [envAt_cons]; simp [hl], by simp [lookup], he⟩
    · have hf : Ctx.find Γ x = some e := by simpa [Ctx.find, hyx] using h
      obtain ⟨n, b, h1, h2, h3, h4, h5⟩ := assign_find_at hr hf
      have hn : n < Γ.length := Ctx.ent_lt h2
      refine ⟨n, b, by rw [lvl_cons']; simp [hyx, h1], by rw [Ctx.ent_cons]; simp [hn, h2],
        by rw [envAt_cons]; simp [← hl, hn, h3], by rw [lookup_skip hyx]; exact h4, h5⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

/-- A context below `Δ` (`chk` only consumes) has `Δ`'s borrow locals, at their types and modes. -/
private theorem gle_find_ref : ∀ {Γ Δ : Ctx} {x : String} {r : RefE}, Ctx.GLe p Γ Δ →
    Γ.find x = some (.ref r) → ∃ r0, Δ.find x = some (.ref r0) ∧ r.ty = r0.ty ∧ r.mu = r0.mu
  | [], [], _, _, _, h => by simp [Ctx.find] at h
  | (y, a) :: Γ, (y', b) :: Δ, x, r, ⟨hxy, hab, hg⟩, h => by
    subst hxy
    simp only [Ctx.find] at h ⊢
    split at h
    · cases h
      cases b with
      | ref r0 => exact ⟨r0, by simp_all, hab.1, hab.2.1⟩
      | _ => simp only [Entry.GLe] at hab
    · obtain ⟨r0, h', ht, hm⟩ := gle_find_ref hg h
      exact ⟨r0, by simp_all, ht, hm⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => absurd h id

/-- A realized borrow local has a borrow type. -/
private theorem realW_find_ref {σ : Store} {x : String} {r : RefE}
    (hr : RealW p C σ Γ env w) (h : Γ.find x = some (.ref r)) : isRefTy r.ty = true := by
  obtain ⟨n, b, -, hn, -, -, he⟩ := assign_find_at hr.real h
  cases b <;> simp only [EntryReal] at he
  obtain ⟨u, hu⟩ := he.1
  rw [hu]; rfl

/-- `q = e` evaluates `e` above an `assign` frame: `chk`'s `.assign` arm gives the place
(`AssignOK`), and `()` goes on in the context the operand leaves, after the place takes the value's
origins (`Ctx.assignTo`): a borrow local's `setOs`, or a kill (`Ctx.written`, `Ctx.writtenField`,
`Ctx.writtenThrough`), which only kills borrows. A write through a borrow does not arise (no
borrow local is a `match &mut` binder). A value of type `!` never reaches the frame. -/
theorem eval_assign {Γk : Ctx} {o : Out} {l ln : Nat} {q : Place} {e : Expr}
    (hwf : WfState p C s) (hmo : modeObjs s.mode = [])
    (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env) (hw : w ≤ s.cells.length)
    (hnI : n ≤ s.insts.length) (hfb : FinOK Γ env n s.k)
    (hle : o.ty ≠ .never → Ctx.Le p o.ctx Γk)
    (hkty : KTy p C (s.store g) Γk env o.ty o.os o.ab w n s.k)
    (habok : AbOK p C (s.store g) o.arr Γ env w n s.k)
    (hcap : ∀ x ∈ envCaps env, x ∈ modeCaps s.mode) (hsus : SusOK (s.store g) Γ env s.k)
    (hchk : chk p C Γ (.assign ln q e) = some o)
    (hcode : CodeOK p C (s.store g) Γ env s.k (.assign ln q e))
    (hcc : Ctx.Bnd Γ) (hph : ∀ f, s.k.head? = some f → ¬ PendRef f) :
    WP (eval (.assign ln q e) env) { s with line := l } (Post p C) := by
  have hw4 : CodeIn p Γ e := by
    have := codeOK_w4 hcode (fun _ => ⟨by simp [W4.tailInW4m], fun _ => by simp [W4.finTailM]⟩)
    exact ⟨by simpa only [W4.exprInW4m] using this.1,
      this.2.1.mono (fun _ h' => by simpa [W4.finInM] using h'), by simpa [W4.argsIn] using this.2.2⟩
  simp only [eval]
  rw [wp_bind]; refine wp_push _ ?_
  rw [wp_pure]
  refine post_eval (g := g) hwf hmo rfl rfl rfl rfl rfl rfl rfl (by simp [frameInst])
    (fun _ _ _ h => nomatch h) (by simp [frameCaps]) hcap ?_ hph
  simp only [chk] at hchk
  split at hchk
  · contradiction
  rename_i oe hoe
  have hrefs : ∀ x r, oe.ctx.find x = some (.ref r) → isRefTy r.ty = true := by
    intro x r h
    obtain ⟨r0, h0, ht, -⟩ := gle_find_ref (chk_gle e hoe) h
    rw [ht]; exact realW_find_ref hreal h0
  obtain ⟨harr, T2, hk2, hT2⟩ : o.arr = oe.arr ∧ ∃ T2,
      KTy p C (s.store g) Γk env T2 [] oe.ab w n s.k ∧
      (oe.ty ≠ .never → T2 = .unit ∧ AssignOK p oe.ctx q oe.ty ∧
        Ctx.Le p (Ctx.assignTo oe.ctx q oe.os) Γk) := by
    split at hchk
    · rename_i hnv
      cases hchk
      exact ⟨rfl, .never, hkty, fun h => absurd hnv h⟩
    · have key : ∃ Γo, o = ⟨.unit, Γo, oe.arr, []⟩ ∧ AssignOK p oe.ctx q oe.ty ∧
          Ctx.Le p (Ctx.assignTo oe.ctx q oe.os) Γo := by
        cases q with
        | var x =>
          try simp only at hchk
          split at hchk
          · rename_i n r hlv hf
            split at hchk
            · contradiction
            · rename_i hc
              obtain ⟨Γr, hr, rfl⟩ := Option.map_eq_some_iff.mp hchk
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Decidable.not_not,
                Bool.not_eq_true] at hc
              obtain ⟨⟨hmu, hheld⟩, hty⟩ := hc
              refine ⟨_, rfl, .inr (.inl ⟨r, hf, hty.symm, by rw [hty]; exact hrefs x r hf, hheld,
                hmu, n, Γr, hlv, hr⟩), ?_⟩
              show Ctx.Le p (Ctx.assignTo oe.ctx (.var x) oe.os) (Γr.setOs x oe.os)
              simp only [Ctx.assignTo, hf, hlv, hr, Option.getD_some]
              exact Ctx.Le.refl _
          · rename_i n t hlv hf
            split at hchk
            · contradiction
            · rename_i hc
              obtain ⟨Γr, hr, rfl⟩ := Option.map_eq_some_iff.mp hchk
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Decidable.not_not,
                Bool.not_eq_true] at hc
              obtain ⟨rfl, hmd⟩ := hc
              refine ⟨Γr, rfl, .inl ⟨hf, hmd, n, Γr, hlv, hr⟩, ?_⟩
              show Ctx.Le p (Ctx.assignTo oe.ctx (.var x) oe.os) Γr
              simp only [Ctx.assignTo, hf, hlv, hr, Option.getD_some]
              exact Ctx.Le.refl _
          · rename_i n t hlv hf
            split at hchk
            · contradiction
            · rename_i hc
              obtain ⟨Γr, hr, rfl⟩ := Option.map_eq_some_iff.mp hchk
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Decidable.not_not,
                Bool.not_eq_true] at hc
              obtain ⟨rfl, hmd⟩ := hc
              refine ⟨Γr, rfl, .inr (.inr ⟨hf, hmd, n, Γr, hlv, hr⟩), ?_⟩
              show Ctx.Le p (Ctx.assignTo oe.ctx (.var x) oe.os) Γr
              simp only [Ctx.assignTo, hf, hlv, hr, Option.getD_some]
              exact Ctx.Le.refl _
          · contradiction
        | field _ _ => simp at hchk
        | gen _ _ => simp at hchk
        | selfField f =>
          try simp only at hchk
          split at hchk
          · rename_i n0 hn own hlv hfs
            split at hchk
            · rename_i t hft
              split at hchk
              · contradiction
              · rename_i hc
                obtain ⟨Γr, hr, rfl⟩ := Option.map_eq_some_iff.mp hchk
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Decidable.not_not,
                  Bool.not_eq_true, Bool.not_eq_false'] at hc
                obtain ⟨⟨⟨rfl, -⟩, hmd⟩, hown⟩ := hc
                refine ⟨Γr, rfl, ⟨hn, own, hfs, hft, hmd, hown, n0, Γr, hlv, hr⟩, ?_⟩
                show Ctx.Le p (Ctx.assignTo oe.ctx (.selfField f) oe.os) Γr
                simp only [Ctx.assignTo, hlv, hr, Option.getD_some]
                exact Ctx.Le.refl _
            · contradiction
          · contradiction
        | deref q' =>
          cases q' with
          | var b =>
            try simp only at hchk
            split at hchk
            · rename_i r hf
              split at hchk
              · rename_i hc
                obtain ⟨Γr, hr, rfl⟩ := Option.map_eq_some_iff.mp hchk
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
                obtain ⟨⟨⟨⟨hmu, hty⟩, hal⟩, hmd⟩, -⟩ := hc
                refine ⟨Γr, rfl, ⟨r, hf, hmu, hty, hal, hmd, Γr, hr⟩, ?_⟩
                show Ctx.Le p (Ctx.assignTo oe.ctx (.deref (.var b)) oe.os) Γr
                simp only [Ctx.assignTo, hf, hr, Option.getD_some]
                exact Ctx.Le.refl _
              · contradiction
            · contradiction
          | _ => simp at hchk
      obtain ⟨Γo, rfl, hok, hlo⟩ := key
      exact ⟨rfl, .unit, hkty, fun _ => ⟨rfl, hok, Ctx.Le.trans hlo (hle (by simp))⟩⟩
  refine ⟨Γ, oe.ctx, oe, w, n, hreal, henv, hw, hnI, hfb.cons _, hoe, fun _ => Ctx.Le.refl _, ?_,
    abOK_push (fun _ _ h => by rw [UTy]; exact h) (harr ▸ habok), .inl hw4,
    susOK_push (X := [.assign q env]) (freshWB_of (by simp)) hsus,
    hcc⟩
  rw [KTy]
  exact ⟨rfl, Γk, T2, hk2, hT2⟩

/-- Writing a value of its type into the cell of a local `Γ` owns keeps `Γ` realized: the other
bindings' cells are distinct (`EnvOK`), and nothing else is read. -/
theorem real_write {σ σ' : Store} {x : String} {c : Nat} {cell : Cell} {u : Value} {t : Ty}
    (hc' : σ'.cells[c]? = some { cell with val := some u }) (hlive : cell.live = true)
    (hoth : ∀ c', c' ≠ c → σ'.cells[c']? = σ.cells[c']?) (ho : ObjsLe σ σ')
    (hi : InstsLe σ σ') (hk : ∀ j, InstKeep p σ σ' j) (hu : VTyC p σ' u t) :
    ∀ {Γ : Ctx} {env : Env}, (cellsOf env).Pairwise (· > ·) → lookup env x = some (.cell c) →
      Γ.find x = some (.loc t true) → Real p C σ Γ env → Real p C σ' Γ env
  | [], [], _, h, _, _ => by simp [lookup] at h
  | (y, e) :: Γ, (y', b) :: env, hpw, hl, hf, ⟨hy, he, hr⟩ => by
    subst hy
    simp only [lookup, List.find?_cons] at hl
    by_cases hyx : y = x
    · subst hyx
      simp at hl; subst hl
      simp [Ctx.find] at hf; subst hf
      simp only [cellsOf, List.pairwise_cons] at hpw
      exact ⟨rfl, ⟨_, hc', hlive, by simp, fun u' hu' => by cases hu'; exact hu,
        fun _ _ _ => rfl⟩, real_mono' ho hi
        (fun c' hc'' => hoth c' (Nat.ne_of_lt (hpw.1 c' hc''))) (SelfKeep.of_keep hk) hr⟩
    · have hb : (y == x) = false := by simpa using hyx
      simp only [hb] at hl
      have hmem : c ∈ cellsOf env := lookup_cell_mem (env := env) (by simpa [lookup] using hl)
      have hpw' : (cellsOf env).Pairwise (· > ·) := by
        cases b <;> simp only [cellsOf, List.pairwise_cons] at hpw <;> first | exact hpw.2 | exact hpw
      refine ⟨rfl, entryReal_mono ?_ ho hi (fun j _ => hk j) he, real_write hc' hlive hoth ho hi hk
        hu hpw' (by simpa [lookup] using hl) (by simpa [Ctx.find, hb] using hf) hr⟩
      rintro c' rfl
      simp only [cellsOf, List.pairwise_cons] at hpw
      exact hoth c' (Nat.ne_of_gt (hpw.1 c hmem))
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => absurd h id

/-- The instance `self` names is one the environment enters. -/
private theorem entersEnv_self {σ : Store} {env : Env} {i : Nat}
    (h : lookup env "self" = some (.selfInst i)) : EntersEnv σ env i := by
  unfold lookup at h
  obtain ⟨y, hy, hy2⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr (List.mem_of_find?_eq_some hy))
  exact ⟨m, i, by simp [envInst, envAt, hm, hy2], .refl _⟩

private theorem lookup_setField_getD (f g : String) : ∀ fs : List (String × Bool),
    ((fs.map fun (x : String × Bool) => if (x.1 == f) = true then (x.1, false) else (x.1, x.2)).lookup
      g).getD true = true → (fs.lookup g).getD true = true
  | [], _ => rfl
  | (a, b) :: fs, h => by
    by_cases hga : g = a
    · subst hga
      by_cases hgf : g = f
      · subst hgf; simp at h
      · simpa [List.lookup, hgf] using h
    · have hb : (g == a) = false := by simpa using hga
      by_cases haf : a = f
      · subst haf
        simp only [List.map_cons, beq_self_eq_true, ite_true, List.lookup, hb] at h ⊢
        exact lookup_setField_getD _ g fs h
      · have hb' : (a == f) = false := by simpa using haf
        simp only [List.map_cons, hb', Bool.false_eq_true, ite_false, List.lookup, hb] at h ⊢
        exact lookup_setField_getD f g fs h

/-- `finally` moving field `f` out of `self` weakens only `self`'s entry: borrows, types and
instances stay, and a field it no longer owns is alive no more often. -/
private theorem pw_weaker_setField (Γ : Ctx) (f : String) :
    Ctx.Pw (Entry.Weaker p) Γ (Γ.setField f false) := by
  unfold Ctx.setField
  refine Ctx.Pw.of_map (fun y e => ?_) Γ
  cases e with
  | selfS h o =>
    cases o with
    | none => exact ⟨rfl, Entry.Weaker.refl _⟩
    | some fs =>
      refine ⟨rfl, ?_⟩
      dsimp only
      refine ⟨fun r h => (by cases h), fun r h => (by cases h), fun nd hnd => ?_,
        fun i => (by simp), rfl, rfl⟩
      cases nd <;> simp only [Entry.nodeOk] at hnd ⊢ <;>
        first | exact lookup_setField_getD f _ fs hnd | cases hnd
  | _ => exact ⟨rfl, Entry.Weaker.refl _⟩

/-- `self.f`: a copy field is read in place (a bitcopy struct is copied to a fresh object); a
non-copy one is moved out by `finally`, which owns it and then no longer does
(`Γ.setField f false`). The move changes only `finally`'s own instance, the activation's bound
(`FinBound`), whose `withOuter` is gone (`FinFrame`). -/
theorem eval_readSelf {Γk : Ctx} {o : Out} {l ln : Nat} {f : String}
    (hwf : WfState p C s) (hmo : modeObjs s.mode = [])
    (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env) (hw : w ≤ s.cells.length)
    (hnI : n ≤ s.insts.length) (hfb : FinOK Γ env n s.k)
    (hle : o.ty ≠ .never → Ctx.Le p o.ctx Γk)
    (hkty : KTy p C (s.store g) Γk env o.ty o.os o.ab w n s.k)
    (hchk : chk p C Γ (.read ln (.selfField f)) = some o) :
    WP (eval (.read ln (.selfField f)) env) { s with line := l } (Post p C) := by
  have hg := chk_gle (.read ln (.selfField f)) hchk
  simp only [chk] at hchk
  split at hchk
  rotate_left; · contradiction
  rename_i hn own hfs
  split at hchk
  · contradiction
  rename_i t hft
  obtain ⟨i, hl, hsr⟩ := real_find_self hreal.real hfs
  obtain ⟨inst, hd, caps, hi, hkd, hfh, hact, hown, hlink⟩ := hsr
  change s.insts[i]? = some inst at hi
  obtain ⟨hd', q, hfh', hq, hqn, hqt⟩ := fieldTy_spec hft
  rw [hfh] at hfh'; cases hfh'
  subst hqt hqn
  have hfi := hwf.scope.fields i inst hi
  rw [hkd] at hfi
  obtain ⟨n1, n2, n3, n4, -⟩ := hfi
  have hname : q.name ∈ inst.fields.map (·.1) := by
    rw [n1]; exact List.mem_map_of_mem (f := (·.name)) hq
  have hany : inst.fields.any (·.1 == q.name) = true := by
    obtain ⟨e, he, hen⟩ := List.mem_map.mp hname
    exact List.any_eq_true.mpr ⟨e, he, by simp [hen]⟩
  have hmem : hd ∈ p.handlers := by unfold findHandler at hfh; exact List.mem_of_find?_eq_some hfh
  have hnr : isRefTy q.ty = false := isRefTy_of_tyW2 ((frag_handler hwf.frag hmem).1 q hq)
  have hvT : ∀ v, FieldAt inst q.name = some v → VTy p (s.store g) v q.ty := fun v hv => by
    have := n3 q hq v hv
    rw [hwf.prog] at this
    refine vty_mono ?_ this
    exact ObjsLe.of_objs rfl (Nat.le_refl _) (Nat.le_refl _)
  simp only [eval, place, hl]
  rw [wp_bind, wp_pure]
  dsimp only
  rw [wp_bind]
  split at hchk
  · -- a copy field, read in place
    rename_i hcp
    split at hchk
    rotate_left; · contradiction
    cases hchk
    simp only [Out.ab_nil] at hle hkty
    obtain ⟨v, hv⟩ := n4 hact q hq (by rw [hwf.prog]; exact hcp)
    have hvt := hvT v hv
    have hn := vty_ne_never hvt
    by_cases hvf : ∃ o1 fs', v = .fobj o1 fs'
    · obtain ⟨o1, fs', rfl⟩ := hvf
      obtain ⟨nm, hnm⟩ : ∃ nm, q.ty = .struct nm := by revert hvt; cases q.ty <;> simp [VTy]
      rw [hnm] at hvt hle hkty
      refine wp_readField_fobj (s := { s with line := l }) hi hact hany hv (fun _ _ _ => ?_)
        fun ob hob hb => ?_
      · exact wp_copyV_fobj_post hwf hmo hvt (realW_le (hle (by simp)) hreal) henv hw hnI
          (FinOK.le (hle (by simp)) hfb) (kty_os_sub (List.nil_subset _) hkty)
          fun v s' h => by rw [wp_pure]; exact h
      · exfalso
        have hvt' := hvt
        simp only [VTy] at hvt'
        obtain ⟨ob', -, hob', hty, -⟩ := hvt'
        have hobe : ob = ob' := Option.some.inj (hob.symm.trans hob')
        subst hobe
        have hnc : copyTy p (.struct ob.ty) = false := by simpa [copyTy, ← hwf.prog] using hb
        rw [hty] at hnc
        rw [hnm, hnc] at hcp
        cases hcp
    refine wp_readField (s := { s with line := l }) hi hact hany hv (flatPs_of_vty hvt)
      (fun o fs h => hvf ⟨o, fs, h⟩) (vty_ne_box hvt) ?_ ?_ ?_ ?_
    · rintro (⟨q', rfl⟩ | ⟨q', rfl⟩ | ⟨ty', x', ps', rfl, hb⟩)
      · revert hvt; cases q.ty <;> simp [VTy]
      · revert hvt; cases q.ty <;> simp [VTy]
      · have hb' : (findEnum p ty').any (·.copy) = false := by rw [← hwf.prog]; exact hb
        obtain ⟨nm, hnm⟩ : ∃ nm, q.ty = .enum nm := by revert hvt; cases q.ty <;> simp [VTy]
        rw [hnm] at hvt hcp
        rw [copyTy_of_enum_false hvt hb'] at hcp
        cases hcp
    · intro _ _ _ _
      rw [copyRes_of_vty hvt hnr, wp_pure]
      exact post_naNote_read (post_ret_plain hwf hmo rfl rfl rfl rfl rfl rfl (realW_le (hle hn) hreal)
        henv hw hnI (FinOK.le (hle hn) hfb) (ValW.of_vty hvt hnr) (by cases v <;> simp_all [valObjs])
        hkty)
    · rintro o' ob rfl hob hb
      rw [wp_pure]
      obtain ⟨nm, hnm⟩ : ∃ nm, q.ty = .struct nm := by revert hvt; cases q.ty <;> simp [VTy]
      rw [hnm] at hvt hle hkty
      obtain ⟨ob', hob', hty⟩ := hvt
      simp only [State.store] at hob'
      have hob2 : s.objs[o']? = some ob := hob
      rw [hob2] at hob'; cases hob'
      have hag : StoreAgree (fun _ => True) (s.store g) ⟨s.cells, s.objs ++ [⟨ob.ty, false, false, none⟩],
          s.insts, g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩ :=
        storeAgree_objs_append _ _ _ _ _ _
      refine post_naNote_read_objs ?_
      refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γk, env, .struct nm, [], false, w, _,
        realW_le (hle (by simp)) (realW_mono (hag.weaken fun _ _ => trivial)
          (SelfKeep.of_insts rfl) (FldAll.of_insts rfl).ref hreal), henv, hw, hnI,
        FinOK.le (hle (by simp)) hfb,
        ValW.of_vty ⟨⟨ob.ty, false, false, none⟩, by simp [State.store], hty⟩ rfl,
        kty_mono_keep ((hag.weaken fun _ _ => trivial).e0 rfl) (InstKeep.of_insts rfl)
          (PendFz.of_same rfl rfl) (kty_os_sub (List.nil_subset _) hkty)⟩,
        objInv_fresh hwf.objects ob.ty rfl fun o => ?_,
        inv_ret (s := s) (by rfl) (by rfl) (by rfl) (Kept.of_eq rfl rfl rfl (objs_append_ty _))
          hwf.scope, hwf.frozen, hwf.noalias, hwf.acts, hwf.nabnd.same rfl (NaFw.of_eq rfl rfl rfl) rfl,
          hwf.pend.notEval rfl rfl fun _ _ h => nomatch h⟩
      simp only [heldObjs, hmo]
      simp only [modeObjs, valObjs, List.count_append, List.count_singleton, List.count_nil]
      split <;> simp_all <;> omega
    · rintro o' ob rfl hob hb
      obtain ⟨nm, hnm⟩ : ∃ nm, q.ty = .struct nm := by revert hvt; cases q.ty <;> simp [VTy]
      rw [hnm] at hvt hcp
      obtain ⟨ob', hob', hty⟩ := hvt
      have hob2 : s.objs[o']? = some ob := hob
      simp only [State.store] at hob'
      rw [hob2] at hob'; cases hob'
      have hnc : copyTy p (.struct ob.ty) = false := by simpa [copyTy, ← hwf.prog] using hb
      rw [hty] at hnc
      rw [hnc] at hcp; cases hcp
  · -- a non-copy field: `finally` moves it out
    rename_i hcp
    split at hchk
    rotate_left; · contradiction
    rename_i fs
    split at hchk
    rotate_left; · contradiction
    rename_i hlk
    cases hchk
    simp only [Out.ab_nil] at hle hkty
    obtain ⟨v, hv⟩ := (hown fs rfl).2.1 q.name hlk
    have hvt := hvT v hv
    have hn := vty_ne_never hvt
    have hin : i = n := finAll_find_self (P := (· = n)) hreal.real hfb.1 hfs hl
    subst hin
    -- the store after the move
    let σ' : Store := ⟨s.cells, s.objs, upd s.insts i (setFieldInst q.name none), g, s.conts, s.writes,
      s.acts, s.parent, s.writeVia⟩
    have hIeq : σ'.insts = upd (s.store g).insts i (setFieldInst q.name none) := rfl
    have hI : InstsLe (s.store g) σ' :=
      instsLe_upd (f := setFieldInst q.name none) (fun _ => rfl) rfl rfl
    have hag : ∀ S, StoreAgree S (s.store g) σ' := fun S => storeAgree_insts rfl rfl hI rfl
    have hO : ObjsLe (s.store Ghost.none) σ' :=
      ObjsLe.of_objs rfl (Nat.le_refl _) (by simp [σ', State.store, length_upd])
    have hFT : FieldsTy p σ' (setFieldInst q.name none inst) := by
      have hx := fieldsTy_of_fieldInv hwf.scope.fields hO hi
      rw [hwf.prog] at hx
      intro h' caps' hk' f' v' hm
      rw [setFieldInst_kind, hkd] at hk'; cases hk'
      obtain ⟨⟨n0, old0⟩, hm0, he⟩ := List.mem_map.mp hm
      by_cases hng : n0 = q.name
      · subst hng
        simp only [beq_self_eq_true, ite_true, Prod.mk.injEq] at he
        cases he.2
      · have hb : (n0 == q.name) = false := by simpa using hng
        simp only [hb, Bool.false_eq_true, ite_false, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact hx hd caps hkd n0 v' hm0
    have hagE : StoreAgreeE p (· < w) (· = i) (s.store g) σ' :=
      ⟨hag _, InstsAgreeE.upd hIeq fun inst' h1 => by
        change s.insts[i]? = some inst' at h1
        rw [hi] at h1; cases h1; exact hFT⟩
    have hpost : ∀ (s' : State), s'.prog = s.prog → s'.cells = s.cells → s'.objs = s.objs →
        s'.insts = upd s.insts i (setFieldInst q.name none) → s'.conts = s.conts → s'.k = s.k →
        s'.mode = .ret v → (∀ x, modeCaps s'.mode = [] ∨ x ∉ modeCaps s'.mode) →
        ScopeInv s' → s'.writes = s.writes → s'.frozen = s.frozen → s'.noalias = s.noalias →
        s'.acts = s.acts → s'.parent = s.parent → s'.writeVia = s.writeVia → WfState p C s' := by
      intro s' e1 e2 e3 e4 e5 e6 e7 _ hsc' e8 e9 e10 e11 e12 e13
      have hσ : s'.store g = σ' := by
        cases s'; simp only at e1 e2 e3 e4 e5 e8 e11 e12 e13; subst e2 e3 e4 e5 e8 e11 e12 e13; rfl
      have hwr0 : ∀ S : Nat → Prop, WritesOff S (s.store g) σ' := fun _ =>
        ⟨[], rfl, fun _ h => nomatch h⟩
      refine ⟨by rw [e1, hwf.prog], hwf.checked, hwf.frag, ⟨g, ?_⟩, ?_, hsc',
        by rw [e9]; exact hwf.frozen, by rw [e10]; exact hwf.noalias,
        hwf.acts.mono e11 (NaKeep.upd e4 e1 (fun _ => rfl) fun _ hx => hx),
        hwf.nabnd.same e6 (NaFw.upd e4 (fun _ => rfl) e2 e5) e11,
        hwf.pend.notEval e6 e5 fun _ _ h => by rw [e7] at h; cases h⟩
      · rw [e7, e6, hσ]
        refine ⟨Γk, env, q.ty, [], false, w, i,
          realW_le (hle hn) (RealW.mk' (real_take (σ := s.store g) (σ' := σ') rfl rfl rfl rfl
            hreal.real hfb.1) (cellRooted_pw (pw_weaker_setField Γ q.name)
              (cellRooted_mono_cells_pres (σ := s.store g) (σ' := σ') (fun _ _ => rfl) (fun _ _ => rfl)
                (hwr0 _)
                hI hreal.real hreal.ext (FldAll.of_upd hIeq fun x => ⟨rfl,
                  fieldAt_setFieldInst_none q.name x⟩).ref
                (hreal.rooted.pres.mono_excl hI (fun _ _ hl => real_inst_lt hreal.real hl)
                  fun x hx _ => PresKeep.upd_at hIeq x fun hxi => hx (by
                    subst hxi
                    obtain ⟨k, b, -, hk, hb, hlb, -⟩ := assign_find_at hreal.real hfs
                    rw [hl] at hlb; cases hlb
                    exact ⟨k, _, fs, hk, hb⟩))
                hreal.rooted))
            ((hreal.ext.mono (σ' := σ') (hag fun _ => True).objs hI (fun _ _ => rfl)
              (fun _ _ => rfl) (hops_grow_of (hag fun _ => True).objs) (hwr0 _)).pw
              (pw_weaker_setField Γ q.name))),
          henv, by rw [e2]; exact hw,
          by rw [e4, length_upd]; exact hnI,
          FinOK.le (hle hn) ((FinOK.gle hg).2 hfb),
          ValW.of_vty (vty_mono (hag fun _ => True).objs hvt) hnr,
          kty_mono hagE (PresKeep.upd_at hIeq) (fun j hj => by subst hj; exact Nat.le_refl _)
            (PendFz.of_same rfl rfl) hkty
            (fun j hj => .inl (by subst hj; exact entersEnv_self hl))⟩
      · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, by simpa [e3] using h1, h2⟩
        have h1 := count_instObjs_upd o s.insts i (setFieldInst q.name none) inst hi
        have h2 := count_fieldObjs_take o q.name inst (by rw [n1]; exact n2) hname
        rw [hv] at h2
        simp only [heldObjs, e7, e2, e4, e5, e6, modeObjs, optObjs, List.count_append] at h1 h2 ⊢
        omega
    have hsc1 := inv_setField (s := s) (g := q.name) (ov := none) hwf.scope
      (fun inst' h' caps' h1 h2 q' hq' hqg => by
        refine ⟨fun v' hv' => (nomatch hv'), fun _ => ?_⟩
        change s.insts[i]? = some inst' at h1
        rw [hi] at h1; cases h1; rw [hkd] at h2; cases h2
        obtain rfl : q' = q := eq_of_nodup_map n2 hq' hq hqg
        rw [hwf.prog]; simpa using hcp)
      (fun _ => finAll_find_self (P := fun j => ∃ v, Frame.finally j v ∈ s.k) hreal.real hfb.2 hfs hl)
      (fun _ inst' h' caps' h1 h2 => by
        change s.insts[i]? = some inst' at h1
        rw [hi] at h1; cases h1; rw [hkd] at h2; cases h2
        have := hlink rfl
        intro h0; rw [h0] at this; cases this)
    -- `finally` moves a non-copy field, which no live activation's referent is (`FrozenField`)
    have hwm : ∀ h caps, inst.kind = .user h caps → q.name ∈ h.mutFields ∨
        ∃ q' ∈ h.fields, q'.name = q.name ∧ copyTy s.prog q'.ty = false := fun h caps hk => by
      rw [hkd] at hk; cases hk
      exact .inr ⟨q, hq, rfl, by rw [hwf.prog]; simpa using hcp⟩
    by_cases hvf : ∃ o1 fs', v = .fobj o1 fs'
    · obtain ⟨o1, fs', rfl⟩ := hvf
      refine wp_readField_fobj (s := { s with line := l }) hi hact hany hv (fun ob hob hb => ?_)
        fun _ _ _ => ?_
      · exfalso
        obtain ⟨nm, hnm⟩ : ∃ nm, q.ty = .struct nm := by revert hvt; cases q.ty <;> simp [VTy]
        rw [hnm] at hvt hcp
        have hvt' := hvt
        simp only [VTy] at hvt'
        obtain ⟨ob', -, hob', hty, -⟩ := hvt'
        have hobe : ob = ob' := Option.some.inj (hob.symm.trans hob')
        subst hobe
        have hc : copyTy p (.struct ob.ty) = true := by simpa [copyTy, ← hwf.prog] using hb
        rw [hty] at hc; rw [hc] at hcp; exact hcp rfl
      · rw [wp_pure, naOK_write (s := { s with line := l }) (naOK_meets_field hwf.acts hi hact hwm)]
        exact hpost _ rfl rfl rfl rfl rfl rfl rfl (fun _ => .inl rfl)
          (inv_ret (s := { s with insts := upd s.insts i (setFieldInst q.name none) })
            (v := .fobj o1 fs') rfl rfl rfl (Kept.of_eq rfl rfl) hsc1) rfl rfl rfl rfl rfl rfl
    refine wp_readField (s := { s with line := l }) hi hact hany hv (flatPs_of_vty hvt)
      (fun o fs h => hvf ⟨o, fs, h⟩) (vty_ne_box hvt) ?_ ?_ ?_ ?_
    · intro _
      rw [wp_pure, naOK_write (s := { s with line := l }) (naOK_meets_field hwf.acts hi hact hwm)]
      exact hpost _ rfl rfl rfl rfl rfl rfl rfl (fun _ => .inl rfl)
        (inv_ret (s := { s with insts := upd s.insts i (setFieldInst q.name none) }) (v := v)
          rfl rfl rfl (Kept.of_eq rfl rfl) hsc1) rfl rfl rfl rfl rfl rfl
    · intro hvo hvc hvq he
      exfalso
      have := copyTy_of_plain hvt hnr hvo (fun o fs h => hvf ⟨o, fs, h⟩)
        fun ty x ps h => by rw [← hwf.prog]; exact he ty x ps h
      rw [this] at hcp; exact hcp rfl
    · rintro o' ob rfl hob hb
      exfalso
      obtain ⟨nm, hnm⟩ : ∃ nm, q.ty = .struct nm := by revert hvt; cases q.ty <;> simp [VTy]
      rw [hnm] at hvt hcp
      obtain ⟨ob', hob', hty⟩ := hvt
      have hob2 : s.objs[o']? = some ob := hob
      simp only [State.store] at hob'
      rw [hob2] at hob'; cases hob'
      have hc : copyTy p (.struct ob.ty) = true := by simpa [copyTy, ← hwf.prog] using hb
      rw [hty] at hc; rw [hc] at hcp; exact hcp rfl
    · intro _ _ _ _ _
      rw [wp_pure, naOK_write (s := { s with line := l }) (naOK_meets_field hwf.acts hi hact hwm)]
      exact hpost _ rfl rfl rfl rfl rfl rfl rfl (fun _ => .inl rfl)
        (inv_ret (s := { s with insts := upd s.insts i (setFieldInst q.name none) }) (v := v)
          rfl rfl rfl (Kept.of_eq rfl rfl) hsc1) rfl rfl rfl rfl rfl rfl

/-! ### Writing a local's cell (step 5a) -/

/-- Places equal structurally have the same root. -/
theorem asg_root_of_eqb {a : Loc} : ∀ {b : Loc}, a.eqb b = true → a.root = b.root := by
  induction a with
  | cell c => intro b h; cases b <;> simp_all [Loc.eqb, Loc.root]
  | field i f => intro b h; cases b <;> simp_all [Loc.eqb, Loc.root]
  | obj o => intro b h; cases b <;> simp_all [Loc.eqb, Loc.root]
  | box o => intro b h; cases b <;> simp_all [Loc.eqb, Loc.root]
  | payload a x j ih =>
    intro b h
    cases b with
    | payload b y k =>
      simp only [Loc.eqb, Bool.and_eq_true] at h
      simp only [Loc.root]; exact ih h.1.1
    | _ => simp [Loc.eqb] at h
  | member a f ih =>
    intro b h
    cases b with
    | member b g =>
      simp only [Loc.eqb, Bool.and_eq_true] at h
      simp only [Loc.root]; exact ih h.1
    | _ => simp [Loc.eqb] at h

/-- A place lying in another has its root. -/
theorem asg_root_of_within {b : Loc} {a : Loc} (h : a.within b = true) : a.root = b.root := by
  induction a with
  | payload a x j ih =>
    unfold Loc.within at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact asg_root_of_eqb h
    · simp only [Loc.root]; exact ih h
  | member a f ih =>
    unfold Loc.within at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact asg_root_of_eqb h
    · simp only [Loc.root]; exact ih h
  | _ =>
    unfold Loc.within at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact asg_root_of_eqb h
    · simp at h

/-- What a place holds is read from its root: a store change that keeps the root's cell and the
instances keeps it. -/
theorem asg_locHolds_back {σ σ' : Store} (hi : σ'.insts = σ.insts) :
    ∀ {l : Loc} {v : Value}, (∀ c, l.root = .cell c → σ'.cells[c]? = σ.cells[c]?) →
      LocHolds σ' l v → LocHolds σ l v
  | .cell c, _, hc, h => by simp only [LocHolds] at h ⊢; rw [← hc c rfl]; exact h
  | .field i f, _, _, h => by simp only [LocHolds] at h ⊢; rw [← hi]; exact h
  | .payload b x j, _, hc, h => by
    obtain ⟨ty, ps, h1, h2⟩ := h
    exact ⟨ty, ps, asg_locHolds_back hi hc h1, h2⟩
  | .member b _, _, hc, h => by
    obtain ⟨o, fs, j, h1, h2⟩ := h
    exact ⟨o, fs, j, asg_locHolds_back hi (l := b) hc h1, h2⟩
  | .obj _, _, _, h => h.elim
  | .box _, _, _, h => h.elim

/-- Writes logged past `σ` rooted away from `l` keep `l` calm since any stamp it was calm since. -/
theorem asg_calm_write {σ σ' : Store} {ws : List Loc} {e : Nat} {l : Loc}
    (hwr : σ'.writes = ws ++ σ.writes) (hws : ∀ x ∈ ws, x.root ≠ l.root)
    (h : Calm σ.writes e l) : Calm σ'.writes e l := by
  intro x hx
  unfold writesAfter at hx
  rw [hwr, List.length_append, List.take_append] at hx
  rcases List.mem_append.mp hx with hx | hx
  · have hxr := hws x (List.mem_of_mem_take hx)
    exact ⟨Bool.eq_false_iff.mpr fun h' => hxr (asg_root_of_within h').symm,
      Bool.eq_false_iff.mpr fun h' => hxr (asg_root_of_within h')⟩
  · have he : ws.length + σ.writes.length - e - ws.length = σ.writes.length - e := by omega
    rw [he] at hx
    exact h x hx

/-- A store change that keeps the instances and logs only places rooted in a cell keeps
`ShCalm`: a borrow of handler state is rooted at a field, which no logged write meets. -/
theorem ShKeep.of_cells {σ σ' : Store} {c : Nat} {ws : List Loc} {v : Value}
    (hi : σ'.insts = σ.insts) (hwr : σ'.writes = ws ++ σ.writes)
    (hws : ∀ x ∈ ws, x.root = .cell c) : ShKeep σ σ' v :=
  .of_calm (fun _ inst h => ⟨inst, by rw [hi]; exact h, rfl⟩) fun _ _ _ _ hr _ hc =>
    asg_calm_write hwr (fun x hx h' => by rw [hws x hx, hr] at h'; cases h') hc

/-- A shared borrow calm since its epoch stays so across a store change that logs only places
rooted in cell `c`, keeps every other cell and the instances, when its referent is not rooted in
`c`. -/
theorem asg_frozenOK_write {σ σ' : Store} {c : Nat} {ws : List Loc} {v : Value}
    (hwr : σ'.writes = ws ++ σ.writes) (hws : ∀ x ∈ ws, x.root = .cell c)
    (hoth : ∀ c', c' ≠ c → σ'.cells[c']? = σ.cells[c']?) (hins : σ'.insts = σ.insts)
    (hroot : ∀ l ep, v = .ref l ep false → (∀ i f, l.root ≠ .field i f) → l.root ≠ .cell c)
    (h : FrozenOK σ v) : FrozenOK σ' v := by
  refine ⟨h.1, fun l ep hv hne hr => ?_, fun l ep i f hv hlr hp hx he => ?_⟩
  · have hrc := hroot l ep hv hr
    obtain ⟨hcalm, hnw⟩ := h.2.1 l ep hv hne hr
    refine ⟨asg_calm_write hwr (fun x hx h' => hrc (h'.symm.trans (hws x hx))) hcalm,
      fun v' hh => hnw v' (asg_locHolds_back hins (fun c' hc' => hoth c' ?_) hh)⟩
    rintro rfl; exact hrc hc'
  · have hx' : Excl σ i := by
      obtain ⟨a, b, d, h1, h2, h3⟩ := hx; exact ⟨a, b, d, hins ▸ h1, h2, h3⟩
    refine asg_calm_write hwr (fun x hx h' => ?_) (h.2.2 l ep i f hv hlr hp hx' (hins ▸ he))
    rw [hws x hx, hlr] at h'; cases h'

/-- Distinct levels of an environment bind distinct cells (`EnvOK`). -/
private theorem envAt_cell_inj {c : Nat} : ∀ {env : Env} {n m : Nat},
    (cellsOf env).Pairwise (· > ·) → envAt env n = some (.cell c) → envAt env m = some (.cell c) →
      n = m
  | [], _, _, _, h, _ => by simp [envAt] at h
  | (y, b) :: env, n, m, hpw, hn, hm => by
    rw [envAt_cons] at hn hm
    have hpw' : (cellsOf env).Pairwise (· > ·) := by
      cases b <;> simp only [cellsOf, List.pairwise_cons] at hpw <;> first | exact hpw.2 | exact hpw
    have hhd : ∀ k, envAt env k = some (.cell c) → b = .cell c → False := by
      intro k hk hb
      subst hb
      simp only [cellsOf, List.pairwise_cons] at hpw
      exact Nat.lt_irrefl c (hpw.1 c (envAt_cell_mem hk))
    split at hn <;> split at hm
    all_goals (try split at hn) <;> (try split at hm)
    all_goals (try simp only [reduceCtorEq, Option.some.injEq] at hn hm)
    all_goals first
      | exact envAt_cell_inj hpw' hn hm
      | omega
      | exact (hhd n hn hm).elim
      | exact (hhd m hm hn).elim

/-- `killSharedIn` only weakens borrow locals' origins (`Ctx.GLe`). -/
theorem asg_gle_killShared (Δ : Ctx) (bad : Node → Bool) :
    ∀ {Γ Γ' : Ctx}, Ctx.killSharedIn Δ bad Γ = some Γ' → Ctx.GLe p Γ' Γ
  | [], Γ', h => by simp only [Ctx.killSharedIn, Option.some.injEq] at h; subst h; trivial
  | (y, e) :: Γ, Γ', h => by
    cases e with
    | ref r =>
      simp only [Ctx.killSharedIn] at h
      split at h
      · split at h
        · contradiction
        · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨rfl, ⟨rfl, rfl, rfl⟩, asg_gle_killShared Δ bad hR⟩
      · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨rfl, Entry.GLe.refl _, asg_gle_killShared Δ bad hR⟩
    | _ =>
      simp only [Ctx.killSharedIn] at h
      obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, Entry.GLe.refl _, asg_gle_killShared Δ bad hR⟩

/-- `killSharedIn` turns borrow locals dead, nothing else. -/
theorem asg_killShared_le (Δ : Ctx) (bad : Node → Bool) :
    ∀ {Γ Γ' : Ctx}, Ctx.killSharedIn Δ bad Γ = some Γ' → Ctx.Pw Entry.KillLe Γ Γ'
  | [], Γ', h => by simp only [Ctx.killSharedIn, Option.some.injEq] at h; subst h; trivial
  | (y, e) :: Γ, Γ', h => by
    cases e with
    | ref r =>
      simp only [Ctx.killSharedIn] at h
      split at h
      · split at h
        · contradiction
        · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨rfl, .inr ⟨r, rfl, rfl⟩, asg_killShared_le Δ bad hR⟩
      · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨rfl, .inl rfl, asg_killShared_le Δ bad hR⟩
    | _ =>
      simp only [Ctx.killSharedIn] at h
      obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, .inl rfl, asg_killShared_le Δ bad hR⟩

/-- What survives `killSharedIn` alive: a `match &mut` binder, or a borrow local reaching no bad
node; every other entry stays. -/
def asgSharedRel (Δ : Ctx) (bad : Node → Bool) (a b : Entry) : Prop :=
  (∀ r, b = .ref r → Node.stale ∉ r.os → a = .ref r ∧ (r.mu = false → (Δ.reach r.os).any bad = false)) ∧
  (∀ e, (∀ r, b ≠ .ref r) → b = e → a = e)

theorem asg_killShared_rel (Δ : Ctx) (bad : Node → Bool) :
    ∀ {Γ Γ' : Ctx}, Ctx.killSharedIn Δ bad Γ = some Γ' → Ctx.Pw (asgSharedRel Δ bad) Γ Γ'
  | [], Γ', h => by simp only [Ctx.killSharedIn, Option.some.injEq] at h; subst h; trivial
  | (y, e) :: Γ, Γ', h => by
    cases e with
    | ref r =>
      simp only [Ctx.killSharedIn] at h
      split at h
      · split at h
        · contradiction
        · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
          refine ⟨rfl, ⟨fun r' hr' hs => ?_, fun e hb _ => absurd rfl (hb r.kill)⟩,
            asg_killShared_rel Δ bad hR⟩
          cases hr'; exact absurd (by simp [RefE.kill]) hs
      · next hc =>
        obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
        refine ⟨rfl, ⟨fun r' hr' _ => ?_, fun e hb _ => absurd rfl (hb r)⟩,
          asg_killShared_rel Δ bad hR⟩
        cases hr'
        exact ⟨rfl, fun hm => by simpa [hm] using hc⟩
    | _ =>
      simp only [Ctx.killSharedIn] at h
      obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, ⟨fun r h => (by cases h), fun _ _ h => h⟩, asg_killShared_rel Δ bad hR⟩

/-- The context `killSharedIn` leaves is realized where the one it started from is. -/
theorem asg_realW_killShared {σ : Store} {Γ Γ' : Ctx} {env : Env} {w : Nat} {bad : Node → Bool}
    (hk : Ctx.killSharedIn Γ bad Γ = some Γ') (hr : RealW p C σ Γ env w) :
    RealW p C σ Γ' env w :=
  RealW.pw ((asg_killShared_le Γ bad hk).mono fun _ _ h => h.weaker)
    (real_pw (fun _ _ _ h he => h.real he) (asg_killShared_le Γ bad hk) hr.real) hr

/-- A live borrow whose origins do not name local `m` (bound to cell `c`, at or above the
watermark) is not rooted in `c`: its root is another local's, handler state's, or a parameter's
referent's below the watermark. -/
theorem asg_root_ne {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} {v : Value} {t : Ty}
    {os : List Node} {m c : Nat} (hpw : (cellsOf env).Pairwise (· > ·)) (hwc : w ≤ c)
    (hm : envAt env m = some (.cell c)) (hx : ValExt p σ w Γ env v t os)
    (ht : ∀ l ep wr, v = .ref l ep wr → ∃ u, t = .ref u) (hl : OsLive Γ.length os)
    (hn : Node.loc m ∉ os) :
    ∀ l ep wr, v = .ref l ep wr → (∀ i f, l.root ≠ .field i f) → l.root ≠ .cell c := by
  intro l ep wr hv hr hrc
  obtain ⟨u, hu⟩ := ht l ep wr hv
  rcases hx l ep u hv hu hl with
    (⟨m', c', hm', hce, rfl, -⟩ | ⟨_, i, _, _, f, -, -, rfl, -⟩ | ⟨_, j, f, -, -, rfl, -⟩ |
      ⟨m', c', x, j, en, ⟨hm', -⟩, hce, rfl, -⟩ | ⟨_, i, _, _, f, x, j, _, -, -, rfl, -⟩) |
      ⟨-, hext⟩ | ⟨⟨-, -, ⟨c', x, j, rfl⟩, -⟩, hlt, -⟩
  · simp only [Loc.root, Loc.cell.injEq] at hrc; subst hrc
    exact hn (envAt_cell_inj hpw hce hm ▸ hm')
  · exact hr i f rfl
  · exact hr j f rfl
  · simp only [Loc.root, Loc.cell.injEq] at hrc; subst hrc
    exact hn (envAt_cell_inj hpw hce hm ▸ hm')
  · exact hr i f rfl
  · subst hu hv
    obtain ⟨c', hl', hc', -⟩ := extR_loc hext
    rw [Loc.root_of_cases hl'] at hrc
    cases hrc; omega
  · simp only [Loc.root, Loc.cell.injEq] at hrc; subst hrc
    have := hlt _ x j rfl; omega

/-- A kill keeps a borrow local, dead or alive. -/
theorem asg_killIn_find_ref {Δ : Ctx} {bad : Node → Bool} {x : String} {r : RefE} :
    ∀ {Γ Γ' : Ctx}, Ctx.killIn Δ bad Γ = some Γ' → Γ.find x = some (.ref r) →
      Γ'.find x = some (.ref r) ∨ Γ'.find x = some (.ref r.kill)
  | [], Γ', _, hf => by simp [Ctx.find] at hf
  | (y, a) :: Γ, Γ', h, hf => by
    simp only [Ctx.find] at hf
    by_cases hy : (y == x) = true
    · rw [ite_eq_left hy] at hf; cases hf
      simp only [Ctx.killIn] at h
      split at h
      · split at h
        · contradiction
        · obtain ⟨R, -, rfl⟩ := Option.map_eq_some_iff.mp h
          right; simp [Ctx.find, hy]
      · obtain ⟨R, -, rfl⟩ := Option.map_eq_some_iff.mp h
        left; simp [Ctx.find, hy]
    · rw [ite_eq_right hy] at hf
      have key : ∃ a' R, Ctx.killIn Δ bad Γ = some R ∧ Γ' = (y, a') :: R := by
        cases a with
        | ref r0 =>
          simp only [Ctx.killIn] at h
          split at h
          · split at h
            · contradiction
            · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨_, R, hR, rfl⟩
          · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨_, R, hR, rfl⟩
        | _ =>
          simp only [Ctx.killIn] at h
          obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨_, R, hR, rfl⟩
      obtain ⟨a', R, hR, rfl⟩ := key
      simp only [Ctx.find, ite_eq_right hy]
      exact asg_killIn_find_ref hR hf

theorem asg_ty_ne_ref (u : Ty) : Ty.ref u ≠ u := fun h => by
  have := congrArg sizeOf h
  simp only [Ty.ref.sizeOf_spec] at this
  omega

/-- A borrow of type `&u` rooted in `Γ` is not rooted in the cell of a local of type `&u`: the
cell of a local it borrows holds a `u`, a payload's local an enum. -/
theorem asg_root_ne_ty {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} {v : Value} {u : Ty}
    {os : List Node} {m c : Nat} (hpw : (cellsOf env).Pairwise (· > ·)) (hwc : w ≤ c)
    (hm : envAt env m = some (.cell c)) (hty : Ctx.entTy Γ m = some (.ref u))
    (hx : ValExt p σ w Γ env v (.ref u) os) (hl : OsLive Γ.length os) :
    ∀ l ep wr, v = .ref l ep wr → (∀ i f, l.root ≠ .field i f) → l.root ≠ .cell c := by
  intro l ep wr hv hr hrc
  rcases hx l ep u hv rfl hl with
    (⟨m', c', -, hce, rfl, hty', -⟩ | ⟨_, i, _, _, f, -, -, rfl, -⟩ | ⟨_, j, f, -, -, rfl, -⟩ |
      ⟨m', c', x, j, en, -, hce, rfl, hty', -⟩ | ⟨_, i, _, _, f, x, j, _, -, -, rfl, -⟩) |
      ⟨-, hext⟩ | ⟨⟨-, -, ⟨c', x, j, rfl⟩, -⟩, hlt, -⟩
  · simp only [Loc.root, Loc.cell.injEq] at hrc; subst hrc
    obtain rfl := envAt_cell_inj hpw hce hm
    rw [hty] at hty'; exact asg_ty_ne_ref u (Option.some.inj hty')
  · exact hr i f rfl
  · exact hr j f rfl
  · simp only [Loc.root, Loc.cell.injEq] at hrc; subst hrc
    obtain rfl := envAt_cell_inj hpw hce hm
    rw [hty] at hty'; cases hty'
  · exact hr i f rfl
  · subst hv
    obtain ⟨c', hl', hc', -⟩ := extR_loc hext
    rw [Loc.root_of_cases hl'] at hrc
    cases hrc; omega
  · simp only [Loc.root, Loc.cell.injEq] at hrc; subst hrc
    have := hlt _ x j rfl; omega

private theorem enters_of_insts_eq {σ σ' : Store} (hins : σ'.insts = σ.insts) {i j : Nat}
    (h : Enters σ' i j) : Enters σ i j := by
  induction h with
  | refl i => exact .refl i
  | cap hi hk hc hlt _ ih => exact .cap (by rw [← hins]; exact hi) hk hc hlt ih

/-- A level's state root reads only the instances and the context's entries at levels bound to
an instance. -/
private theorem stRoot_congr {σ σ' : Store} {Γ Γ' : Ctx} {env : Env} {l j : Nat}
    (hins : σ'.insts = σ.insts) (hinst : ∀ m i, envInst env m = some i → Γ'.ent m = Γ.ent m)
    (h : StRoot σ Γ env l j) : StRoot σ' Γ' env l j := by
  obtain ⟨i, h1, h2⟩ := h
  refine ⟨i, h1, h2.imp id fun ⟨a, b⟩ => ⟨?_, enters_of_insts_eq hins.symm b⟩⟩
  unfold Ctx.param at a ⊢; rw [hinst l i h1]; exact a

/-- Rooting by a local or a `self` reads only the context's locals' types and the entries at
levels bound to an instance. -/
private theorem locRooted_congr {σ : Store} {Γ Γ' : Ctx} {env : Env} {l : Loc} {u : Ty}
    {os : List Node} (hty : ∀ n, Ctx.entTy Γ' n = Ctx.entTy Γ n)
    (hinst : ∀ m i, envInst env m = some i → Γ'.ent m = Γ.ent m)
    (hmu : ∀ m r', Γ'.ent m = some (.ref r') → ∃ r, Γ.ent m = some (.ref r) ∧ r.mu = r'.mu)
    (h : LocRooted p σ Γ env l u os) : LocRooted p σ Γ' env l u os := by
  rcases h with ⟨m, c, hm, h1, h2, h3, h4, h5⟩ | ⟨m, i, hn, own, f, hm, h1, h2, h3, h4, h5⟩ |
    ⟨m, j, f, hm, hs, h2, h3, h4⟩ | ⟨m, c, x, j, en, hm, h1, h2, h3, h4⟩ |
    ⟨m, i, hn, own, f, x, j, en, hm, h1, h2, h3, h4⟩
  · refine .inl ⟨m, c, hm, h1, h2, by rw [hty]; exact h3, h4, fun r' hr' => ?_⟩
    obtain ⟨r, hr, he⟩ := hmu m r' hr'
    rw [← he]; exact h5 r hr
  · exact .inr (.inl ⟨m, i, hn, own, f, hm, h1, h2,
      by rw [hinst m i (by simp [envInst, h1])]; exact h3, h4, h5⟩)
  · exact .inr (.inr (.inl ⟨m, j, f, hm, stRoot_congr rfl hinst hs, h2, h3, h4⟩))
  · exact .inr (.inr (.inr (.inl ⟨m, c, x, j, en, hm, h1, h2, by rw [hty]; exact h3, h4⟩)))
  · exact .inr (.inr (.inr (.inr ⟨m, i, hn, own, f, x, j, en, hm, h1, h2,
      by rw [hinst m i (by simp [envInst, h1])]; exact h3, h4⟩)))

/-- Rooting reads only the context's length, its locals' types and the entries at levels bound
to an instance. -/
private theorem valRooted_congr {σ : Store} {Γ Γ' : Ctx} {env : Env} {v : Value} {t : Ty}
    {os : List Node} (hlen : Γ'.length = Γ.length) (hty : ∀ n, Ctx.entTy Γ' n = Ctx.entTy Γ n)
    (hinst : ∀ m i, envInst env m = some i → Γ'.ent m = Γ.ent m)
    (hmu : ∀ m r', Γ'.ent m = some (.ref r') → ∃ r, Γ.ent m = some (.ref r) ∧ r.mu = r'.mu)
    (h : ValRooted p σ Γ env v t os) : ValRooted p σ Γ' env v t os := by
  intro l ep u wr hvl ht hl
  exact (h l ep u hvl ht (by rw [← hlen]; exact hl)).imp (locRooted_congr hty hinst hmu) id

/-- So does `ValExt`. -/
private theorem valExt_congr {σ : Store} {w : Nat} {Γ Γ' : Ctx} {env : Env} {v : Value} {t : Ty}
    {os : List Node} (hlen : Γ'.length = Γ.length) (hty : ∀ n, Ctx.entTy Γ' n = Ctx.entTy Γ n)
    (hinst : ∀ m i, envInst env m = some i → Γ'.ent m = Γ.ent m)
    (hmu : ∀ m r', Γ'.ent m = some (.ref r') → ∃ r, Γ.ent m = some (.ref r) ∧ r.mu = r'.mu)
    (h : ValExt p σ w Γ env v t os) : ValExt p σ w Γ' env v t os := by
  intro l ep u wr hvl ht hl
  exact (h l ep u hvl ht (by rw [← hlen]; exact hl)).imp (locRooted_congr hty hinst hmu) id

/-- What `setOs` does to an entry: a borrow takes the new origins. -/
private def refOs (os : List Node) : Entry → Entry
  | .ref r => .ref { r with os := os }
  | e => e

private theorem setOs_ent {x : String} {os : List Node} {nx : Nat} :
    ∀ {Γ : Ctx}, Γ.lvl x = some nx → ∀ n,
      (Γ.setOs x os).ent n = if n = nx then (Γ.ent n).map (refOs os) else Γ.ent n
  | [], h, _ => by simp [Ctx.lvl] at h
  | (y, e) :: Γ, h, n => by
    rw [lvl_cons'] at h
    have hlen := Ctx.GLe.length (Ctx.GLe.setOs (p := default) x os Γ)
    by_cases hyx : y = x
    · subst hyx
      simp only [ite_true, Option.some.injEq] at h
      subst h
      simp only [Ctx.setOs, beq_self_eq_true, ite_true]
      rw [Ctx.ent_cons, Ctx.ent_cons]
      by_cases h1 : n < Γ.length
      · simp [h1, Nat.ne_of_lt h1]
      · by_cases h2 : n = Γ.length
        · subst h2; simp only [h1, ite_false, ite_true, Option.map_some]
          cases e <;> rfl
        · simp [h1, h2]
    · simp only [hyx, ite_false] at h
      have hb : (y == x) = false := by simpa using hyx
      have hlt := lvl_lt h
      simp only [Ctx.setOs, hb, Bool.false_eq_true, ite_false]
      rw [Ctx.ent_cons, Ctx.ent_cons, hlen, setOs_ent h n]
      by_cases h1 : n < Γ.length
      · simp [h1]
      · have h3 : n ≠ nx := by omega
        simp [h1, h3]

/-- What `reown` does to the entries: the local at `x`'s level is owned again. -/
private theorem reown_ent {x : String} {nx : Nat} :
    ∀ {Γ : Ctx}, Γ.lvl x = some nx → ∀ n,
      (Γ.reown x).ent n = if n = nx then (Γ.ent n).map Entry.reown else Γ.ent n
  | [], h, _ => by simp [Ctx.lvl] at h
  | (y, e) :: Γ, h, n => by
    rw [lvl_cons'] at h
    have hlen := Ctx.reown_length x Γ
    by_cases hyx : y = x
    · subst hyx
      simp only [ite_true, Option.some.injEq] at h
      subst h
      simp only [Ctx.reown, beq_self_eq_true, ite_true]
      rw [Ctx.ent_cons, Ctx.ent_cons]
      by_cases h1 : n < Γ.length
      · simp [h1, Nat.ne_of_lt h1]
      · by_cases h2 : n = Γ.length
        · subst h2; simp only [h1, ite_false, ite_true, Option.map_some]
        · simp [h1, h2]
    · simp only [hyx, ite_false] at h
      have hb : (y == x) = false := by simpa using hyx
      have hlt := lvl_lt h
      simp only [Ctx.reown, hb, Bool.false_eq_true, ite_false]
      rw [Ctx.ent_cons, Ctx.ent_cons, hlen, reown_ent h n]
      by_cases h1 : n < Γ.length
      · simp [h1]
      · have h3 : n ≠ nx := by omega
        simp [h1, h3]

/-- A store with the same instances and pairs, and a context that keeps the entries at levels
bound to an instance, keep what the capabilities reach, the results they know and which levels
are capabilities' instances. -/
private theorem cellRooted_insts {σ σ' : Store} {Γ Γ' : Ctx} {env : Env}
    (hins : σ'.insts = σ.insts) (hpairs : σ'.pairs = σ.pairs)
    (hinst : ∀ m i, envInst env m = some i → Γ'.ent m = Γ.ent m) (h : CellRooted p σ Γ env) :
    InstReach σ' Γ' env ∧ InstRes σ' Γ' env ∧ CapsInst p Γ' env := by
  refine ⟨fun n ie ls i he hr hn j hj => ?_, fun n ie i he hn => ?_, fun hs n c hc => ?_⟩
  · rw [hinst n i hn] at he
    exact (h.reach n ie ls i he hr hn j (enters_of_insts_eq hins hj)).imp_right
      fun ⟨l, hl, hlt, hs⟩ => ⟨l, hl, hlt, stRoot_congr hins hinst hs⟩
  · rw [hinst n i hn] at he
    obtain ⟨h1, h2⟩ := h.res n ie i he hn
    exact ⟨h1, fun rs hrs => by rw [hpairs]; exact h2 rs hrs⟩
  · rw [hinst n c (by simp [envInst, hc])]
    exact h.capI hs n c hc

/-- The entry cover depends on the store only through its instances, and on the context only
through its keys. -/
private theorem cover_insts {σ σ' : Store} {Γ Γ' : Ctx} {env : Env}
    (hins : σ'.insts = σ.insts) (hkey : ∀ n, Γ'.keyAt n = Γ.keyAt n) (h : Cover p σ Γ env) :
    Cover p σ' Γ' env := by
  refine Cover.of_key hkey ⟨h.1, fun hor m j l c f u hs hfo hx hl hen => h.2 hor m j l c f u ?_ ?_ ?_
    hl (enters_of_insts_eq hins hen)⟩
  · obtain ⟨i, h1, h2⟩ := hs
    exact ⟨i, h1, h2.imp_right fun ⟨hp, he⟩ => ⟨hp, enters_of_insts_eq hins he⟩⟩
  · unfold FieldOf at hfo ⊢; rw [hins] at hfo; exact hfo
  · unfold Excl at hx ⊢; rw [hins] at hx; exact hx

/-- A write into cell `c` keeps the variant of a payload borrow not into `c`. -/
private theorem varOK_write {σ σ' : Store} {c : Nat} {v : Value}
    (hoth : ∀ c', c' ≠ c → σ'.cells[c']? = σ.cells[c']?)
    (hnp : ∀ x j ep wr, v ≠ .ref (.payload (.cell c) x j) ep wr) (h : VarOK σ v) : VarOK σ' v :=
  VarOK.of_cells (fun c1 x j ep wr e => hoth c1 fun h' => by subst h'; exact hnp x j ep wr e) h

/-- Writing `u` into the cell `c` of the local at level `nx` keeps every borrow local rooted:
the other locals' cells are untouched (`EnvOK`), the written one is rooted by `hx`, and a cell
of a copy type still holds a value. The context may change at `nx` (`setOs`), keeping types,
lengths and which entries are borrows. -/
private theorem cellRooted_write {σ σ' : Store} {Γ Γ' : Ctx} {env : Env} {c nx : Nat}
    {cell : Cell} {u : Value} (hc' : σ'.cells[c]? = some { cell with val := some u })
    (hoth : ∀ c', c' ≠ c → σ'.cells[c']? = σ.cells[c']?)
    (hpw : (cellsOf env).Pairwise (· > ·)) (hnx : envAt env nx = some (.cell c))
    (hlen : Γ'.length = Γ.length) (hty : ∀ n, Ctx.entTy Γ' n = Ctx.entTy Γ n)
    (hent : ∀ n, n ≠ nx → Γ'.ent n = Γ.ent n)
    (hshape : ∀ n e', Γ'.ent n = some e' → ∃ e, Γ.ent n = some e ∧
      (∀ r, e = .ref r → ∃ r', e' = .ref r'))
    (hmux : ∀ r', Γ'.ent nx = some (.ref r') → ∃ r, Γ.ent nx = some (.ref r) ∧ r.mu = r'.mu)
    (hx : ∀ r', Γ'.ent nx = some (.ref r') → ValRooted p σ' Γ' env u r'.ty r'.os)
    (hins : σ'.insts = σ.insts) (hpairs : σ'.pairs = σ.pairs) (hI : InstsLe σ σ')
    (hxe : ∀ r', Γ'.ent nx = some (.ref r') → OsLive Γ'.length r'.os → EpochOK σ' u)
    (hxmu : ∀ r', Γ'.ent nx = some (.ref r') → r'.mu = true → ∃ m c' x j ep, m < nx ∧
      envAt env m = some (.cell c') ∧ u = .ref (.payload (.cell c') x j) ep true)
    (hxin : ∀ r', Γ'.ent nx = some (.ref r') → r'.mu = true → InstsRoot u)
    (hkey : Γ'.keyAt nx = Γ.keyAt nx)
    (hvar : ∀ n r c0 cell0 v, n ≠ nx → Γ.ent n = some (.ref r) → OsLive Γ.length r.os →
      envAt env n = some (.cell c0) → σ.cells[c0]? = some cell0 → cell0.val = some v →
      VarOK σ v → VarOK σ' v)
    (hfz : ∀ n r c0 cell0 v, n ≠ nx → Γ.ent n = some (.ref r) → r.mu = false →
      OsLive Γ.length r.os → envAt env n = some (.cell c0) → σ.cells[c0]? = some cell0 →
      cell0.val = some v → FrozenOK σ v → FrozenOK σ' v)
    (hsx : ∀ hn own, Γ'.ent nx ≠ some (.selfS hn own)) (hsh : ∀ v, ShKeep σ σ' v)
    (h : CellRooted p σ Γ env) : CellRooted p σ' Γ' env := by
  have hent' : ∀ n e', Γ'.ent n = some e' → ∀ t, Entry.ty? e' = some t →
      ∃ e, Γ.ent n = some e ∧ Entry.ty? e = some t := by
    intro n e' hn t ht
    have h1 : Ctx.entTy Γ n = some t := by
      rw [← hty]; unfold Ctx.entTy; rw [hn]; exact ht
    exact Option.bind_eq_some_iff.mp h1
  have hinst : ∀ m i, envInst env m = some i → Γ'.ent m = Γ.ent m := fun m i hm =>
    hent m fun h' => by subst h'; simp [envInst, hnx] at hm
  have hmu : ∀ m r', Γ'.ent m = some (.ref r') → ∃ r, Γ.ent m = some (.ref r) ∧ r.mu = r'.mu :=
    fun m r' hm => by
      by_cases hmn : m = nx
      · subst hmn; exact hmux r' hm
      · exact ⟨r', by rw [← hent m hmn]; exact hm, rfl⟩
  obtain ⟨hR1, hR2, hR3⟩ := cellRooted_insts hins hpairs hinst h
  refine ⟨fun n r c0 cell0 v hn hce hcell hv => ?_, fun n e' t hn ht href => ?_,
    fun n r c0 cell0 v hn hm hol hce hcell hv => ?_, fun n e' t c0 hn ht hcp hce => ?_,
    fun n r c0 cell0 v hn hmu hol hce hcell hv => ?_,
    fun n r c0 cell0 v hn hmu hol hce hcell hv => ?_, fun n r c0 cell0 v hn hm hce hcell hv => ?_,
    fun m hn' i he hb n0 c0 hc0 => ?_,
    fun k hn fs x l c1 hk hs hb hkx hl hen => ?_, hR1, hR2, hR3,
    cover_insts hins (fun n => by
      by_cases hn : n = nx
      · subst hn; exact hkey
      · unfold Ctx.keyAt; rw [hent n hn]) h.cover, fun m m' hn hn' own own' hm hm' => ?_,
    fun hg x' n0 i0 hn0 hen hnf => ?_⟩
  · by_cases hnn : n = nx
    · subst hnn
      rw [hnx] at hce; cases hce
      rw [hc'] at hcell; cases hcell
      obtain rfl : u = v := by simpa using hv
      exact hx r hn
    · rw [hent n hnn] at hn
      have hne : c0 ≠ c := fun h' => hnn (envAt_cell_inj hpw (by rw [← h']; exact hce) hnx)
      rw [hoth c0 hne] at hcell
      exact (valRooted_congr hlen hty hinst hmu (h.val n r c0 cell0 v hn hce hcell hv)).mono hI
  · obtain ⟨e, he, het⟩ := hent' n e' hn t ht
    obtain ⟨r, rfl⟩ := h.refTy n e t he het href
    obtain ⟨e0, he0, h1⟩ := hshape n e' hn
    rw [he] at he0; cases he0
    exact h1 r rfl
  · by_cases hnn : n = nx
    · subst hnn
      rw [hnx] at hce; cases hce
      rw [hc'] at hcell; cases hcell
      obtain rfl : u = v := by simpa using hv
      obtain ⟨m, c', x, j, ep, h1, h2, h3⟩ := hxmu r hn hm
      exact ⟨m, c', ep, h1, h2, .inr ⟨x, j, h3⟩⟩
    · rw [hent n hnn] at hn
      have hne : c0 ≠ c := fun h' => hnn (envAt_cell_inj hpw (by rw [← h']; exact hce) hnx)
      rw [hoth c0 hne] at hcell
      exact h.mu n r c0 cell0 v hn hm (by rw [← hlen]; exact hol) hce hcell hv
  · by_cases hne : c0 = c
    · subst hne; exact ⟨_, hc', by simp⟩
    · obtain ⟨e, he, het⟩ := hent' n e' hn t ht
      obtain ⟨cl, h1, h2⟩ := h.copy n e t c0 he het hcp hce
      exact ⟨cl, by rw [hoth c0 hne]; exact h1, h2⟩
  · by_cases hnn : n = nx
    · subst hnn
      rw [hnx] at hce; cases hce
      rw [hc'] at hcell; cases hcell
      obtain rfl : u = v := by simpa using hv
      exact hxe r hn hol
    · rw [hent n hnn] at hn
      have hne : c0 ≠ c := fun h' => hnn (envAt_cell_inj hpw (by rw [← h']; exact hce) hnx)
      rw [hoth c0 hne] at hcell
      have hol' : OsLive Γ.length r.os := by rw [← hlen]; exact hol
      have hv0 := h.epoch n r c0 cell0 v hn hmu hol' hce hcell hv
      exact ⟨fun i f ep _ e hx' => by
        unfold Excl at hx'; rw [hins] at hx' ⊢; exact hv0.1 i f ep e hx',
        hvar n r c0 cell0 v hnn hn hol' hce hcell hv hv0.2.1,
        FVarOK.mono (fun _ _ _ _ _ _ _ hx' => ⟨by simpa [Excl, hins] using hx',
          (FldAll.of_insts hins) _ _⟩) hv0.2.2.1,
        hv0.2.2.2.1.mono (fun _ hx' => by unfold Excl at hx' ⊢; rw [hins]; exact hx'),
        hfz n r c0 cell0 v hnn hn hmu hol' hce hcell hv hv0.2.2.2.2.1, hv0.2.2.2.2.2.1,
        hv0.2.2.2.2.2.2.mono (hsh v)⟩
  · by_cases hnn : n = nx
    · subst hnn
      rw [hnx] at hce; cases hce
      rw [hc'] at hcell; cases hcell
      obtain rfl : u = v := by simpa using hv
      exact (hxe r hn hol).2.1
    · rw [hent n hnn] at hn
      have hne : c0 ≠ c := fun h' => hnn (envAt_cell_inj hpw (by rw [← h']; exact hce) hnx)
      rw [hoth c0 hne] at hcell
      have hol' : OsLive Γ.length r.os := by rw [← hlen]; exact hol
      exact hvar n r c0 cell0 v hnn hn hol' hce hcell hv
        (h.muVar n r c0 cell0 v hn hmu hol' hce hcell hv)
  · by_cases hnn : n = nx
    · subst hnn
      rw [hnx] at hce; cases hce
      rw [hc'] at hcell; cases hcell
      obtain rfl : u = v := by simpa using hv
      exact hxin r hn hm
    · rw [hent n hnn] at hn
      have hne : c0 ≠ c := fun h' => hnn (envAt_cell_inj hpw (by rw [← h']; exact hce) hnx)
      rw [hoth c0 hne] at hcell
      exact h.muInst n r c0 cell0 v hn hm hce hcell hv
  · have hmx : m ≠ nx := fun h' => by subst h'; rw [hnx] at hb; cases hb
    rw [hent m hmx] at he
    exact (SelfFree.mono hI h.free) m hn' i he hb n0 c0 hc0
  · have hkn : k ≠ nx := fun h' => by subst h'; rw [hnx] at hkx; cases hkx
    have hln : l ≠ nx := fun h' => by subst h'; rw [hnx] at hl; cases hl
    rw [hent k hkn] at hk
    obtain ⟨ie, h1, h2⟩ := h.fin k hn fs x l c1 hk hs hb hkx hl (enters_of_insts_eq hins hen)
    exact ⟨ie, by rw [hent l hln]; exact h1, h2⟩
  · have hmx : m ≠ nx := fun h' => by subst h'; exact hsx _ _ hm
    have hmx' : m' ≠ nx := fun h' => by subst h'; exact hsx _ _ hm'
    rw [hent m hmx] at hm; rw [hent m' hmx'] at hm'
    exact h.selfU m m' hn hn' own own' hm hm'
  · have hp := h.pres hg x' n0 i0 hn0 (enters_of_insts_eq hins hen) fun ⟨k, hn, fs, hk, hb⟩ =>
      hnf ⟨k, hn, fs, by
        have hkn : k ≠ nx := fun h' => by subst h'; rw [hnx] at hb; cases hb
        rw [hent k hkn]; exact hk, hb⟩
    unfold ClausePres at hp ⊢; rw [hins]; exact hp

/-- Writing `u` into the cell of local `nx` keeps the borrow locals `ValExt`, given `u`'s if `nx`
is a borrow local: the other locals' cells are distinct, and the cells below `w` stay. -/
private theorem cellsExt_write {σ σ' : Store} {Γ Γ' : Ctx} {env : Env} {c nx w : Nat}
    {cell : Cell} {u : Value} (hc' : σ'.cells[c]? = some { cell with val := some u })
    (hoth : ∀ c', c' ≠ c → σ'.cells[c']? = σ.cells[c']?)
    (hpw : (cellsOf env).Pairwise (· > ·)) (hnx : envAt env nx = some (.cell c))
    (hlen : Γ'.length = Γ.length) (hty : ∀ n, Ctx.entTy Γ' n = Ctx.entTy Γ n)
    (hent : ∀ n, n ≠ nx → Γ'.ent n = Γ.ent n)
    (hmux : ∀ r', Γ'.ent nx = some (.ref r') → ∃ r, Γ.ent nx = some (.ref r) ∧ r.mu = r'.mu)
    (ho : ObjsLe σ σ') (hi : InstsLe σ σ')
    (hw : ∀ c' < w, σ'.cells[c']? = σ.cells[c']?) (hh : ∀ c u, σ.hops w c u → σ'.hops w c u)
    (hwr : WritesOff (· < w) σ σ')
    (hx : ∀ r', Γ'.ent nx = some (.ref r') → ValExt p σ' w Γ' env u r'.ty r'.os)
    (h : CellsExt p σ w Γ env) : CellsExt p σ' w Γ' env := by
  intro n r c0 cell0 v hn hce hcell hv
  by_cases hnn : n = nx
  · subst hnn
    rw [hnx] at hce; cases hce
    rw [hc'] at hcell; cases hcell
    obtain rfl : u = v := by simpa using hv
    exact hx r hn
  · rw [hent n hnn] at hn
    have hne : c0 ≠ c := fun h' => hnn (envAt_cell_inj hpw (by rw [← h']; exact hce) hnx)
    rw [hoth c0 hne] at hcell
    refine valExt_congr hlen hty (fun m i hm => hent m fun h' => by
      subst h'; simp [envInst, hnx] at hm) (fun m r' hm => ?_)
      ((h n r c0 cell0 v hn hce hcell hv).mono ho hi hw hh hwr)
    by_cases hmn : m = nx
    · subst hmn; exact hmux r' hm
    · exact ⟨r', by rw [← hent m hmn]; exact hm, rfl⟩

/-- Writing a borrow of its type into the cell of a borrow local keeps `Γ` realized, the local
now with origins `os`: the other bindings' cells are distinct (`EnvOK`). -/
private theorem real_write_ref {σ σ' : Store} {x : String} {c : Nat} {cell : Cell} {u : Value}
    {r : RefE} {os : List Node}
    (hc' : σ'.cells[c]? = some { cell with val := some u }) (hlive : cell.live = true)
    (hoth : ∀ c', c' ≠ c → σ'.cells[c']? = σ.cells[c']?) (ho : ObjsLe σ σ')
    (hi : InstsLe σ σ') (hk : ∀ j, InstKeep p σ σ' j) (hu : VTyC p σ' u r.ty)
    (hrt : isRefTy r.ty = true) :
    ∀ {Γ : Ctx} {env : Env}, (cellsOf env).Pairwise (· > ·) → lookup env x = some (.cell c) →
      Γ.find x = some (.ref r) → Real p C σ Γ env → Real p C σ' (Γ.setOs x os) env
  | [], [], _, h, _, _ => by simp [lookup] at h
  | (y, e) :: Γ, (y', b) :: env, hpw, hl, hf, ⟨hy, he, hr⟩ => by
    subst hy
    simp only [lookup, List.find?_cons] at hl
    by_cases hyx : y = x
    · subst hyx
      simp at hl; subst hl
      simp [Ctx.find] at hf; subst hf
      simp only [cellsOf, List.pairwise_cons] at hpw
      simp only [Ctx.setOs, beq_self_eq_true, ite_true]
      exact ⟨rfl, ⟨he.1, _, hc', hlive, by simp, fun u' hu' => by cases hu'; exact hu,
        fun _ _ _ => rfl⟩, real_mono' ho hi
        (fun c' hc'' => hoth c' (Nat.ne_of_lt (hpw.1 c' hc''))) (SelfKeep.of_keep hk) hr⟩
    · have hb : (y == x) = false := by simpa using hyx
      simp only [hb] at hl
      simp only [Ctx.setOs, hb, Bool.false_eq_true, ite_false]
      have hmem : c ∈ cellsOf env := lookup_cell_mem (env := env) (by simpa [lookup] using hl)
      have hpw' : (cellsOf env).Pairwise (· > ·) := by
        cases b <;> simp only [cellsOf, List.pairwise_cons] at hpw <;> first | exact hpw.2 | exact hpw
      refine ⟨rfl, entryReal_mono ?_ ho hi (fun j _ => hk j) he, real_write_ref hc' hlive hoth ho
        hi hk hu hrt hpw' (by simpa [lookup] using hl) (by simpa [Ctx.find, hb] using hf) hr⟩
      rintro c' rfl
      simp only [cellsOf, List.pairwise_cons] at hpw
      exact hoth c' (Nat.ne_of_gt (hpw.1 c hmem))
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => absurd h id

/-- Writing a value of its type into the cell of a moved local keeps `Γ` realized, the local now
owned (step 8.6): the other bindings' cells are distinct (`EnvOK`). -/
private theorem real_write_reown {σ σ' : Store} {x : String} {c : Nat} {cell : Cell} {u : Value}
    {t : Ty} (hc' : σ'.cells[c]? = some { cell with val := some u }) (hlive : cell.live = true)
    (hoth : ∀ c', c' ≠ c → σ'.cells[c']? = σ.cells[c']?) (ho : ObjsLe σ σ')
    (hi : InstsLe σ σ') (hk : ∀ j, InstKeep p σ σ' j) (hu : VTyC p σ' u t) :
    ∀ {Γ : Ctx} {env : Env}, (cellsOf env).Pairwise (· > ·) → lookup env x = some (.cell c) →
      Γ.find x = some (.loc t false) → Real p C σ Γ env → Real p C σ' (Γ.reown x) env
  | [], [], _, h, _, _ => by simp [lookup] at h
  | (y, e) :: Γ, (y', b) :: env, hpw, hl, hf, ⟨hy, he, hr⟩ => by
    subst hy
    simp only [lookup, List.find?_cons] at hl
    by_cases hyx : y = x
    · subst hyx
      simp at hl; subst hl
      simp [Ctx.find] at hf; subst hf
      simp only [cellsOf, List.pairwise_cons] at hpw
      simp only [Ctx.reown, beq_self_eq_true, ite_true]
      exact ⟨rfl, ⟨_, hc', hlive, by simp, fun u' hu' => by cases hu'; exact hu,
        fun _ _ _ => rfl⟩, real_mono' ho hi
        (fun c' hc'' => hoth c' (Nat.ne_of_lt (hpw.1 c' hc''))) (SelfKeep.of_keep hk) hr⟩
    · have hb : (y == x) = false := by simpa using hyx
      simp only [hb] at hl
      simp only [Ctx.reown, hb, Bool.false_eq_true, ite_false]
      have hmem : c ∈ cellsOf env := lookup_cell_mem (env := env) (by simpa [lookup] using hl)
      have hpw' : (cellsOf env).Pairwise (· > ·) := by
        cases b <;> simp only [cellsOf, List.pairwise_cons] at hpw <;> first | exact hpw.2 | exact hpw
      refine ⟨rfl, entryReal_mono ?_ ho hi (fun j _ => hk j) he, real_write_reown hc' hlive hoth ho
        hi hk hu hpw' (by simpa [lookup] using hl) (by simpa [Ctx.find, hb] using hf) hr⟩
      rintro c' rfl
      simp only [cellsOf, List.pairwise_cons] at hpw
      exact hoth c' (Nat.ne_of_gt (hpw.1 c hmem))
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => absurd h id

/-- A rooted borrow into a payload is not into the cell of a borrow local (a payload's local is of
an enum type, `PayRoot`; step 6a), nor (6c) is an outer payload's (below the watermark). -/
private theorem not_payload_of_ref {σ : Store} {w : Nat} {Γ : Ctx} {env : Env} {v : Value} {t : Ty}
    {os : List Node} {nx c : Nat} {r : RefE} (hpw : (cellsOf env).Pairwise (· > ·))
    (hwc : ∀ c ∈ cellsOf env, w ≤ c)
    (hnx : Γ.ent nx = some (.ref r)) (hrt : isRefTy r.ty = true)
    (hb : envAt env nx = some (.cell c)) (hv : ValExt p σ w Γ env v t os)
    (ht : ∀ l ep wr, v = .ref l ep wr → ∃ u, t = .ref u) (hl : OsLive Γ.length os) :
    ∀ x j ep wr, v ≠ .ref (.payload (.cell c) x j) ep wr := by
  intro x j ep wr he
  subst he
  obtain ⟨u, rfl⟩ := ht _ _ _ rfl
  rcases hv _ ep u rfl rfl hl with (⟨m1, c1, -, -, h1, -⟩ | ⟨m1, i1, hn1, own1, f1, -, -, h1, -⟩ |
      ⟨m1, j1, f1, -, -, h1, -⟩ | ⟨m, c1, x1, j1, en1, -, hce1, h1, hty1, -⟩ |
      ⟨_, _, _, _, _, _, _, _, -, -, h1, -⟩) | ⟨-, hx⟩ |
      ⟨-, hlt, -⟩
  · cases h1
  · cases h1
  · cases h1
  · cases h1
    have hm := envAt_cell_inj hpw hce1 hb
    subst hm
    rw [Ctx.entTy_of_ent hnx] at hty1
    simp only [Entry.ty?, Option.some.injEq] at hty1
    rw [hty1] at hrt; simp [isRefTy] at hrt
  · simp at h1
  · obtain ⟨c', hl', hc', -⟩ := extR_loc hx
    rcases hl' with h | ⟨x', j', h⟩
    · cases h
    · simp only [Loc.payload.injEq, Loc.cell.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      have := hwc _ (envAt_cell_mem hb); omega
  · have := hwc c (envAt_cell_mem hb); have := hlt c x j rfl; omega

/-- A scalar needs no destruction. -/
private theorem dropOK_of_scalar {σ : Store} {v : Value} {t : Ty} (h : ScalarVTy v t) :
    DropOK p σ v := by
  cases v <;> cases t <;> simp_all [ScalarVTy, DropOK, DropOwnOK, holdsBox]

/-- Writing a scalar of the declared type into a payload keeps the payloads typed. -/
private theorem payVTy_set : ∀ {pl : List (Option Value)} {ts : List Ty} {j : Nat} {u : Ty}
    {v : Value}, PayVTy pl ts → ts[j]? = some u → ScalarVTy v u → PayVTy (pl.set j (some v)) ts
  | [], [], _, _, _, _, h, _ => by simp at h
  | some _ :: pl, t :: ts, 0, _, _, h, hj, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
    simp only [PayVTy] at h
    simp only [List.set_cons_zero, PayVTy]
    exact ⟨hs, h.2⟩
  | some _ :: pl, t :: ts, j + 1, _, _, h, hj, hs => by
    simp only [List.getElem?_cons_succ] at hj
    simp only [PayVTy] at h
    simp only [List.set_cons_succ, PayVTy]
    exact ⟨h.1, payVTy_set h.2 hj hs⟩
  | none :: _, _ :: _, _, _, _, h, _, _ => by simp [PayVTy] at h
  | [], _ :: _, _, _, _, h, _, _ | _ :: _, [], _, _, _, h, _, _ => by simp [PayVTy] at h

/-- A cell holding an enum of variant `x` that takes another enum of the same variant: whatever
entry it realizes it still does (its type is the enum's, `hvt`). -/
private theorem entryReal_write_enum {σ σ' : Store} {c : Nat} {cell : Cell} {ty x : String}
    {ps ps' : List (Option Value)} (hc : σ.cells[c]? = some cell)
    (hv : cell.val = some (.enum ty x ps))
    (hc' : σ'.cells[c]? = some { cell with val := some (.enum ty x ps') })
    (hvt : VTy p σ' (.enum ty x ps') (.enum ty)) :
    ∀ e, EntryReal p C σ e (.cell c) → EntryReal p C σ' e (.cell c) := by
  have key : ∀ {t : Ty} {o : Bool}, CellReal p σ c t o → t = .enum ty ∧ CellReal p σ' c t o := by
    intro t o h
    obtain ⟨cl, h1, h2, -, h4, h5⟩ := h
    rw [hc] at h1; cases h1
    have h6 := h4 _ hv
    cases t <;> simp only [VTyC, VTy] at h6
    obtain ⟨rfl, -⟩ := h6
    exact ⟨rfl, ⟨_, hc', h2, fun _ => by simp, fun u hu => by cases hu; exact hvt,
      fun u _ hmd => h5 _ hv hmd⟩⟩
  intro e he
  cases e <;> simp only [EntryReal] at he ⊢ <;> try exact he.elim
  · exact (key he).2
  · exact (key he).2
  · obtain ⟨⟨u, hr⟩, h⟩ := he
    obtain ⟨ht, -⟩ := key h
    rw [ht] at hr; cases hr

/-- A cell holding a scalar of type `t` that takes a value of `t`: whatever entry it realizes it
still does (every type it is realized at is `t`, the old value's). -/
private theorem entryReal_write_scalar {σ σ' : Store} {c : Nat} {cell : Cell} {t : Ty}
    {v0 v : Value} (hc : σ.cells[c]? = some cell) (hv : cell.val = some v0)
    (hs0 : ScalarVTy v0 t) (hc' : σ'.cells[c]? = some { cell with val := some v })
    (hs : VTyC p σ' v t) :
    ∀ e, EntryReal p C σ e (.cell c) → EntryReal p C σ' e (.cell c) := by
  have key : ∀ {t0 : Ty} {o : Bool}, CellReal p σ c t0 o → CellReal p σ' c t0 o := by
    intro t0 o h
    obtain ⟨cl, h1, h2, -, h4, h5⟩ := h
    rw [hc] at h1; cases h1
    have h6 := h4 _ hv
    have ht : t0 = t := by
      cases v0 <;> cases t <;> simp only [ScalarVTy] at hs0 <;> cases t0 <;>
        simp_all [VTyC, VTy]
    subst ht
    exact ⟨_, hc', h2, fun _ => by simp, fun u hu => by cases hu; exact hs,
      fun u _ hmd => h5 _ hv hmd⟩
  intro e he
  cases e <;> simp only [EntryReal] at he ⊢ <;> try exact he.elim
  · exact key he
  · exact key he
  · exact ⟨he.1, key he.2⟩

/-- Realization survives a store change that touches only cell `c`, under whatever the entries
bound to `c` need (`hc`). -/
private theorem real_write_cell {σ σ' : Store} {c : Nat} (ho : ObjsLe σ σ') (hi : InstsLe σ σ')
    (hk : ∀ j, InstKeep p σ σ' j) (hoth : ∀ c', c' ≠ c → σ'.cells[c']? = σ.cells[c']?)
    (hc : ∀ e, EntryReal p C σ e (.cell c) → EntryReal p C σ' e (.cell c)) :
    ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env → Real p C σ' Γ env
  | [], [], _ => trivial
  | (_, e) :: _, (_, b) :: _, ⟨hy, he, hr⟩ => by
    refine ⟨hy, ?_, real_write_cell ho hi hk hoth hc hr⟩
    by_cases hb : b = .cell c
    · subst hb; exact hc e he
    · exact entryReal_mono (fun c' h' => hoth c' (by rintro rfl; exact hb h')) ho hi
        (fun j _ => hk j) he
  | [], _ :: _, h | _ :: _, [], h => absurd h id

/-- A write into cell `c` that keeps the variant of the enum there keeps every payload borrow's
variant. -/
private theorem VarOK.of_variant {σ σ' : Store} {v : Value} {c : Nat} {cell : Cell} {ty x : String}
    {ps ps' : List (Option Value)} (hc : σ.cells[c]? = some cell)
    (hv : cell.val = some (.enum ty x ps))
    (hc' : σ'.cells[c]? = some { cell with val := some (.enum ty x ps') })
    (hoth : ∀ c', c' ≠ c → σ'.cells[c']? = σ.cells[c']?) (h : VarOK σ v) : VarOK σ' v := by
  intro c1 x1 j1 ep1 wr1 hv1 cell1 ty1 y1 ps1 h1 h2
  by_cases hcc : c1 = c
  · subst hcc
    rw [hc'] at h1; cases h1
    simp only [Option.some.injEq, Value.enum.injEq] at h2
    obtain ⟨-, rfl, -⟩ := h2
    exact h c1 x1 j1 ep1 hv1 cell ty x ps hc hv
  · rw [hoth c1 hcc] at h1
    exact h c1 x1 j1 ep1 hv1 cell1 ty1 y1 ps1 h1 h2

/-- A stack and continuations holding no pending borrow keep their pending operands calm across
any store change: a pending operand that is no borrow is calm in every store. -/
theorem PendFz.of_noPend {σ σ' : Store} {k : List Frame} (hk : ∀ f ∈ k, ¬ PendRef f)
    (hc : ∀ (c : Nat) F i st, σ.conts[c]? = some (Cont.mk (some F) i st) → ∀ f ∈ F, ¬ PendRef f) :
    PendFz σ σ' k := by
  intro v hv _ _
  have hnr : ∀ l ep wr, v ≠ .ref l ep wr := by
    rintro l ep wr rfl
    rcases hv with ⟨r, d, e, t, hm, hd⟩ | ⟨c, F, i, st, r, d, e, t, hc', hm, hd⟩
    · exact hk _ hm (by unfold PendRef; exact ⟨_, hd, l, ep, wr, rfl⟩)
    · exact hc c F i st hc' _ hm (by unfold PendRef; exact ⟨_, hd, l, ep, wr, rfl⟩)
  exact ⟨fun l ep he => hnr l ep true he, fun l ep he => (hnr l ep false he).elim,
    fun l ep _ _ he => (hnr l ep false he).elim⟩

/-- `*b = v` through a `match &mut` binder (step 6b): `b`'s cell holds a borrow into payload `j`
of variant `x` of the enum in the cell of a local (`CellRooted.mu`, `PayRoot`), which still holds
that variant (`VarOK`, the binder's origins are alive). The payload takes `v`, a scalar of its
declared type; the enum keeps its variant and its type, so every realization, root and variant
survives, and the context is the one `chk` left. -/
private theorem ret_assignDeref {b : String} {Γk : Ctx} (hwf : WfState p C s) (hps : PendShape s)
    (hm : s.mode = .ret v)
    (hk : s.k = .assign (.deref (.var b)) env :: k) (hreal : RealW p C (s.store g) Γ env w)
    (henv : EnvOK w env) (hw : w ≤ s.cells.length) (hnI : n ≤ s.insts.length)
    (hfb : FinOK Γ env n k) (hv : ValW p (s.store g) Γ env w v T os)
    (hk2 : KTy p C (s.store g) Γk env .unit [] ab w n k)
    (hassign : AssignOK p Γ (.deref (.var b)) T)
    (hle : Ctx.Le p (Ctx.assignTo Γ (.deref (.var b)) os) Γk) :
    WP (retFrame (.assign (.deref (.var b)) env) v) { s with k := k } (Post p C) := by
  -- a write of a cell at or above the watermark meets no live activation's referent (`NaBnd`,
  -- `KTy`'s pins): its access note is a no-op
  have hpw : PinWalk (s.store g) s.k w := by
    rw [hk]
    simpa using PinWalk.ins (σ := s.store g) (w := w) (P := [])
      (X := [Frame.assign (.deref (.var b)) env]) (fun f hf => by
        simp only [List.mem_singleton] at hf; subst hf; simp [PinQ]) (kty_pinWalk hk2)
  have hmeet : ∀ {l : Loc} {c : Nat}, l.root = .cell c → w ≤ c →
      ∀ a ∈ s.acts, l.meets a.loc = false :=
    fun hl hc => naBnd_meets_cell hwf.nabnd rfl rfl hpw hl hc
  obtain ⟨r, hfb', hmu, hrty, hal, -, Γr, hret⟩ := hassign
  have hasg : Ctx.assignTo Γ (.deref (.var b)) os = Γr := by
    simp only [Ctx.assignTo, hfb', hret, Option.getD_some]
  rw [hasg] at hle
  unfold Ctx.writtenThrough at hret
  have hrr : RealW p C (s.store g) Γr env w := asg_realW_killShared hret hreal
  have hkr := asg_killShared_rel Γ _ hret
  have hpk := asg_killShared_le Γ _ hret
  -- `b`'s cell, and the payload borrow it holds
  obtain ⟨nb, bb, -, hnb, hbb, hlb, herb⟩ := assign_find_at hreal.real hfb'
  cases bb <;> simp only [EntryReal] at herb
  rename_i cb
  obtain ⟨-, cellb, hcb, hliveb, hsomeb, -, -⟩ := herb
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp (hsomeb rfl)
  have hol : OsLive Γ.length r.os := osLive_of_alive hal
  obtain ⟨mb, cb', ep, -, hcb', hvb'⟩ :=
    hreal.rooted.mu nb r cb cellb vb hnb hmu hol hbb hcb hvb
  rcases hvb' with hvb' | ⟨x, j, rfl⟩
  · obtain ⟨rfl, u0, hu0, hTw0⟩ := hvb'
    have hTw : payloadW2 T = true := by
      rw [hrty, Ty.ref.injEq] at hu0; rw [hu0]; exact hTw0
    have hvs : ScalarVTy v T := scalarVTy_of_vty hTw hv.vty
    -- the borrow is rooted at an owned local `m` of the scalar type, whose cell it names
    have hroot := hreal.ext nb r cb cellb _ hnb hbb hcb hvb (.cell cb') ep T rfl hrty hol
    obtain ⟨m, c, hlm, hce, hl, hty, hnc, -⟩ : ∃ m c, Node.loc m ∈ r.os ∧
        envAt env m = some (.cell c) ∧ Loc.cell cb' = .cell c ∧ Ctx.entTy Γ m = some T ∧
        isCont T = false ∧ ∀ r', Γ.ent m = some (.ref r') → r'.mu = false := by
      rcases hroot with (h | ⟨_, _, _, _, _, -, -, h1, -⟩ | ⟨_, _, _, -, -, h1, -⟩ |
        ⟨_, _, _, _, _, -, -, h1, -⟩ | ⟨_, _, _, _, _, _, _, _, -, -, h1, -⟩) | ⟨-, hx⟩ |
        ⟨⟨-, -, ⟨_, _, _, h1⟩, -⟩, -, -⟩
      · exact h
      · cases h1
      · cases h1
      · cases h1
      · cases h1
      · rw [hrty] at hx
        obtain ⟨c', hl', hc', -⟩ := extR_loc hx
        rcases hl' with h | ⟨x', j', h⟩
        · cases h
          have := henv.2 _ (envAt_cell_mem hcb'); omega
        · cases h
      · cases h1
    have hcc : cb' = c := by cases hl; rfl
    subst hcc
    have hok : Γ.nodeOk p (.loc m) = true :=
      List.all_eq_true.mp hal _ (Ctx.reachF_self Γ _ r.os hlm)
    obtain ⟨v0, ⟨cell, hcell, hlive, hval⟩, hv0⟩ :=
      cell_holds_of_alive hreal.real hreal.rooted hce hty hnc hok
    have hs0 : ScalarVTy v0 T := scalarVTy_of_vty hTw hv0
    have hcell' : s.cells[cb']? = some cell := hcell
    have hwc : w ≤ cb' := henv.2 cb' (envAt_cell_mem hce)
    let cells' := upd s.cells cb' fun y => { y with val := some v }
    let σ' : Store := ⟨cells', s.objs, s.insts, g, s.conts, .cell cb' :: s.writes, s.acts, s.parent,
      (Zone.clear.through ep true (ep.fresh s.insts)).via :: s.writeVia⟩
    have hc' : σ'.cells[cb']? = some { cell with val := some v } := by
      show (upd s.cells cb' _)[cb']? = _
      rw [getElem?_upd_eq, hcell']; rfl
    have hoth : ∀ c', c' ≠ cb' → σ'.cells[c']? = (s.store g).cells[c']? := fun c' h => by
      show (upd s.cells cb' _)[c']? = _
      rw [getElem?_upd_ne _ _ h]; rfl
    have hlen : cells'.length = s.cells.length := length_upd _ _ _
    have hO : ObjsLe (s.store g) σ' :=
      ObjsLe.of_objs rfl (by show s.cells.length ≤ cells'.length; omega) (Nat.le_refl _)
    have hI : InstsLe (s.store g) σ' := InstsLe.of_eq rfl rfl
    have hK : ∀ j, InstKeep p (s.store g) σ' j := InstKeep.of_insts rfl
    have hvc : ∀ q, v ≠ .cont q := vty_ne_cont hv.vty
    have hwoff : WritesOff (· < w) (s.store g) σ' :=
      ⟨[.cell cb'], rfl, fun l hl' => by
        simp only [List.mem_singleton] at hl'; subst hl'
        refine ⟨fun c' hc'' => ?_, fun i f h => by simp [Loc.root] at h⟩
        simp only [Loc.root, Loc.cell.injEq] at hc''; subst hc''; omega⟩
    -- the context: `m` is no borrow local, and no live shared borrow of `Γr` reaches it
    have hnotRef0 : ∀ r', Γ.ent m = some (.ref r') → False := fun r' h => by
      obtain ⟨u, hu⟩ := real_ent_ref hreal.real h
      rw [Ctx.entTy_of_ent h] at hty
      simp only [Entry.ty?, Option.some.injEq] at hty
      rw [hu] at hty; subst hty; simp [W2.payloadW2] at hTw
    have hentm : Γr.ent m = Γ.ent m := by
      obtain ⟨e, he, -⟩ := Option.bind_eq_some_iff.mp hty
      obtain ⟨b', hb', hab⟩ := (hpk.ent).1 _ he
      rcases hab with rfl | ⟨r0, rfl, -⟩
      · rw [hb', he]
      · exact (hnotRef0 r0 he).elim
    have hnotRef : ∀ r', Γr.ent m = some (.ref r') → False := fun r' h =>
      hnotRef0 r' (hentm ▸ h)
    have htyr : Ctx.entTy Γr m = some T := by
      unfold Ctx.entTy; rw [hentm]; exact hty
    have hnloc : ∀ n r', Γr.ent n = some (.ref r') → r'.mu = false → OsLive Γr.length r'.os →
        Node.loc m ∉ r'.os := by
      intro n r' hn hmu' hol' hmo
      obtain ⟨a, -, hab⟩ := (hkr.ent).2 _ hn
      have hany := (hab.1 r' rfl hol'.1).2 hmu'
      rw [List.any_eq_false] at hany
      exact hany _ (Ctx.reachF_self Γ Γ.length r'.os hmo) (by simp [hlm])
    -- no live borrow of `Γr` holds a payload of `m`'s cell: `m` is no enum
    have hnp : ∀ n r' c0 cell0 v1, Γr.ent n = some (.ref r') → OsLive Γr.length r'.os →
        envAt env n = some (.cell c0) → (s.store g).cells[c0]? = some cell0 →
        cell0.val = some v1 → ∀ x j ep1 wr1, v1 ≠ .ref (.payload (.cell cb') x j) ep1 wr1 := by
      intro n r' c0 cell0 v1 hn hol' hce' hcell0 hv1 x j ep1 wr1 he
      subst he
      obtain ⟨u, hu⟩ := real_ent_ref hrr.real hn
      rcases hrr.ext n r' c0 cell0 _ hn hce' hcell0 hv1 _ ep1 u rfl hu hol' with
        (⟨_, _, -, -, h1, -⟩ | ⟨_, _, _, _, _, -, -, h1, -⟩ | ⟨_, _, _, -, -, h1, -⟩ |
          ⟨m1, c1, x1, j1, en1, -, hce1, h1, hty1, -⟩ |
          ⟨_, _, _, _, _, _, _, _, -, -, h1, -⟩) | ⟨-, hx⟩ | ⟨-, hlt, -⟩
      · cases h1
      · cases h1
      · cases h1
      · cases h1
        obtain rfl := envAt_cell_inj henv.1 hce1 hce
        rw [htyr] at hty1; cases hty1; simp [W2.payloadW2] at hTw
      · simp at h1
      · rw [hu] at hx
        obtain ⟨c', hl', hc'', -⟩ := extR_loc hx
        rcases hl' with h | ⟨x', j', h⟩
        · cases h
        · simp only [Loc.payload.injEq, Loc.cell.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          omega
      · have := hlt _ x j rfl; omega
    have hw' : ∀ c' < w, σ'.cells[c']? = (s.store g).cells[c']? := fun c' hc'' =>
      hoth c' fun h' => by subst h'; omega
    have hrealW : RealW p C σ' Γk env w := realW_le hle (RealW.mk'
      (real_write_cell hO hI hK hoth
        (entryReal_write_scalar hcell hval hs0 hc' (vtyC_of_vty (vty_mono hO hv.vty))) hrr.real)
      (cellRooted_write hc' hoth henv.1 hce rfl (fun _ => rfl) (fun _ _ => rfl)
        (fun n e' h => ⟨e', h, fun r h' => ⟨r, h'⟩⟩) (fun r' h => (hnotRef r' h).elim)
        (fun r' h => (hnotRef r' h).elim) rfl rfl hI
        (fun r' h => (hnotRef r' h).elim) (fun r' h => (hnotRef r' h).elim)
        (fun r' h => (hnotRef r' h).elim) rfl
        (fun n r' c0 cell0 v1 _ hn hol' hce' hcell0 hv1 =>
          varOK_write hoth (hnp n r' c0 cell0 v1 hn hol' hce' hcell0 hv1))
        (fun n r' c0 cell0 v1 _ hn hmu' hol' hce' hcell0 hv1 hfz =>
          asg_frozenOK_write (ws := [.cell cb']) rfl
            (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; rfl) hoth rfl
            (fun l1 ep1 hv1' hr1 => asg_root_ne henv.1 hwc hce
              (hrr.ext n r' c0 cell0 v1 hn hce' hcell0 hv1)
              (fun _ _ _ _ => real_ent_ref hrr.real hn) hol' (hnloc n r' hn hmu' hol') l1 ep1 false
              hv1' hr1) hfz)
        (fun _ _ h => by rw [Ctx.entTy_of_ent h] at htyr; simp [Entry.ty?] at htyr)
        (fun _ => ShKeep.of_cells (ws := [.cell cb']) rfl rfl
          fun y hy => by simp only [List.mem_singleton] at hy; subst hy; rfl) hrr.rooted)
      (cellsExt_write hc' hoth henv.1 hce rfl (fun _ => rfl) (fun _ _ => rfl)
        (fun r' h => (hnotRef r' h).elim) hO hI hw'
        (hops_grow_of hO rfl) hwoff (fun r' h => (hnotRef r' h).elim) hrr.ext))
    have hag : StoreAgreeW p (· < w) (s.store g) σ' :=
      ⟨fun c' h => hoth c' (by omega), hO, hI, fun c' cl h => by
        by_cases he : c' = cb'
        · subst he
          change s.cells[c']? = some cl at h
          rw [hcell'] at h; cases h
          exact ⟨_, hc', .inr (.inr ⟨v, rfl, dropOK_of_scalar hvs, hvc⟩)⟩
        · exact ⟨cl, by rw [hoth c' he]; exact h, .inl rfl⟩,
        fun o ob h => ⟨ob, h, id, id⟩, rfl, fun _ _ => ⟨fun _ _ h => h, fun _ _ _ h => h⟩,
        hwoff⟩
    -- the borrow records no instance (`muInst`)
    have hep : ep.inst = [] := by
      have hir := hreal.rooted.muInst nb r cb cellb _ hnb hmu hbb hcb hvb
      refine List.eq_nil_iff_forall_not_mem.mpr fun ⟨a, b'⟩ hab => ?_
      obtain ⟨-, f, hf⟩ := hir _ _ _ rfl a b' hab
      simp [Loc.root] at hf
    -- the machine: `*b` walks `b`'s cell to `m`'s, which takes the value
    simp only [retFrame, place, hlb]
    rw [wp_bind, wp_bind, wp_pure, wp_pure]
    dsimp only
    rw [wp_bind]
    unfold writeLoc
    rw [wp_bind]
    refine wp_walkTo_cells (z := .clear) (z' := Zone.clear.through ep true (ep.fresh s.insts))
      (.step hcb hliveb hvb (.zero hcell hlive))
      ⟨zoneCalm_clear, fun cl d ep' wr' h1 h2 => ?_⟩ zoneCalm_clear_through ?_
    · change s.cells[cb]? = some cl at h1
      rw [show s.cells[cb]? = some cellb from hcb] at h1; cases h1
      rw [hvb] at h2; cases h2
      exact ⟨hep, rfl⟩
    dsimp only
    rw [wp_bind]
    simp only [slotVal]
    rw [wp_bind]
    refine wp_cellAt cb' fun cell2 hc2 => ?_
    change s.cells[cb']? = some cell2 at hc2
    rw [hcell'] at hc2; cases hc2
    rw [wp_pure, wp_bind]
    simp only [naAccess]
    rw [wp_modify, naOK_write (s := { s with k := k }) (l := .cell cb') (hmeet rfl hwc), wp_bind]
    simp only [setSlot]
    refine wp_modifyCell cb' _ ?_
    rw [wp_bind]
    simp only [stampWrite]
    rw [wp_modify]
    simp only [hval]
    refine wp_dropped (g := g) p _ v0 hwf.prog (dropOK_of_scalar hs0) ?_
    rw [wp_pure]
    refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γk, env, .unit, [], ab, w, n, hrealW, henv,
      by show w ≤ cells'.length; omega, hnI,
      FinOK.le hle ((FinOK.gle (asg_gle_killShared (p := p) Γ _ hret)).2 hfb),
      ValW.of_vty trivial rfl,
      kty_monoW (D := fun _ => False) ⟨hag.widen fun _ _ h => h.elim, InstsAgreeE.of_eq rfl⟩
        (PresKeep.of_insts rfl)
        (fun _ h => h.elim) (fun _ h => h.elim)
        (PendFz.of_noPend (fun f hf => hps.1 f (by rw [hk]; exact hf)) hps.2.1) hk2⟩, ?_, ?_,
      hwf.frozen, hwf.noalias, hwf.acts.mono rfl (NaKeep.of_insts rfl rfl),
      hwf.nabnd.pop0 hk rfl (NaFw.cell rfl (fun cell' k h => by
          change s.cells[cb']? = some cell' at h
          rw [hcell'] at h; cases h; rw [hval]; exact fun he => vty_ne_cont hv0 k (Option.some.inj he))
        (fun cell' k h => by
          change (upd s.cells cb' fun y => { y with val := some v })[cb']? = some cell' at h
          rw [getElem?_upd_eq, hcell'] at h; cases h
          exact fun he => hvc k (Option.some.inj he)) rfl rfl)
        (by simp [Frame.params?]) fun _ h => h,
      hps.frames (pop := [_]) (push := []) (base := k) hk rfl (by simp)
        (hps.head_of_pop (pop := [_]) hk (by simp)) rfl⟩
    · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
      have h1 : (cellObjs cells').count o + (cellValObjs cell).count o =
          (cellObjs s.cells).count o + (valObjs v).count o := by
        have := count_cellObjs_upd o s.cells cb' (fun y => { y with val := some v }) cell hcell
        simpa [cellValObjs] using this
      show (modeObjs (Mode.ret Value.unit) ++ cellObjs cells' ++ k.flatMap frameObjs ++
        contsObjs s.conts ++ instObjs s.insts).count o ≤ (modeObjs s.mode ++ cellObjs s.cells ++
        s.k.flatMap frameObjs ++ contsObjs s.conts ++ instObjs s.insts).count o
      simp only [hm, hk, modeObjs, valObjs, frameObjs, List.flatMap_cons, List.count_append,
        List.nil_append] at h1 ⊢
      omega
    · refine inv_pop (s := s) (push := []) rfl hm hk rfl (by simp [liveFree]) (by simp)
        (by rintro x (hx | ⟨g, hg, -⟩) <;> simp_all [modeCaps]) ⟨rfl, fun c' cl q h hq _ => ?_,
          fun c' cl q h hq => ?_, by show s.cells.length ≤ cells'.length; omega, rfl,
          fun _ ob h => ⟨ob, h, rfl⟩⟩
        (fun _ _ _ h => nomatch h) (by simp) hwf.scope
      · have he : c' ≠ cb' := by
          rintro rfl; rw [hcell'] at h; cases h; rw [hval] at hq; cases hq
          exact vty_ne_cont hv0 q rfl
        show cells'[c']? = _
        rw [getElem?_upd_ne _ _ he]; exact h
      · have he : c' ≠ cb' := by
          rintro rfl
          change cells'[c']? = some cl at h
          rw [getElem?_upd_eq, hcell'] at h; cases h; cases hq; exact hvc q rfl
        change cells'[c']? = some cl at h
        rw [getElem?_upd_ne _ _ he] at h
        exact ⟨cl, h, rfl⟩
  have hroot := hreal.ext nb r cb cellb _ hnb hbb hcb hvb (.payload (.cell cb') x j) ep T rfl hrty hol
  obtain ⟨m, c, x', j', en, ⟨hlm, -⟩, hce, hl, hty, hpay, -, -⟩ :
      PayRoot p Γ env (.payload (.cell cb') x j) T r.os := by
    rcases hroot with (⟨_, _, -, -, h1, -⟩ | ⟨_, _, _, _, _, -, -, h1, -⟩ | ⟨_, _, _, -, -, h1, -⟩ |
      h | ⟨_, _, _, _, _, _, _, _, -, -, h1, -⟩) | ⟨-, hx⟩ | ⟨-, hlt, -⟩
    · cases h1
    · cases h1
    · cases h1
    · exact h
    · simp at h1
    · rw [hrty] at hx
      obtain ⟨c', hl', hc', -⟩ := extR_loc hx
      rcases hl' with h | ⟨x', j', h⟩
      · cases h
      · simp only [Loc.payload.injEq, Loc.cell.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        have := henv.2 _ (envAt_cell_mem hcb'); omega
    · have := henv.2 _ (envAt_cell_mem hcb'); have := hlt cb' x j rfl; omega
  simp only [Loc.payload.injEq, Loc.cell.injEq] at hl
  obtain ⟨h1, h2, h3⟩ := hl
  subst cb' h2 h3
  -- the payload's cell holds the variant the borrow was taken in, with the payload present
  have hok : Γ.nodeOk p (.loc m) = true :=
    List.all_eq_true.mp hal _ (Ctx.reachF_self Γ _ r.os hlm)
  obtain ⟨v0, ⟨cell, hcell, hlive, hval⟩, hv0⟩ :=
    cell_holds_of_alive hreal.real hreal.rooted hce hty (by simp [isCont]) hok
  obtain ⟨ty, y, ps, rfl⟩ : ∃ ty y ps, v0 = .enum ty y ps := by
    cases v0 <;> first | exact ⟨_, _, _, rfl⟩ | simp [VTy] at hv0
  have hyx : x = y :=
    ((hreal.rooted.muVar nb r cb cellb _ hnb hmu hol hbb hcb hvb) c x j ep rfl cell ty y ps hcell
      hval).symm
  subst hyx
  have hv0' := hv0
  simp only [VTy] at hv0'
  obtain ⟨hten, hlin, hnd, ed, vd, hed, hvd, hvn, hpl⟩ := hv0'
  subst hten
  have hpj := hpay ed vd hed hvd hvn
  obtain ⟨pv, hj, hpvs⟩ := payVTy_get hpl hpj
  have hedm : ed ∈ p.enums := by unfold Check.enumDecl at hed; exact List.mem_of_find?_eq_some hed
  have hTw : payloadW2 T = true :=
    (frag_enum hwf.frag ed hedm).2 vd hvd T (List.mem_of_getElem? hpj)
  have hvs : ScalarVTy v T := scalarVTy_of_vty hTw hv.vty
  -- the store after the write: the payload takes the value, and the write is logged
  have hcell' : s.cells[c]? = some cell := hcell
  have hcy : c < s.cells.length := (List.getElem?_eq_some_iff.mp hcell).1
  have hwc : w ≤ c := henv.2 c (envAt_cell_mem hce)
  let nv : Value := .enum ty x (ps.set j (some v))
  let cells' := upd s.cells c fun z => { z with val := some nv }
  let σ' : Store := ⟨cells', s.objs, s.insts, g, s.conts, .payload (.cell c) x j :: s.writes, s.acts,
    s.parent, (Zone.clear.through ep true (ep.fresh s.insts)).via :: s.writeVia⟩
  have hc' : σ'.cells[c]? = some { cell with val := some nv } := by
    show (upd s.cells c _)[c]? = _
    rw [getElem?_upd_eq, hcell']; rfl
  have hoth : ∀ c', c' ≠ c → σ'.cells[c']? = (s.store g).cells[c']? := fun c' h => by
    show (upd s.cells c _)[c']? = _
    rw [getElem?_upd_ne _ _ h]; rfl
  have hlen : cells'.length = s.cells.length := length_upd _ _ _
  have hO : ObjsLe (s.store g) σ' :=
    ObjsLe.of_objs rfl (by show s.cells.length ≤ cells'.length; omega) (Nat.le_refl _)
  have hI : InstsLe (s.store g) σ' := InstsLe.of_eq rfl rfl
  have hK : ∀ j, InstKeep p (s.store g) σ' j := InstKeep.of_insts rfl
  have hnvT : VTy p σ' nv (.enum ty) :=
    ⟨rfl, hlin, hnd, ed, vd, hed, hvd, hvn, payVTy_set hpl hpj hvs⟩
  have hnvc : ∀ q, nv ≠ .cont q := fun q h => by simp [nv] at h
  have hwoff : ∀ S : Nat → Prop, ¬ S c → WritesOff S (s.store g) σ' := fun S hS =>
    ⟨[.payload (.cell c) x j], rfl, fun l hl => by
      simp only [List.mem_singleton] at hl; subst hl
      refine ⟨fun c' hc'' => ?_, fun i f h => by simp [Loc.root] at h⟩
      simp only [Loc.root, Loc.cell.injEq] at hc''; subst hc''; exact hS⟩
  -- the context stays realized: the enum keeps its type and variant
  have hnotRef0 : ∀ r', Γ.ent m = some (.ref r') → False := fun r' h => by
    obtain ⟨u, hu⟩ := real_ent_ref hreal.real h
    rw [Ctx.entTy_of_ent h] at hty
    simp only [Entry.ty?, Option.some.injEq] at hty
    rw [hu] at hty; cases hty
  have hentm : Γr.ent m = Γ.ent m := by
    obtain ⟨e, he, -⟩ := Option.bind_eq_some_iff.mp hty
    obtain ⟨b', hb', hab⟩ := (hpk.ent).1 _ he
    rcases hab with rfl | ⟨r0, rfl, -⟩
    · rw [hb', he]
    · exact (hnotRef0 r0 he).elim
  have hnotRef : ∀ r', Γr.ent m = some (.ref r') → False := fun r' h =>
    hnotRef0 r' (hentm ▸ h)
  have htyr : Ctx.entTy Γr m = some (.enum ty) := by
    unfold Ctx.entTy; rw [hentm]; exact hty
  -- a live shared borrow of `Γr` reaches no local `b` writes through, so it is not rooted there
  have hnloc : ∀ n r', Γr.ent n = some (.ref r') → r'.mu = false → OsLive Γr.length r'.os →
      Node.loc m ∉ r'.os := by
    intro n r' hn hmu' hol' hmo
    obtain ⟨a, -, hab⟩ := (hkr.ent).2 _ hn
    have hany := (hab.1 r' rfl hol'.1).2 hmu'
    rw [List.any_eq_false] at hany
    exact hany _ (Ctx.reachF_self Γ Γ.length r'.os hmo) (by simp [hlm])
  have hw' : ∀ c' < w, σ'.cells[c']? = (s.store g).cells[c']? := fun c' hc'' =>
    hoth c' fun h' => by subst h'; omega
  have hrealW : RealW p C σ' Γk env w := realW_le hle (RealW.mk'
    (real_write_cell hO hI hK hoth (entryReal_write_enum hcell hval hc' hnvT) hrr.real)
    (cellRooted_write hc' hoth henv.1 hce rfl (fun _ => rfl) (fun _ _ => rfl)
      (fun n e' h => ⟨e', h, fun r h' => ⟨r, h'⟩⟩) (fun r' h => (hnotRef r' h).elim)
      (fun r' h => (hnotRef r' h).elim) rfl rfl hI
      (fun r' h => (hnotRef r' h).elim) (fun r' h => (hnotRef r' h).elim)
      (fun r' h => (hnotRef r' h).elim) rfl
      (fun _ _ _ _ _ _ _ _ _ _ _ h => VarOK.of_variant hcell hval hc' hoth h)
      (fun n r' c0 cell0 v1 _ hn hmu' hol' hce' hcell0 hv1 hfz =>
        asg_frozenOK_write (ws := [.payload (.cell c) x j]) rfl
          (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; rfl) hoth rfl
          (fun l1 ep1 hv1' hr1 => asg_root_ne henv.1 hwc hce
            (hrr.ext n r' c0 cell0 v1 hn hce' hcell0 hv1)
            (fun _ _ _ _ => real_ent_ref hrr.real hn) hol' (hnloc n r' hn hmu' hol') l1 ep1 false
            hv1' hr1) hfz)
      (fun _ _ h => by rw [Ctx.entTy_of_ent h] at htyr; simp [Entry.ty?] at htyr)
      (fun _ => ShKeep.of_cells (ws := [.payload (.cell c) x j]) rfl rfl
        fun y hy => by simp only [List.mem_singleton] at hy; subst hy; rfl) hrr.rooted)
    (cellsExt_write hc' hoth henv.1 hce rfl (fun _ => rfl) (fun _ _ => rfl)
      (fun r' h => (hnotRef r' h).elim) hO hI hw'
      (hops_grow_of hO rfl) (hwoff _ (by omega)) (fun r' h => (hnotRef r' h).elim) hrr.ext))
  have hag : StoreAgreeW p (· < w) (s.store g) σ' :=
    ⟨fun c' h => hoth c' (by omega), hO, hI, fun c' cl h => by
      by_cases he : c' = c
      · subst he
        change s.cells[c']? = some cl at h
        rw [hcell'] at h; cases h
        exact ⟨_, hc', .inr (.inr ⟨nv, rfl, ⟨⟨hlin, hnd⟩, holdsBox_of_vty hnvT⟩, hnvc⟩)⟩
      · exact ⟨cl, by rw [hoth c' he]; exact h, .inl rfl⟩,
      fun o ob h => ⟨ob, h, id, id⟩, rfl, fun _ _ => ⟨fun _ _ h => h, fun _ _ _ h => h⟩,
      hwoff _ (by omega)⟩
  -- the binder's borrow records no instance (`muInst`: a payload of a cell is no handler state)
  have hep : ep.inst = [] := by
    have hir := hreal.rooted.muInst nb r cb cellb _ hnb hmu hbb hcb hvb
    refine List.eq_nil_iff_forall_not_mem.mpr fun ⟨a, b'⟩ hab => ?_
    obtain ⟨-, f, hf⟩ := hir _ _ _ rfl a b' hab
    simp [Loc.root] at hf
  -- the machine: `*b` walks `b`'s cell to the payload, whose enum takes the value
  simp only [retFrame, place, hlb]
  rw [wp_bind, wp_bind, wp_pure, wp_pure]
  dsimp only
  rw [wp_bind]
  unfold writeLoc walkTo
  rw [wp_bind, wp_bind]
  refine wp_walk_payload1 hcb hliveb (fun _ h => nomatch h) hvb hep hcell hlive hval hj ?_
  rw [wp_bind]
  refine wp_frozenAt zoneCalm_clear_through ?_
  rw [wp_pure, wp_bind]
  simp only [slotVal]
  refine wp_locVal_payload hcell hlive hval hj ?_
  rw [wp_bind]
  simp only [naAccess]
  rw [wp_modify, naOK_write (s := { s with k := k }) (l := .payload (.cell c) x j) (hmeet rfl hwc),
    wp_bind]
  simp only [setSlot, locVal]
  rw [wp_bind, wp_bind]
  refine wp_cellAt c fun cell' hc2 => ?_
  change s.cells[c]? = some cell' at hc2
  rw [hcell'] at hc2; cases hc2
  simp only [hlive, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [wp_pure]
  simp only [hval]
  refine wp_modifyCell c _ ?_
  rw [wp_bind]
  simp only [stampWrite]
  rw [wp_modify]
  refine wp_dropped (g := g) p _ pv hwf.prog (dropOK_of_scalar hpvs) ?_
  rw [wp_pure]
  refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γk, env, .unit, [], ab, w, n, hrealW, henv,
    by show w ≤ cells'.length; omega, hnI,
    FinOK.le hle ((FinOK.gle (asg_gle_killShared (p := p) Γ _ hret)).2 hfb), ValW.of_vty trivial rfl,
    kty_monoW (D := fun _ => False) ⟨hag.widen fun _ _ h => h.elim, InstsAgreeE.of_eq rfl⟩
      (PresKeep.of_insts rfl)
      (fun _ h => h.elim) (fun _ h => h.elim)
      (PendFz.of_noPend (fun f hf => hps.1 f (by rw [hk]; exact hf)) hps.2.1) hk2⟩, ?_, ?_,
    hwf.frozen, hwf.noalias, hwf.acts.mono rfl (NaKeep.of_insts rfl rfl),
    hwf.nabnd.pop0 hk rfl (NaFw.cell rfl (fun cell' k h => by
        change s.cells[c]? = some cell' at h
        rw [hcell'] at h; cases h; rw [hval]; exact fun he => by cases he)
      (fun cell' k h => by
        change (upd s.cells c fun z => { z with val := some nv })[c]? = some cell' at h
        rw [getElem?_upd_eq, hcell'] at h; cases h
        exact fun he => hnvc k (Option.some.inj he)) rfl rfl)
      (by simp [Frame.params?]) fun _ h => h,
    hps.frames (pop := [_]) (push := []) (base := k) hk rfl (by simp)
      (hps.head_of_pop (pop := [_]) hk (by simp)) rfl⟩
  · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
    have h1 : (cellObjs cells').count o + 0 = (cellObjs s.cells).count o + 0 := by
      have := count_cellObjs_upd o s.cells c (fun z => { z with val := some nv }) cell hcell
      simpa [cellValObjs, hval, valObjs, nv] using this
    show (modeObjs (Mode.ret Value.unit) ++ cellObjs cells' ++ k.flatMap frameObjs ++
      contsObjs s.conts ++ instObjs s.insts).count o ≤ (modeObjs s.mode ++ cellObjs s.cells ++
      s.k.flatMap frameObjs ++ contsObjs s.conts ++ instObjs s.insts).count o
    simp only [hm, hk, modeObjs, valObjs, frameObjs, List.flatMap_cons, List.count_append,
      List.nil_append] at h1 ⊢
    omega
  · refine inv_pop (s := s) (push := []) rfl hm hk rfl (by simp [liveFree]) (by simp)
      (by rintro x (hx | ⟨g, hg, -⟩) <;> simp_all [modeCaps]) ⟨rfl, fun c' cl q h hq _ => ?_,
        fun c' cl q h hq => ?_, by show s.cells.length ≤ cells'.length; omega, rfl,
        fun _ ob h => ⟨ob, h, rfl⟩⟩
      (fun _ _ _ h => nomatch h) (by simp) hwf.scope
    · have he : c' ≠ c := by
        rintro rfl; rw [hcell'] at h; cases h; rw [hval] at hq; cases hq
      show cells'[c']? = _
      rw [getElem?_upd_ne _ _ he]; exact h
    · have he : c' ≠ c := by
        rintro rfl
        change cells'[c']? = some cl at h
        rw [getElem?_upd_eq, hcell'] at h; cases h; exact hnvc q (Option.some.inj hq)
      change cells'[c']? = some cl at h
      rw [getElem?_upd_ne _ _ he] at h
      exact ⟨cl, h, rfl⟩

/-- A live rooted borrow into a field's payload names the field's variant at a `self` level bound
to its instance (step 6d, `FPayRoot`). -/
private theorem valRooted_fpayV {σ : Store} {Γ : Ctx} {env : Env} {v : Value} {t : Ty}
    {os : List Node} (hv : ValRooted p σ Γ env v t os) {u : Ty} {i : Nat} {f x : String}
    {j : Nat} {ep : Access} {wr : Bool} (hvl : v = .ref (.payload (.field i f) x j) ep wr)
    (ht : t = .ref u)
    (hl : OsLive Γ.length os) :
    ∃ m hn own, Γ.ent m = some (.selfS hn own) ∧ envAt env m = some (.selfInst i) ∧
      Node.variant m (some f) ∈ os := by
  rcases hv _ ep u hvl ht hl with (⟨_, _, -, -, hc, -⟩ | ⟨_, _, _, _, _, -, -, hc, -⟩ |
    ⟨_, _, _, -, -, hc, -⟩ | ⟨_, _, _, _, _, -, -, hc, -⟩ |
    ⟨m, i', hn, own, f', x', j', en, ⟨-, -, hvm⟩, h2, hl', h4, -⟩) | ⟨-, c, hc⟩ |
    ⟨-, -, ⟨c, x, j, hc⟩, -⟩
  · cases hc
  · cases hc
  · cases hc
  · cases hc
  · simp only [Loc.payload.injEq, Loc.field.injEq] at hl'; obtain ⟨⟨rfl, rfl⟩, -, -⟩ := hl'
    exact ⟨m, hn, own, h4, h2, hvm⟩
  · rcases hc with hc | ⟨_, _, hc⟩ <;> cases hc
  · cases hc

/-- A borrow local a kill left alive reaches no node the kill names. -/
private theorem asg_kill_nmem {Γ Γr : Ctx} {bad : Node → Bool} {nd : Node}
    (hk : Γ.kill bad = some Γr) (hb : bad nd = true) {n : Nat} {r : RefE}
    (hn : Γr.ent n = some (.ref r)) (hst : Node.stale ∉ r.os) : nd ∉ r.os := by
  intro hm
  obtain ⟨a, -, hab⟩ := ((Ctx.Pw.killRel Γ bad hk).ent).2 _ hn
  obtain ⟨-, hnb⟩ := hab.1 r rfl hst
  rw [List.any_eq_false] at hnb
  exact hnb _ (Ctx.reachF_self Γ Γ.length r.os hm) hb

/-- A live rooted borrow of a field is of a `self` level its origins name with the field, or an op
result whose origins name the state of a level standing for the instance (`LocRooted`). -/
private theorem valRooted_fieldV {σ : Store} {Γ : Ctx} {env : Env} {v : Value} {t : Ty}
    {os : List Node} (hv : ValRooted p σ Γ env v t os) {u : Ty} {i : Nat} {f : String}
    {ep : Access} {wr : Bool} (hvl : v = .ref (.field i f) ep wr) (ht : t = .ref u)
    (hl : OsLive Γ.length os) :
    (∃ m hn own, Γ.ent m = some (.selfS hn own) ∧ Node.field m f ∈ os) ∨
      ∃ m, Node.state m ∈ os ∧ StRoot σ Γ env m i := by
  rcases hv _ ep u hvl ht hl with (⟨m, c, -, -, hc, -⟩ |
    ⟨m, i', hn, own, f', hm, -, hl', h4, -, -⟩ | ⟨m, j, f', hm, hst, hl', -, -⟩ | hpr) |
    ⟨-, c, hc | ⟨_, _, hc⟩⟩ | ⟨-, -, ⟨c, x, j, hc⟩, -⟩
  · cases hc
  · simp only [Loc.field.injEq] at hl'; obtain ⟨rfl, rfl⟩ := hl'
    exact .inl ⟨m, hn, own, h4, hm.1⟩
  · simp only [Loc.field.injEq] at hl'; obtain ⟨rfl, rfl⟩ := hl'
    exact .inr ⟨m, hm, hst⟩
  · exact absurd hpr (by
      rintro (⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩) <;> cases h)
  · cases hc
  · cases hc
  · cases hc

/-- The write of `self.f` leaves no live borrow local holding field `f` of `self`'s instance or a
payload of it (`Ctx.writtenField`'s kill): one names the field or its variant at the `self` level,
or is an op result naming the state of a level standing for the instance, which is `self`'s (no
capability: `.state` of a non-capability level dies), or in a clause no capability (`SelfFree`),
in `finally` any (every state borrow dies there). -/
private theorem asg_field_liveOff {σ : Store} {Γ Γr : Ctx} {env : Env} {w nS i : Nat}
    {f hn : String} {own : Option (List (String × Bool))}
    (hreal : RealW p C σ Γ env w) (hfs : Γ.find "self" = some (.selfS hn own))
    (hlvS : Γ.lvl "self" = some nS) (hl : lookup env "self" = some (.selfInst i))
    (hret : Γ.kill (Γ.writtenFieldBad nS f) = some Γr) :
    LiveOff σ Γr env (fun j g => j = i ∧ g = f) := by
  have hrr := realW_kill hret hreal
  have hkr := Ctx.Pw.killRel Γ _ hret
  have hentS : Γ.ent nS = some (.selfS hn own) := Ctx.ent_of_find_lvl hfs hlvS
  obtain ⟨nS', b, hlv', -, hb, hlb, -⟩ := real_find_at hreal.real hfs
  rw [hlvS] at hlv'; cases hlv'
  rw [hl] at hlb; cases hlb
  have hself : ∀ m hn' own', Γr.ent m = some (.selfS hn' own') → m = nS := fun m hn' own' hm => by
    obtain ⟨a, ha, hab⟩ := (hkr.ent).2 _ hm
    obtain rfl := hab.2 _ (fun r h => by cases h) rfl
    exact hreal.rooted.selfU m nS hn' hn own' own ha hentS
  intro nb r c cell j g ep wr hnb hol hce hcell hval _ hF
  obtain ⟨rfl, rfl⟩ := hF
  obtain ⟨u, hu⟩ := real_ent_ref hrr.real hnb
  rcases hval with hval | ⟨x, k, hval⟩
  · rcases valRooted_fieldV (hrr.rooted.val nb r c cell _ hnb hce hcell hval) rfl hu hol with
      ⟨m, hn', own', hm, hfm⟩ | ⟨m, hsm, i', hei, hji⟩
    · obtain rfl := hself m hn' own' hm
      exact asg_kill_nmem hret (by simp [Ctx.writtenFieldBad]) hnb hol.1 hfm
    · refine asg_kill_nmem hret ?_ hnb hol.1 hsm
      cases own with
      | some fs => simp [Ctx.writtenFieldBad, hentS, Entry.isFinSelf]
      | none =>
        rcases envInst_bind hei with hc' | hc'
        · obtain ⟨-, hne⟩ := hreal.rooted.free nS hn j hentS hb m i' hc'
          exfalso
          rcases hji with rfl | ⟨-, hen⟩
          · exact hne (.refl _)
          · exact hne hen
        · obtain ⟨e, he, her⟩ := real_envAt hreal.real hc'
          cases e <;> simp only [EntryReal] at her <;> simp [Ctx.writtenFieldBad, he, Entry.isCap]
  · obtain ⟨m, hn', own', hm, -, hvm⟩ :=
      valRooted_fpayV (hrr.rooted.val nb r c cell _ hnb hce hcell hval) rfl hu hol
    obtain rfl := hself m hn' own' hm
    exact asg_kill_nmem hret (by simp [Ctx.writtenFieldBad]) hnb hol.1 hvm

/-- `self.f = v` (step 6d, decision 7842): field `f` of `self`'s instance takes `v`, the write is
logged (`.field i f`, in the footprint `i` of `kty_monoW`), and every borrow reaching the field,
its variant or the state of a level standing for the instance died (`Ctx.writtenField`), so no
live borrow of the writer's context holds the field (`asg_field_liveOff`), nor one below it
(`Avoid`, `liveOff_foot`). -/
private theorem ret_assignField {f : String} {Γk : Ctx} (hwf : WfState p C s) (hps : PendShape s)
    (hm : s.mode = .ret v)
    (hk : s.k = .assign (.selfField f) env :: k) (hreal : RealW p C (s.store g) Γ env w)
    (henv : EnvOK w env) (hw : w ≤ s.cells.length) (hnI : n ≤ s.insts.length)
    (hfb : FinOK Γ env n k) (hv : ValW p (s.store g) Γ env w v T os)
    (hk2 : KTy p C (s.store g) Γk env .unit [] ab w n k)
    (hassign : AssignOK p Γ (.selfField f) T)
    (hle : Ctx.Le p (Ctx.assignTo Γ (.selfField f) os) Γk) :
    WP (retFrame (.assign (.selfField f) env) v) { s with k := k } (Post p C) := by
  obtain ⟨hn', own, hfs, hft, hmd, hom, nS, Γr, hlvS, hret⟩ := hassign
  have hasg : Ctx.assignTo Γ (.selfField f) os = Γr := by simp [Ctx.assignTo, hlvS, hret]
  rw [hasg] at hle
  have hpk : ∀ f ∈ k, ¬ PendRef f := fun f hf => hps.1 f (by rw [hk]; exact hf)
  unfold Ctx.writtenField at hret
  have hrr : RealW p C (s.store g) Γr env w := realW_kill hret hreal
  obtain ⟨i, hl, hsr⟩ := real_find_self hreal.real hfs
  have hLive := asg_field_liveOff (σ := s.store g) hreal hfs hlvS hl hret
  obtain ⟨inst, hd, caps, hi, hkd, hfh, hact, -⟩ := hsr
  change s.insts[i]? = some inst at hi
  obtain ⟨hd', q, hfh', hq, hqn, hqt⟩ := fieldTy_spec hft
  rw [hfh] at hfh'; cases hfh'
  subst hqt hqn
  -- `check₂` writes only a field its handler declares `mut` (`fieldMut`, decision 8234)
  have hmut : MutAt (s.store g) i q.name := fun inst0 hd0 caps0 hi0 hk0 => by
    change s.insts[i]? = some inst0 at hi0
    rw [hi] at hi0; cases hi0; rw [hkd] at hk0; cases hk0
    have h2 := ((Bool.and_eq_true _ _).mp hom).2
    simpa [fieldMut, hfh] using h2
  have hwm : WritesMut (s.store g) (fun j g' => j = i ∧ g' = q.name) := fun _ _ h => by
    obtain ⟨rfl, rfl⟩ := h; exact hmut
  have hfi := hwf.scope.fields i inst hi
  rw [hkd] at hfi
  obtain ⟨n1, n2, n3, n4, n5⟩ := hfi
  have hname : q.name ∈ inst.fields.map (·.1) := by
    rw [n1]; exact List.mem_map_of_mem (f := (·.name)) hq
  have hany : inst.fields.any (·.1 == q.name) = true := by
    obtain ⟨e, he, hen⟩ := List.mem_map.mp hname
    exact List.any_eq_true.mpr ⟨e, he, by simp [hen]⟩
  simp only [retFrame, place, hl]
  rw [wp_bind, wp_pure]
  dsimp only
  rw [wp_bind]
  unfold writeLoc walkTo walk
  rw [wp_bind, wp_bind, wp_bind]
  refine wp_checkRoot_field hi hact hany ?_
  simp only [enterZone, Loc.root]
  rw [wp_bind, wp_pure, wp_pure, wp_bind]
  refine wp_frozenAt (zoneCalm_pastHandle zoneCalm_clear) ?_
  rw [wp_pure, wp_bind]
  simp only [slotVal]
  rw [wp_bind]
  refine wp_instAt i fun inst' hi' => ?_
  change s.insts[i]? = some inst' at hi'
  rw [hi] at hi'; cases hi'
  rw [wp_pure, wp_bind]
  simp only [naAccess]
  rw [wp_modify, naOK_write (s := { s with k := k }) (naOK_meets_field hwf.acts hi hact
    fun h caps hk => .inl (hmut inst h caps hi hk)), wp_bind]
  simp only [setSlot]
  refine wp_modifyInst i _ ?_
  rw [wp_bind]
  simp only [stampWrite]
  rw [wp_modify]
  -- the store after the write: the value is in field `f` of `self`'s instance, the write logged
  let σ' : Store := ⟨s.cells, s.objs, upd s.insts i (setFieldInst q.name (some v)), g, s.conts,
    .field i q.name :: s.writes, s.acts, s.parent, 0 :: s.writeVia⟩
  have hIeq : σ'.insts = upd (s.store g).insts i (setFieldInst q.name (some v)) := rfl
  have hK : ∀ j, InstKeep p (s.store g) σ' j :=
    InstKeep.of_setField hIeq (fun inst' hd' caps' h1 h2 => by
      change s.insts[i]? = some inst' at h1
      rw [hi] at h1; cases h1; rw [hkd] at h2; cases h2
      exact ⟨q, hq, rfl, hmd⟩)
  have hI : InstsLe (s.store g) σ' :=
    instsLe_upd (f := setFieldInst q.name (some v)) (fun _ => rfl) rfl rfl
  have hO : ObjsLe (s.store Ghost.none) σ' :=
    ObjsLe.of_objs rfl (Nat.le_refl _) (by simp [σ', State.store, length_upd])
  have hOg : ObjsLe (s.store g) σ' :=
    ObjsLe.of_objs rfl (Nat.le_refl _) (by simp [σ', State.store, length_upd])
  have hwo : ∀ S : Nat → Prop, WritesOffE S (fun j g' => j = i ∧ g' = q.name) (s.store g) σ' :=
    fun _ => ⟨[.field i q.name], rfl, fun l hl' => by
      simp only [List.mem_singleton] at hl'; subst hl'
      exact ⟨fun c h => by simp [Loc.root] at h, fun j g' h => by
        simp only [Loc.root, Loc.field.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩⟩⟩
  have hag : ∀ S : Nat → Prop,
      StoreAgreeWF p S (fun j g' => j = i ∧ g' = q.name) (s.store g) σ' := fun S =>
    ⟨fun _ _ => rfl, hOg, hI, fun _ cl h => ⟨cl, h, .inl rfl⟩, fun _ ob h => ⟨ob, h, id, id⟩, rfl,
      fun _ _ => ⟨fun _ _ h => h, fun _ _ _ h => h⟩, hwo S⟩
  have hvT : VTy p σ' v q.ty := vty_mono hOg hv.vty
  have hFT : FieldsTy p σ' (setFieldInst q.name (some v) inst) := by
    have hx := fieldsTy_of_fieldInv hwf.scope.fields hO hi
    rw [hwf.prog] at hx
    intro h' caps' hk' f' v' hm
    rw [setFieldInst_kind, hkd] at hk'; cases hk'
    obtain ⟨⟨n0, old0⟩, hm0, he⟩ := List.mem_map.mp hm
    by_cases hng : n0 = q.name
    · subst hng
      simp only [beq_self_eq_true, ite_true, Prod.mk.injEq, Option.some.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨q, hq, rfl, hvT⟩
    · have hb : (n0 == q.name) = false := by simpa using hng
      simp only [hb, Bool.false_eq_true, ite_false, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hx hd caps hkd n0 v' hm0
  have hagE : StoreAgreeWE p (· < w) (· = i) (s.store g) σ' :=
    ⟨(hag _).widen fun _ _ h => ⟨h.1, hwm _ _ h⟩, InstsAgreeE.upd hIeq fun inst' h1 => by
      change s.insts[i]? = some inst' at h1
      rw [hi] at h1; cases h1; exact hFT⟩
  have hrealW : RealW p C σ' Γk env w :=
    realW_le hle (realW_monoW (hag _) (SelfKeep.of_keep hK)
      ⟨fun _ _ _ _ i' _ _ _ _ _ _ _ _ _ => (EntAll.of_upd hIeq (fun _ => rfl)) i',
        fun nb r c cell i' f' x j ep _ hnb hol hce hcell hval hxl => ?_⟩ hrr hLive hwm)
  rotate_left
  · by_cases hif : i' = i ∧ f' = q.name
    · -- a live borrow into the written field's payload died at the write
      exact (hLive nb r c cell i' f' ep hnb hol hce hcell (.inr ⟨x, j, hval⟩) hxl hif).elim
    · intro inst0 hi0
      by_cases hii : i' = i
      · subst hii
        have hf' : f' ≠ q.name := fun h => hif ⟨rfl, h⟩
        change s.insts[i']? = some inst0 at hi0
        rw [hi] at hi0; cases hi0
        refine ⟨setFieldInst q.name (some v) inst, ?_, rfl, .inl (fieldAt_setFieldInst_ne _ _ hf')⟩
        show (upd s.insts i' _)[i']? = _
        rw [getElem?_upd_eq, hi]; rfl
      · refine ⟨inst0, ?_, rfl, .inl rfl⟩
        show (upd s.insts i _)[i']? = _
        rw [getElem?_upd_ne _ _ hii]; exact hi0
  have hpost : WfState p C
      { s with k := k, mode := .ret .unit, insts := upd s.insts i (setFieldInst q.name (some v)),
               writes := .field i q.name :: s.writes, writeVia := 0 :: s.writeVia } := by
    refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γk, env, .unit, [], ab, w, n, hrealW, henv, hw,
      by show n ≤ (upd s.insts i _).length; rw [length_upd]; exact hnI,
      FinOK.le hle ((FinOK.gle (Ctx.GLe.kill (p := p) hret)).2 hfb),
      ValW.of_vty trivial rfl,
      kty_monoW (D := fun _ => False) hagE (PresKeep.of_keep hK) (fun _ h => h.elim)
        (fun j hj => .inl (by subst hj; exact entersEnv_self hl)) (PendFz.of_noPend hpk hps.2.1)
        hk2⟩,
      ?_, ?_, hwf.frozen, hwf.noalias,
      hwf.acts.mono rfl (NaKeep.upd rfl rfl (fun _ => rfl) fun _ hx => hx),
      hwf.nabnd.pop0 hk rfl (NaFw.upd rfl (fun _ => rfl) rfl rfl) (by simp [Frame.params?])
        fun _ h => h,
      hps.frames (pop := [_]) (push := []) (base := k) hk rfl (by simp)
        (hps.head_of_pop (pop := [_]) hk (by simp)) rfl⟩
    · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
      have h1 := count_instObjs_upd o s.insts i (setFieldInst q.name (some v)) inst hi
      have h2 := count_fieldObjs_setField o q.name v inst
        (by rw [n1]; exact n2) hname
      show (modeObjs (Mode.ret Value.unit) ++ cellObjs s.cells ++ k.flatMap frameObjs ++
        contsObjs s.conts ++ instObjs (upd s.insts i _)).count o ≤ (modeObjs s.mode ++
        cellObjs s.cells ++ s.k.flatMap frameObjs ++ contsObjs s.conts ++ instObjs s.insts).count o
      simp only [hm, hk, modeObjs, valObjs, frameObjs, List.flatMap_cons, List.count_append,
        List.nil_append] at h1 h2 ⊢
      omega
    · have ht := inv_setField (g := q.name) (ov := some v) hwf.scope
        (fun inst' h' caps' h1 h2 q' hq' hqg => by
          refine ⟨fun v' hv' => ?_, fun h => nomatch h⟩
          cases hv'
          rw [hi] at h1; cases h1; rw [hkd] at h2; cases h2
          obtain rfl : q' = q := eq_of_nodup_map n2 hq' hq hqg
          rw [hwf.prog]
          refine vty_mono ?_ hv.vty
          exact ObjsLe.of_objs rfl (Nat.le_refl _) (Nat.le_refl _))
        (fun h => nomatch h) (fun h => nomatch h)
      exact inv_pop (s := { s with insts := upd s.insts i (setFieldInst q.name (some v)) })
        (push := []) rfl hm hk rfl (by simp [liveFree]) (by simp)
        (by rintro x (hx | ⟨g, hg, -⟩) <;> simp_all [modeCaps]) (Kept.of_eq rfl rfl)
        (fun _ _ _ h => nomatch h) (by simp) ht
  change WP (match FieldAt inst q.name with
    | some o => dropped "assigned-over value" o
    | none => pure ()) _ _
  cases hfo : FieldAt inst q.name with
  | none => rw [wp_pure, wp_pure]; exact hpost
  | some old =>
    have holdT : VTy p (s.store g) old q.ty := by
      have := n3 q hq old hfo
      rw [hwf.prog] at this
      refine vty_mono ?_ this
      exact ObjsLe.of_objs rfl (Nat.le_refl _) (Nat.le_refl _)
    simp only
    refine wp_dropped (g := g) p _ old hwf.prog (dropOK_of_vty (vty_mono hOg holdT) hmd) ?_
    rw [wp_pure]
    exact hpost

theorem ret_assign {q : Place} {env' : Env} (hwf : WfState p C s) (hps : PendShape s)
    (hm : s.mode = .ret v)
    (hk : s.k = .assign q env' :: k) (hreal : RealW p C (s.store g) Γ env w)
    (henv : EnvOK w env) (hw : w ≤ s.cells.length) (hnI : n ≤ s.insts.length)
    (hfb : FinOK Γ env n k)
    (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.assign q env' :: k)) :
    WP (retFrame (.assign q env') v) { s with k := k } (Post p C) := by
  -- a write of a cell at or above the watermark meets no live activation's referent (`NaBnd`,
  -- `KTy`'s pins): its access note is a no-op
  have hpw : PinWalk (s.store g) s.k w := by rw [hk]; exact kty_pinWalk hkty
  rw [KTy] at hkty
  obtain ⟨rfl, Γk, T2, hk2, hok⟩ := hkty
  obtain ⟨rfl, hassign, hle⟩ := hok (vty_ne_never hv.vty)
  have hpk : ∀ f ∈ k, ¬ PendRef f := fun f hf => hps.1 f (by rw [hk]; exact hf)
  cases q with
  | field _ _ => exact absurd hassign id
  | gen _ _ => exact absurd hassign id
  | deref q' =>
    cases q' with
    | var b => exact ret_assignDeref hwf hps hm hk hreal henv hw hnI hfb hv hk2 hassign hle
    | _ => exact absurd hassign id
  | selfField f => exact ret_assignField hwf hps hm hk hreal henv hw hnI hfb hv hk2 hassign hle
  | var x =>
    -- the cell `x` names, what it holds, and the context once it holds `v`
    obtain ⟨c, cell, hl, hc, hlive, holdT, hmd, hmem, hgx, hRW⟩ : ∃ c cell,
        lookup env' x = some (.cell c) ∧ s.cells[c]? = some cell ∧ cell.live = true ∧
        (∀ old, cell.val = some old → VTy p (s.store g) old T) ∧ md p T = false ∧
        c ∈ cellsOf env' ∧
        (∀ t, Γ.find x = some (.loc t false) → md p t = false) ∧
        ∀ σ' : Store, σ'.cells[c]? = some { cell with val := some v } →
          (∀ c', c' ≠ c → σ'.cells[c']? = (s.store g).cells[c']?) → ObjsLe (s.store g) σ' →
          InstsLe (s.store g) σ' → (∀ j, InstKeep p (s.store g) σ' j) →
          σ'.insts = (s.store g).insts → σ'.gh = (s.store g).gh →
          σ'.writes = [.cell c] ++ (s.store g).writes → WritesOff (· < w) (s.store g) σ' →
          RealW p C σ' (Ctx.assignTo Γ (.var x) os) env' w := by
      rcases hassign with ⟨hfind, hmd, nr, Γr, hlvr, hret⟩ |
        ⟨r, hfind, hrt, hiref, -, hmur, nr, Γr, hlvr, hret⟩ | ⟨hfind, hmd, nr, Γr, hlvr, hret⟩
      · -- an owned local: every borrow of its storage or variant dies, the rest stays
        obtain ⟨c, hl, ⟨cell, hc, hlive, -, hvty, -⟩, hmem⟩ := real_find_loc hreal.real hfind
        have hTc : isCont T = false := by cases T <;> simp_all [md, isCont]
        obtain ⟨nx, b, hlvx, hnx, hb, hl', -⟩ := assign_find_at hreal.real hfind
        rw [hl] at hl'; cases hl'
        have hnr : nr = nx := by rw [hlvx] at hlvr; exact (Option.some.inj hlvr).symm
        subst hnr
        unfold Ctx.written at hret
        refine ⟨c, cell, hl, hc, hlive, fun o h => vty_of_vtyC (hvty o h) hTc, hmd, hmem,
          (fun t h => by rw [hfind] at h; cases h), fun σ' hc' hoth hO hI hK hIns hG hwr hwo => ?_⟩
        show RealW p C σ' (Ctx.assignTo Γ (.var x) os) env' w
        simp only [Ctx.assignTo, hfind, hlvx, Ctx.written, hret, Option.getD_some]
        have hrr : RealW p C (s.store g) Γr env' w := realW_kill hret hreal
        have hnxr : Γr.ent nr = some (.loc T true) := by
          obtain ⟨b', hb', hab⟩ := ((Ctx.Pw.killLe Γ _ hret).ent).1 _ hnx
          rcases hab with rfl | ⟨r', h1, -⟩
          · exact hb'
          · cases h1
        have hfr : Γr.find x = some (.loc T true) :=
          killIn_find (fun r h => by cases h) hret hfind
        have hw' : ∀ c' < w, σ'.cells[c']? = (s.store g).cells[c']? := fun c' hc'' =>
          hoth c' fun h' => by subst h'; exact absurd (henv.2 _ hmem) (Nat.not_le.mpr hc'')
        have hwc : w ≤ c := henv.2 _ hmem
        refine RealW.mk' (real_write hc' hlive hoth hO hI hK (vtyC_of_vty (vty_mono hO hv.vty))
          henv.1 hl hfr hrr.real) (cellRooted_write hc' hoth henv.1 hb rfl (fun _ => rfl)
          (fun _ _ => rfl) (fun n e' h => ⟨e', h, fun r h' => ⟨r, h'⟩⟩)
          (fun r h => by rw [hnxr] at h; cases h)
          (fun r h => by rw [hnxr] at h; cases h) hIns (congrArg Ghost.pairs hG) hI
          (fun r h => by rw [hnxr] at h; cases h) (fun r h => by rw [hnxr] at h; cases h)
          (fun r h => by rw [hnxr] at h; cases h) rfl
          (fun n r c0 cell0 v0 _ hn hol hce hcell hv0 => varOK_write hoth ?_)
          (fun n r c0 cell0 v0 _ hn _ hol hce hcell hv0 hfz0 =>
            asg_frozenOK_write hwr (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; rfl)
              hoth hIns (fun l1 ep1 he1 hr1 => asg_root_ne henv.1 hwc hb
                (hrr.ext n r c0 cell0 v0 hn hce hcell hv0) (fun _ _ _ _ => real_ent_ref hrr.real hn)
                hol (asg_kill_nmem hret (by simp) hn hol.1) l1 ep1 false he1 hr1) hfz0)
          (fun _ _ h => by rw [hnxr] at h; cases h)
          (fun _ => ShKeep.of_cells hIns hwr
            fun y hy => by simp only [List.mem_singleton] at hy; subst hy; rfl) hrr.rooted)
          (cellsExt_write hc' hoth henv.1 hb rfl (fun _ => rfl) (fun _ _ => rfl)
            (fun r h => by rw [hnxr] at h; cases h) hO hI hw'
            (hops_grow_of hO (congrArg Ghost.hops hG)) hwo
            (fun r h => by rw [hnxr] at h; cases h) hrr.ext)
        -- a live borrow local of `Γr` was not killed, so it reaches no `variant nx`: it is
        -- no borrow into `x`'s payloads, whose origins name that node (`PayRoot`)
        intro xv j ep wr he
        subst he
        obtain ⟨u, hu⟩ := real_ent_ref hrr.real hn
        rcases hrr.ext n r c0 cell0 _ hn hce hcell hv0 _ ep u rfl hu hol with
          (⟨m1, c1, -, -, h1, -⟩ | ⟨m1, i1, hn1, own1, f1, -, -, h1, -⟩ |
            ⟨m1, j1, f1, -, -, h1, -⟩ | ⟨m, c1, x1, j1, en1, ⟨-, hvm⟩, hce1, h1, -⟩ |
            ⟨_, _, _, _, _, _, _, _, -, -, h1, -⟩) | ⟨-, hx⟩ | ⟨-, hlt, -⟩
        · cases h1
        · cases h1
        · cases h1
        · cases h1
          have hm := envAt_cell_inj henv.1 hce1 hb
          subst hm
          exact asg_kill_nmem hret (by simp) hn hol.1 hvm
        · simp at h1
        · rw [hu] at hx
          obtain ⟨c', hl', hc', -⟩ := extR_loc hx
          rcases hl' with h | ⟨x', j', h⟩
          · cases h
          · simp only [Loc.payload.injEq, Loc.cell.injEq] at h
            obtain ⟨rfl, -, -⟩ := h
            omega
        · have := hlt _ xv j rfl; omega
      · -- a borrow local: its borrows die, then it holds `v` and borrows what `v`'s origins reach
        by_cases hmuT : ∃ u, T = .refMut u
        · -- a borrow local's type is `&u` (`EntryReal`): `AssignOK` admits no `&mut` value here
          obtain ⟨u, rfl⟩ := hmuT
          obtain ⟨nx, b, -, -, -, -, her⟩ := assign_find_at hreal.real hfind
          cases b <;> simp only [EntryReal] at her
          obtain ⟨⟨u', hu'⟩, -⟩ := her
          rw [hrt] at hu'; cases hu'
        obtain ⟨u, rfl⟩ : ∃ u, T = .ref u := by cases T <;> simp_all [isRefTy]
        have hrr : RealW p C (s.store g) Γr env' w := realW_kill hret hreal
        have hvr : ValW p (s.store g) Γr env' w v (.ref u) os :=
          ValW.pw (Ctx.Pw.killIn Γ _ hret) hrr hv
        obtain ⟨r1, hfind1, hr1t, hr1m⟩ :
            ∃ r1, Γr.find x = some (.ref r1) ∧ r1.ty = r.ty ∧ r1.mu = r.mu := by
          rcases asg_killIn_find_ref hret hfind with h | h
          · exact ⟨r, h, rfl, rfl⟩
          · exact ⟨r.kill, h, rfl, rfl⟩
        rw [← hr1t] at hrt; rw [← hr1m] at hmur
        obtain ⟨nx, b, hlv, hnx, hb, hl, her⟩ := assign_find_at hrr.real hfind1
        have hlvx : Γ.lvl x = some nx := by
          rw [← Ctx.lvl_of_names (Ctx.GLe.names (Ctx.GLe.kill (p := p) hret))]; exact hlv
        have hnr : nr = nx := by rw [hlvx] at hlvr; exact (Option.some.inj hlvr).symm
        subst hnr
        cases b <;> simp only [EntryReal] at her
        rename_i c
        obtain ⟨-, cell, hc, hlive, hsome, hvty, -⟩ := her
        rw [hrt] at hvty
        refine ⟨c, cell, hl, hc, hlive, fun o h => vty_of_vtyC (hvty o h) rfl, rfl,
          lookup_cell_mem hl, (fun t h => by rw [hfind] at h; cases h),
          fun σ' hc' hoth hO hI hK hIns hG hwr hwo => ?_⟩
        show RealW p C σ' (Ctx.assignTo Γ (.var x) os) env' w
        simp only [Ctx.assignTo, hfind, hlvx, hret, Option.getD_some]
        have hent := setOs_ent (os := os) hlv
        have hlen : (Γr.setOs x os).length = Γr.length :=
          Ctx.GLe.length (Ctx.GLe.setOs (p := p) x os Γr)
        have hty : ∀ n, Ctx.entTy (Γr.setOs x os) n = Ctx.entTy Γr n := fun n => by
          unfold Ctx.entTy; rw [hent n]; split
          · subst_vars; rw [hnx]; rfl
          · rfl
        have hmux : ∀ r', (Γr.setOs x os).ent nr = some (.ref r') →
            ∃ r0, Γr.ent nr = some (.ref r0) ∧ r0.mu = r'.mu := fun r' h => by
          rw [hent nr, ite_eq_left rfl, hnx] at h; cases h; exact ⟨r1, hnx, rfl⟩
        have hmuS : ∀ m r', (Γr.setOs x os).ent m = some (.ref r') →
            ∃ r0, Γr.ent m = some (.ref r0) ∧ r0.mu = r'.mu := fun m r' hm' => by
          by_cases hmn : m = nr
          · subst hmn; exact hmux r' hm'
          · exact ⟨r', by rw [hent m, ite_eq_right hmn] at hm'; exact hm', rfl⟩
        have hinst : ∀ m i, envInst env' m = some i → (Γr.setOs x os).ent m = Γr.ent m :=
          fun m i hm' => by
            rw [hent m, ite_eq_right fun h' => by subst h'; simp [envInst, hb] at hm']
        have hw' : ∀ c' < w, σ'.cells[c']? = (s.store g).cells[c']? := fun c' hc'' =>
          hoth c' fun h' => by
            subst h'; exact absurd (henv.2 _ (lookup_cell_mem hl)) (Nat.not_le.mpr hc'')
        have hwc : w ≤ c := henv.2 _ (lookup_cell_mem hl)
        have htyr : Ctx.entTy Γr nr = some (.ref u) := by
          rw [Ctx.entTy_of_ent hnx, ← hrt]; rfl
        refine RealW.mk' (real_write_ref hc' hlive hoth hO hI hK
          (by rw [hrt]; exact vtyC_of_vty (vty_mono hO hv.vty)) (by rw [hrt]; rfl) henv.1 hl hfind1
          hrr.real) (cellRooted_write hc' hoth henv.1 hb hlen hty
          (fun n hn => by rw [hent n, ite_eq_right hn]) (fun n e' h => ?_) hmux (fun r' h => ?_)
          hIns (congrArg Ghost.pairs hG) hI (fun r' h hol => ?_)
          (fun r' h hm' => by
            rw [hent nr, ite_eq_left rfl, hnx] at h; cases h
            simp [hmur] at hm')
          (fun r' h hm' => by
            rw [hent nr, ite_eq_left rfl, hnx] at h; cases h
            simp [hmur] at hm')
          (by unfold Ctx.keyAt; rw [hent nr, ite_eq_left rfl, hnx]; rfl)
          (fun n r0 c0 cell0 v0 _ hn hol hce hcell hv0 => varOK_write hoth (not_payload_of_ref
            henv.1 henv.2 hnx (by rw [hrt]; rfl) hb (hrr.ext n r0 c0 cell0 v0 hn hce hcell hv0)
            (fun _ _ _ _ => real_ent_ref hrr.real hn) hol))
          (fun n r0 c0 cell0 v0 _ hn _ hol hce hcell hv0 hfz0 =>
            asg_frozenOK_write hwr (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; rfl)
              hoth hIns (fun l1 ep1 he1 hr1 => asg_root_ne henv.1 hwc hb
                (hrr.ext n r0 c0 cell0 v0 hn hce hcell hv0) (fun _ _ _ _ => real_ent_ref hrr.real hn)
                hol (asg_kill_nmem hret (by simp) hn hol.1) l1 ep1 false he1 hr1) hfz0)
          (fun _ _ h => by rw [hent nr, ite_eq_left rfl, hnx] at h; cases h)
          (fun _ => ShKeep.of_cells hIns hwr
            fun y hy => by simp only [List.mem_singleton] at hy; subst hy; rfl) hrr.rooted)
          (cellsExt_write hc' hoth henv.1 hb hlen hty (fun n hn => by rw [hent n, ite_eq_right hn])
            hmux hO hI hw' (hops_grow_of hO (congrArg Ghost.hops hG)) hwo
            (fun r' h => by
              rw [hent nr, ite_eq_left rfl, hnx] at h; cases h
              show ValExt p _ _ _ env' v r1.ty os
              rw [hrt]
              exact valExt_congr hlen hty hinst hmuS
                (hvr.ext.mono hO hI hw' (hops_grow_of hO (congrArg Ghost.hops hG)) hwo)) hrr.ext)
        · rw [hent n] at h
          split at h
          · subst_vars; rw [hnx] at h; cases h
            exact ⟨_, hnx, fun r0 _ => ⟨_, rfl⟩⟩
          · exact ⟨e', h, fun r0 h0 => ⟨r0, h0 ▸ rfl⟩⟩
        · rw [hent nr, ite_eq_left rfl, hnx] at h; cases h
          show ValRooted p _ _ env' v r1.ty os
          rw [hrt]
          exact valRooted_congr hlen hty hinst hmuS (hvr.rooted.mono hI)
        · rw [hent nr, ite_eq_left rfl, hnx] at h; cases h
          have hol' : OsLive Γr.length os := by rw [← hlen]; exact hol
          have hep := hvr.epoch hol'
          have hep := hep rfl
          refine ⟨fun i f ep _ e hx' => ?_,
            VarOK.of_cells (fun c1 x j ep wr e => hoth c1 ?_) hep.2.1,
            FVarOK.mono (fun _ _ _ _ _ _ _ hx' => ⟨by simpa [Excl, hIns] using hx',
              (FldAll.of_insts hIns) _ _⟩) hep.2.2.1,
            hep.2.2.2.1.mono fun _ hx' => by unfold Excl at hx' ⊢; rw [hIns]; exact hx',
            asg_frozenOK_write hwr (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; rfl)
              hoth hIns (fun l1 ep1 he1 hr1 => asg_root_ne_ty henv.1 hwc hb htyr hvr.ext hol'
                l1 ep1 false he1 hr1) hep.2.2.2.2.1, hep.2.2.2.2.2.1,
            hep.2.2.2.2.2.2.mono (ShKeep.of_cells hIns hwr
              fun y hy => by simp only [List.mem_singleton] at hy; subst hy; rfl)⟩
          · unfold Excl at hx'; rw [hIns] at hx' ⊢; exact hep.1 i f ep e hx'
          · rintro rfl
            exact not_payload_of_ref henv.1 henv.2 hnx (by rw [hrt]; rfl) hb hvr.ext
              (vty_ref_ty hvr.vty rfl) hol' x j ep wr e
      · -- a moved local: every borrow of its old value or variant dies, and it owns `v` (`reinit`)
        obtain ⟨c, hl, ⟨cell, hc, hlive, -, hvty, -⟩, hmem⟩ := real_find_loc hreal.real hfind
        have hTc : isCont T = false := by cases T <;> simp_all [md, isCont]
        obtain ⟨nx, b, hlvx, hnx, hb, hl', -⟩ := assign_find_at hreal.real hfind
        rw [hl] at hl'; cases hl'
        have hnr : nr = nx := by rw [hlvx] at hlvr; exact (Option.some.inj hlvr).symm
        subst hnr
        obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.mp hret
        refine ⟨c, cell, hl, hc, hlive, fun o h => vty_of_vtyC (hvty o h) hTc, hmd, hmem,
          (fun t h => by rw [hfind] at h; cases h; exact hmd),
          fun σ' hc' hoth hO hI hK' hIns hG hwr hwo => ?_⟩
        show RealW p C σ' (Ctx.assignTo Γ (.var x) os) env' w
        simp only [Ctx.assignTo, hfind, hlvx, Ctx.reinit, hK, Option.map_some, Option.getD_some]
        have hrr : RealW p C (s.store g) K env' w := realW_kill hK hreal
        have hnxK : K.ent nr = some (.loc T false) := by
          obtain ⟨b', hb', hab⟩ := ((Ctx.Pw.killLe Γ _ hK).ent).1 _ hnx
          rcases hab with rfl | ⟨r', h1, -⟩
          · exact hb'
          · cases h1
        have hfK : K.find x = some (.loc T false) :=
          killIn_find (fun r h => by cases h) hK hfind
        have hlvK : K.lvl x = some nr := by
          rw [Ctx.lvl_of_names (Ctx.GLe.names (Ctx.GLe.kill (p := p) hK)), hlvx]
        have hent := reown_ent hlvK
        have hnxr : (K.reown x).ent nr = some (.loc T true) := by
          rw [hent nr, ite_eq_left rfl, hnxK]; rfl
        have hlen : (K.reown x).length = K.length := Ctx.reown_length x K
        have hty : ∀ n, Ctx.entTy (K.reown x) n = Ctx.entTy K n := fun n => by
          unfold Ctx.entTy; rw [hent n]; split
          · subst_vars; rw [hnxK]; rfl
          · rfl
        have hw' : ∀ c' < w, σ'.cells[c']? = (s.store g).cells[c']? := fun c' hc'' =>
          hoth c' fun h' => by subst h'; exact absurd (henv.2 _ hmem) (Nat.not_le.mpr hc'')
        have hwc : w ≤ c := henv.2 _ hmem
        refine RealW.mk' (real_write_reown hc' hlive hoth hO hI hK' (vtyC_of_vty (vty_mono hO hv.vty))
          henv.1 hl hfK hrr.real) (cellRooted_write hc' hoth henv.1 hb hlen hty
          (fun n hn => by rw [hent n, ite_eq_right hn]) (fun n e' h => ?_)
          (fun r h => by rw [hnxr] at h; cases h)
          (fun r h => by rw [hnxr] at h; cases h) hIns (congrArg Ghost.pairs hG) hI
          (fun r h => by rw [hnxr] at h; cases h) (fun r h => by rw [hnxr] at h; cases h)
          (fun r h => by rw [hnxr] at h; cases h)
          (by unfold Ctx.keyAt; rw [hent nr, ite_eq_left rfl, hnxK]; rfl)
          (fun n r c0 cell0 v0 _ hn hol hce hcell hv0 => varOK_write hoth ?_)
          (fun n r c0 cell0 v0 _ hn _ hol hce hcell hv0 hfz0 =>
            asg_frozenOK_write hwr (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; rfl)
              hoth hIns (fun l1 ep1 he1 hr1 => asg_root_ne henv.1 hwc hb
                (hrr.ext n r c0 cell0 v0 hn hce hcell hv0) (fun _ _ _ _ => real_ent_ref hrr.real hn)
                hol (asg_kill_nmem hK (by simp) hn hol.1) l1 ep1 false he1 hr1) hfz0)
          (fun _ _ h => by rw [hnxr] at h; cases h)
          (fun _ => ShKeep.of_cells hIns hwr
            fun y hy => by simp only [List.mem_singleton] at hy; subst hy; rfl) hrr.rooted)
          (cellsExt_write hc' hoth henv.1 hb hlen hty (fun n hn => by rw [hent n, ite_eq_right hn])
            (fun r h => by rw [hnxr] at h; cases h) hO hI hw'
            (hops_grow_of hO (congrArg Ghost.hops hG)) hwo
            (fun r h => by rw [hnxr] at h; cases h) hrr.ext)
        · rw [hent n] at h
          split at h
          · subst_vars; rw [hnxK] at h; cases h
            exact ⟨_, hnxK, fun r0 h0 => by cases h0⟩
          · exact ⟨e', h, fun r0 h0 => ⟨r0, h0 ▸ rfl⟩⟩
        -- a live borrow local of `K` was not killed, so it reaches no `variant nx`: it is no
        -- borrow into `x`'s payloads, whose origins name that node
        intro xv j ep wr he
        subst he
        obtain ⟨u, hu⟩ := real_ent_ref hrr.real hn
        rcases hrr.ext n r c0 cell0 _ hn hce hcell hv0 _ ep u rfl hu hol with
          (⟨m1, c1, -, -, h1, -⟩ | ⟨m1, i1, hn1, own1, f1, -, -, h1, -⟩ |
            ⟨m1, j1, f1, -, -, h1, -⟩ | ⟨m, c1, x1, j1, en1, ⟨-, hvm⟩, hce1, h1, -⟩ |
            ⟨_, _, _, _, _, _, _, _, -, -, h1, -⟩) | ⟨-, hx⟩ | ⟨-, hlt, -⟩
        · cases h1
        · cases h1
        · cases h1
        · cases h1
          have hm := envAt_cell_inj henv.1 hce1 hb
          subst hm
          exact asg_kill_nmem hK (by simp) hn hol.1 hvm
        · simp at h1
        · rw [hu] at hx
          obtain ⟨c', hl', hc', -⟩ := extR_loc hx
          rcases hl' with h | ⟨x', j', h⟩
          · cases h
          · simp only [Loc.payload.injEq, Loc.cell.injEq] at h
            obtain ⟨rfl, -, -⟩ := h
            omega
        · have := hlt _ xv j rfl; omega
    simp only [retFrame, place, hl]
    rw [wp_bind, wp_pure]
    dsimp only
    rw [wp_bind]
    unfold writeLoc
    rw [wp_bind]
    refine wp_walkTo_cells (z := .clear) (.zero hc hlive) rfl (fun _ h => nomatch h) ?_
    dsimp only
    rw [wp_bind]
    simp only [slotVal]
    rw [wp_bind]
    refine wp_cellAt c fun cell' hc' => ?_
    change s.cells[c]? = some cell' at hc'
    rw [hc] at hc'; cases hc'
    have hwc : w ≤ c := henv.2 c hmem
    rw [wp_pure, wp_bind]
    simp only [naAccess]
    rw [wp_modify, naOK_write (s := { s with k := k }) (l := .cell c)
      (naBnd_meets_cell hwf.nabnd rfl rfl hpw rfl hwc), wp_bind]
    simp only [setSlot]
    refine wp_modifyCell c _ ?_
    rw [wp_bind]
    simp only [stampWrite]
    rw [wp_modify]
    -- the store after the write: the value is in `x`'s cell, logged, the old one (if any) dropped
    let cells' := upd s.cells c fun y => { y with val := some v }
    let σ' : Store := ⟨cells', s.objs, s.insts, g, s.conts, .cell c :: s.writes, s.acts, s.parent,
      0 :: s.writeVia⟩
    have hc' : σ'.cells[c]? = some { cell with val := some v } := by
      show (upd s.cells c _)[c]? = _
      rw [getElem?_upd_eq, hc]; rfl
    have hoth : ∀ c', c' ≠ c → σ'.cells[c']? = (s.store g).cells[c']? := fun c' h => by
      show (upd s.cells c _)[c']? = _
      rw [getElem?_upd_ne _ _ h]; rfl
    have hlen : cells'.length = s.cells.length := length_upd _ _ _
    have hO : ObjsLe (s.store g) σ' :=
      ObjsLe.of_objs rfl (by show s.cells.length ≤ cells'.length; omega) (Nat.le_refl _)
    have hI : InstsLe (s.store g) σ' := InstsLe.of_eq rfl rfl
    have hK : ∀ j, InstKeep p (s.store g) σ' j := InstKeep.of_insts rfl
    have hvc : ∀ q, v ≠ .cont q := vty_ne_cont hv.vty
    have hwoff : WritesOff (· < w) (s.store g) σ' :=
      ⟨[.cell c], rfl, fun l hl' => by
        simp only [List.mem_singleton] at hl'; subst hl'
        refine ⟨fun c' hc'' => ?_, fun i f h => by simp [Loc.root] at h⟩
        simp only [Loc.root, Loc.cell.injEq] at hc''; subst hc''; omega⟩
    have hag : StoreAgreeW p (· < w) (s.store g) σ' :=
      ⟨fun c' h => hoth c' (by omega), hO, hI, fun c' cl h => by
        by_cases he : c' = c
        · subst he
          change s.cells[c']? = some cl at h
          rw [hc] at h; cases h
          exact ⟨_, hc', .inr (.inr ⟨v, rfl, dropOK_of_vty (vty_mono hO hv.vty) hmd, hvc⟩)⟩
        · exact ⟨cl, by rw [hoth c' he]; exact h, .inl rfl⟩,
        fun o ob h => ⟨ob, h, id, id⟩, rfl, fun _ _ => ⟨fun _ _ h => h, fun _ _ _ h => h⟩,
        hwoff⟩
    have hrealW : RealW p C σ' Γk env' w :=
      realW_le hle (hRW σ' hc' hoth hO hI hK rfl rfl rfl hwoff)
    have hpost : WfState p C
        { s with k := k, mode := .ret .unit, cells := cells',
                 writes := .cell c :: s.writes, writeVia := 0 :: s.writeVia } := by
      refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γk, env', .unit, [], ab, w, n, hrealW, henv,
        by show w ≤ cells'.length; omega, hnI,
        FinOK.le hle ((FinOK.gle (Ctx.GLe.assignTo_var (p := p) Γ x os hgx)).2 hfb),
        ValW.of_vty trivial rfl,
        kty_monoW (D := fun _ => False) ⟨hag.widen fun _ _ h => h.elim, InstsAgreeE.of_eq rfl⟩
          (PresKeep.of_insts rfl)
          (fun _ h => h.elim) (fun _ h => h.elim) (PendFz.of_noPend hpk hps.2.1) hk2⟩, ?_, ?_,
        hwf.frozen, hwf.noalias, hwf.acts.mono rfl (NaKeep.of_insts rfl rfl),
        hwf.nabnd.pop0 hk rfl (NaFw.cell rfl (fun cell' q h he => by
            change s.cells[c]? = some cell' at h
            rw [hc] at h; cases h; exact vty_ne_cont (holdT _ he) q rfl)
          (fun cell' q h he => by
            change cells'[c]? = some cell' at h
            rw [getElem?_upd_eq, hc] at h; cases h
            exact hvc q (Option.some.inj he)) rfl rfl)
          (by simp [Frame.params?]) fun _ h => h,
        hps.frames (pop := [_]) (push := []) (base := k) hk rfl (by simp)
          (hps.head_of_pop (pop := [_]) hk (by simp)) rfl⟩
      · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
        have h1 : (cellObjs cells').count o + (cellValObjs cell).count o =
            (cellObjs s.cells).count o + (valObjs v).count o := by
          have := count_cellObjs_upd o s.cells c (fun y => { y with val := some v }) cell hc
          simpa [cellValObjs] using this
        show (modeObjs (Mode.ret Value.unit) ++ cellObjs cells' ++ k.flatMap frameObjs ++
          contsObjs s.conts ++ instObjs s.insts).count o ≤ (modeObjs s.mode ++ cellObjs s.cells ++
          s.k.flatMap frameObjs ++ contsObjs s.conts ++ instObjs s.insts).count o
        simp only [hm, hk, modeObjs, valObjs, frameObjs, List.flatMap_cons, List.count_append,
          List.nil_append] at h1 ⊢
        omega
      · refine inv_pop (s := s) (push := []) rfl hm hk rfl (by simp [liveFree]) (by simp)
          (by rintro x (hx | ⟨g, hg, -⟩) <;> simp_all [modeCaps]) ⟨rfl, fun c' cl q h hq _ => ?_,
            fun c' cl q h hq => ?_, by show s.cells.length ≤ cells'.length; omega, rfl,
            fun _ ob h => ⟨ob, h, rfl⟩⟩
          (fun _ _ _ h => nomatch h) (by simp) hwf.scope
        · have he : c' ≠ c := by
            rintro rfl; rw [hc] at h; cases h; exact vty_ne_cont (holdT _ hq) q rfl
          show cells'[c']? = _
          rw [getElem?_upd_ne _ _ he]; exact h
        · have he : c' ≠ c := by
            rintro rfl
            change cells'[c']? = some cl at h
            rw [getElem?_upd_eq, hc] at h; cases h; cases hq; exact hvc q rfl
          change cells'[c']? = some cl at h
          rw [getElem?_upd_ne _ _ he] at h
          exact ⟨cl, h, rfl⟩
    cases hov : cell.val with
    | none => dsimp only; rw [wp_pure]; exact hpost
    | some old =>
      dsimp only
      refine wp_dropped (g := g) p _ old hwf.prog
        (dropOK_of_vty (vty_mono hO (holdT old hov)) hmd) ?_
      rw [wp_pure]
      exact hpost

end KW.Soundness
