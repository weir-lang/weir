/-
F1, struct fields as plain data (docs/research/cert-reach.md §3–§4): the eval-mode steps of a
literal with fields (`eval_fieldLit`) and of a copy field read (`eval_readField`), and the ret-mode
step of the frame destroying what is left of a struct's fields (`ret_destroyList`).
-/
module

public import KW.Soundness.StepEvalCall
public import KW.Soundness.StepRet
public import KW.Soundness.StepEvalLoc

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert} {g : Ghost}

private theorem find?_of_findIdx? {α : Type} {l : List α} {q : α → Bool} {i : Nat}
    (h : l.findIdx? q = some i) : l.find? q = l[i]? := by
  obtain ⟨hi, hp, hlt⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  rw [List.getElem?_eq_getElem hi, List.find?_eq_some_iff_getElem]
  exact ⟨hp, i, hi, rfl, fun j hj => by simpa using hlt j hj⟩

/-- The slots `literalSlots` finds for the fields `fs` name, every name once, are distinct
indices of `sd`'s fields, whose types are those `litTys` gave in written order. -/
private theorem slots_spec (sd : StructDecl) : ∀ (fs : List (String × Nat)) (slots : List Nat)
    (ts : List Ty),
    fs.map (fun f => sd.fields.findIdx? (·.name == f.1)) = slots.map some →
    fs.mapM (fun f => (sd.fields.find? (·.name == f.1)).map (·.ty)) = some ts →
    (fs.map (·.1)).Nodup →
    slots.length = fs.length ∧ slots.Nodup ∧ (∀ j ∈ slots, j < sd.fields.length) ∧
      ts = slots.filterMap fun j => (sd.fields[j]?).map (·.ty)
  | [], slots, ts, h1, h2, _ => by
    cases slots with
    | nil => simp_all
    | cons => simp at h1
  | f :: fs, slots, ts, h1, h2, hnd => by
    cases slots with
    | nil => simp at h1
    | cons i slots =>
      simp only [List.map_cons, List.cons.injEq] at h1
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h2
      obtain ⟨a, ha, ts', hts', h⟩ := h2
      cases h
      simp only [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨ih1, ih2, ih3, ih4⟩ := slots_spec sd fs slots ts' h1.2 hts' hnd.2
      obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h1.1
      rw [find?_of_findIdx? h1.1, List.getElem?_eq_getElem hlt] at ha
      simp only [Option.map_some, Option.some.injEq] at ha
      refine ⟨by simp [ih1], List.nodup_cons.2 ⟨fun hm => ?_, ih2⟩, ?_, ?_⟩
      · have hm' : some i ∈ fs.map (fun f => sd.fields.findIdx? (·.name == f.1)) := by
          rw [h1.2]; exact List.mem_map_of_mem hm
        obtain ⟨f', hf', he⟩ := List.mem_map.1 hm'
        obtain ⟨hlt', hp', -⟩ := List.findIdx?_eq_some_iff_getElem.1 he
        simp only [beq_iff_eq] at hp hp'
        exact hnd.1 (List.mem_map.2 ⟨f', hf', by rw [← hp', hp]⟩)
      · intro j hj
        rcases List.mem_cons.1 hj with rfl | hj
        · exact hlt
        · exact ih3 j hj
      · simp [List.getElem?_eq_getElem hlt, ha, ih4]

private theorem wp_slotsLoop {s : State} (sd : StructDecl) :
    ∀ (fs : List (String × Nat)) (acc : List Nat) (Q : List Nat → State → Prop),
    (∀ js, fs.map (fun f => sd.fields.findIdx? (·.name == f.1)) = js.map some → Q (acc ++ js) s) →
    WP (forIn fs acc fun x (a : List Nat) =>
      match List.findIdx? (fun x_1 => x_1.name == x.fst) sd.fields with
      | some j =>
        if a.contains j = true then do
          ill (toString "field `" ++ toString x.fst ++ toString "` is given twice")
          pure (ForInStep.yield (a ++ [j]))
        else pure (ForInStep.yield (a ++ [j]))
      | _ => do
        ill (toString "`" ++ toString sd.name ++ toString "` has no field `" ++ toString x.fst ++
          toString "`")
        pure (ForInStep.yield a)) s Q
  | [], acc, Q, h => by simpa [wp_pure] using h [] rfl
  | f :: fs, acc, Q, h => by
    rw [List.forIn_cons, wp_bind]
    split
    · rename_i j hj
      split
      · rw [wp_bind]; exact wp_ill _
      · rw [wp_pure]
        exact wp_slotsLoop sd fs (acc ++ [j]) Q fun js hjs => by
          simpa using h (j :: js) (by simp [hj, hjs])
    · rw [wp_bind]; exact wp_ill _

/-- `literalSlots` changes nothing; if it completes, each field `fs` names has its slot. -/
private theorem wp_literalSlots {s : State} {Q : List Nat → State → Prop} (sd : StructDecl)
    (fs : List (String × Nat))
    (h : ∀ slots, fs.map (fun f => sd.fields.findIdx? (·.name == f.1)) = slots.map some →
      Q slots s) :
    WP (literalSlots sd fs) s Q := by
  unfold literalSlots
  rw [wp_bind]
  refine wp_slotsLoop sd fs [] _ fun js hjs => ?_
  simp only [List.nil_append]
  split
  · rw [wp_bind]; exact wp_ill _
  · exact h _ (by simpa using hjs)

private theorem objs_le_append {a b new : List Obj} (h : b = a ++ new) :
    ∀ (o : Nat) (ob : Obj), a[o]? = some ob → ∃ ob' : Obj, b[o]? = some ob' ∧ ob'.ty = ob.ty :=
  fun _ ob hob => ⟨ob, by
    rw [h, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hob).1]; exact hob, rfl⟩

mutual
private theorem dataVTy_monoF {σ σ' : Store}
    (hσ : ∀ (o : Nat) (ob : Obj), σ.objs[o]? = some ob → ∃ ob' : Obj, σ'.objs[o]? = some ob' ∧ ob'.ty = ob.ty) :
    ∀ (v : Value) (t : Ty), DataVTy p σ v t → DataVTy p σ' v t
  | .obj o, t, h => by
    cases t <;> simp only [DataVTy] at h ⊢
    obtain ⟨ob, h1, h2⟩ := h
    obtain ⟨ob', h1', h2'⟩ := hσ o ob h1
    exact ⟨ob', h1', h2'.trans h2⟩
  | .fobj o fs, t, h => by
    cases t <;> simp only [DataVTy] at h ⊢
    obtain ⟨ob, sd, h1, h2, h3, h4, h5⟩ := h
    obtain ⟨ob', h1', h2'⟩ := hσ o ob h1
    exact ⟨ob', sd, h1', h2'.trans h2, h3, h4, fieldsVTy_monoF hσ fs _ h5⟩
  | .enum .., t, h => by cases t <;> simp only [DataVTy] at h ⊢; exact h
  | .unit, t, h | .int _, t, h | .bool _, t, h | .str _, t, h => by
    cases t <;> simp only [DataVTy] at h ⊢
  | .ref .., t, h | .cont _, t, h | .queue _, t, h | .box _, t, h | .gen .., t, h => by
    cases t <;> simp only [DataVTy] at h
private theorem fieldsVTy_monoF {σ σ' : Store}
    (hσ : ∀ (o : Nat) (ob : Obj), σ.objs[o]? = some ob → ∃ ob' : Obj, σ'.objs[o]? = some ob' ∧ ob'.ty = ob.ty) :
    ∀ (fs : List (Option Value)) (ts : List Ty), FieldsVTy p σ fs ts → FieldsVTy p σ' fs ts
  | [], ts, h => by cases ts <;> simp only [FieldsVTy] at h ⊢
  | none :: fs, ts, h => by cases ts <;> simp only [FieldsVTy] at h
  | some v :: fs, ts, h => by
    cases ts with
    | nil => simp only [FieldsVTy] at h
    | cons t ts =>
      simp only [FieldsVTy] at h ⊢
      exact ⟨dataVTy_monoF hσ v t h.1, fieldsVTy_monoF hσ fs ts h.2⟩
end

/-- What a copy of field data yields: fresh live objects appended, a value of the same type
holding exactly some of them, each once. -/
private def CopyOut (s s' : State) (new : List Obj) (objs : List Nat) : Prop :=
  s' = { s with objs := s.objs ++ new } ∧ (∀ ob ∈ new, ob.destroyed = false) ∧ objs.Nodup ∧
    ∀ o ∈ objs, s.objs.length ≤ o ∧ o < s.objs.length + new.length

mutual
private theorem wp_copyV_dataF : ∀ (v : Value) {t : Ty} {s : State} {Q : Value → State → Prop},
    DataVTy p (s.store g) v t →
    (∀ v' new s', CopyOut s s' new (valObjs v') → DataVTy p (s'.store g) v' t → Q v' s') →
    WP (copyV v) s Q
  | .obj o, t, s, Q, hd, h => by
    cases t <;> simp only [DataVTy] at hd
    obtain ⟨ob, hob, hty⟩ := hd
    simp only [copyV]
    rw [wp_bind]
    refine wp_objAt o fun ob' hob' => ?_
    rw [wp_bind]
    refine wp_newObj _ ?_
    rw [wp_pure]
    have hob2 : s.objs[o]? = some ob := hob
    rw [hob2] at hob'; cases hob'
    refine h _ [⟨ob.ty, false, false, none⟩] _ ⟨rfl, by simp, by simp [valObjs], by simp [valObjs]⟩ ?_
    simp only [DataVTy]
    exact ⟨⟨ob.ty, false, false, none⟩, by simp [State.store], hty⟩
  | .fobj o fs, t, s, Q, hd, h => by
    cases t <;> simp only [DataVTy] at hd
    obtain ⟨ob, sd, hob, hty, hsd, hdr, hfs⟩ := hd
    simp only [copyV]
    rw [wp_bind]
    refine wp_objAt o fun ob' hob' => ?_
    rw [wp_bind]
    refine wp_newObj _ ?_
    rw [wp_bind]
    have hob2 : s.objs[o]? = some ob := hob
    rw [hob2] at hob'; cases hob'
    refine wp_copyPs_dataF fs (fieldsVTy_monoF (objs_le_append rfl) fs _ hfs)
      fun fs' new s' ⟨hs', hnew, hnd, hrg⟩ hfs' => ?_
    rw [wp_pure]
    refine h _ (⟨ob.ty, false, false, none⟩ :: new) s'
      ⟨by rw [hs']; simp, by simpa using hnew, ?_, ?_⟩ ?_
    · simp only [valObjs, List.nodup_cons]
      refine ⟨fun hm => ?_, hnd⟩
      have := (hrg _ hm).1
      simp only [List.length_append, List.length_singleton] at this
      omega
    · intro o' ho'
      simp only [valObjs, List.mem_cons] at ho'
      rcases ho' with rfl | ho'
      · simp
      · have := hrg o' ho'
        simp at this ⊢
        omega
    · simp only [DataVTy]
      refine ⟨⟨ob.ty, false, false, none⟩, sd, ?_, hty, hsd, hdr, hfs'⟩
      rw [hs']
      simp [State.store]
  | .enum ty x ps, t, s, Q, hd, h => by
    cases t <;> simp only [DataVTy] at hd
    have hf := flatPs_of_payVTy hd.2.2.2.choose_spec.choose_spec.2.2.2
    rw [copyV_enum_flat hf, wp_pure]
    refine h _ [] s ⟨by simp, by simp, by simp [valObjs], by simp [valObjs]⟩ ?_
    simp only [DataVTy]
    exact hd
  | .unit, t, s, Q, hd, h | .int _, t, s, Q, hd, h | .bool _, t, s, Q, hd, h
  | .str _, t, s, Q, hd, h => by
    simp only [copyV, wp_pure]
    exact h _ [] s ⟨by simp, by simp, by simp [valObjs], by simp [valObjs]⟩ hd
  | .ref .., t, _, _, hd, _ | .cont _, t, _, _, hd, _ | .queue _, t, _, _, hd, _
  | .box _, t, _, _, hd, _ | .gen .., t, _, _, hd, _ => by
    cases t <;> simp only [DataVTy] at hd
private theorem wp_copyPs_dataF : ∀ (fs : List (Option Value)) {ts : List Ty} {s : State}
    {Q : List (Option Value) → State → Prop},
    FieldsVTy p (s.store g) fs ts →
    (∀ fs' new s', CopyOut s s' new (slotObjs fs') → FieldsVTy p (s'.store g) fs' ts → Q fs' s') →
    WP (copyPs fs) s Q
  | [], ts, s, Q, hd, h => by
    cases ts <;> simp only [FieldsVTy] at hd
    simp only [copyPs, wp_pure]
    exact h [] [] s ⟨by simp, by simp, by simp [slotObjs], by simp [slotObjs]⟩ (by simp [FieldsVTy])
  | none :: fs, ts, _, _, hd, _ => by cases ts <;> simp only [FieldsVTy] at hd
  | some v :: fs, ts, s, Q, hd, h => by
    cases ts with
    | nil => simp only [FieldsVTy] at hd
    | cons t ts =>
      simp only [FieldsVTy] at hd
      simp only [copyPs]
      rw [wp_bind]
      refine wp_copyV_dataF v hd.1 fun v' new1 s1 ⟨hs1, hn1, hnd1, hr1⟩ hv' => ?_
      rw [wp_bind]
      have hle1 : ∀ (o : Nat) (ob : Obj), (s.store g).objs[o]? = some ob →
          ∃ ob' : Obj, (s1.store g).objs[o]? = some ob' ∧ ob'.ty = ob.ty :=
        objs_le_append (new := new1) (by rw [hs1]; rfl)
      refine wp_copyPs_dataF fs (fieldsVTy_monoF hle1 fs _ hd.2)
        fun fs' new2 s2 ⟨hs2, hn2, hnd2, hr2⟩ hfs' => ?_
      rw [wp_pure]
      have hl1 : s1.objs.length = s.objs.length + new1.length := by rw [hs1]; simp
      refine h _ (new1 ++ new2) s2 ⟨by rw [hs2, hs1]; simp, ?_, ?_, ?_⟩ ?_
      · intro ob hob
        rcases List.mem_append.1 hob with hob | hob
        · exact hn1 ob hob
        · exact hn2 ob hob
      · simp only [slotObjs]
        refine List.nodup_append.2 ⟨hnd1, hnd2, fun a ha b hb hab => ?_⟩
        have := (hr1 a ha).2
        have := (hr2 b hb).1
        omega
      · intro o' ho'
        simp only [slotObjs, List.mem_append] at ho'
        rcases ho' with ho' | ho'
        · have := hr1 o' ho'; simp; omega
        · have := hr2 o' ho'; simp; omega
      · simp only [FieldsVTy]
        exact ⟨dataVTy_monoF (objs_le_append (by rw [hs2]; rfl)) v' t hv', hfs'⟩
end

private theorem vty_of_data {σ : Store} {v : Value} {t : Ty} (h : DataVTy p σ v t) : VTy p σ v t := by
  cases v <;> cases t <;> simp only [VTy, DataVTy] at h ⊢ <;> exact h

private theorem data_of_vty {σ : Store} {v : Value} {n : String} (h : VTy p σ v (.struct n)) :
    DataVTy p σ v (.struct n) := by
  cases v <;> simp only [VTy, DataVTy] at h ⊢ <;> exact h

private theorem cellReal_owned_false {σ : Store} {c : Nat} {t : Ty} (ht : ∀ v, ¬ VTyC p σ v t)
    (h : CellReal p σ c t true) : False := by
  obtain ⟨cell, -, -, hs, hv, -⟩ := h
  obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp (hs rfl)
  exact ht v (hv v hv')

private theorem regionLive_real {σ : Store} {Γ : Ctx} {env : Env} (hr : Real p C σ Γ env)
    (r : String) : Γ.regionLive r = false := by
  unfold Ctx.regionLive
  rw [List.any_eq_false]
  intro n _ h
  simp only [Bool.and_eq_true] at h
  have h2 := h.2
  unfold Ctx.ownerAt at h2
  split at h2
  · rename_i r' he
    obtain ⟨b, -, hb⟩ := real_ent hr he
    cases b <;> simp only [EntryReal] at hb
    exact cellReal_owned_false (fun v hv => by cases v <;> simp [VTyC, VTy] at hv) hb
  · rename_i r' he
    obtain ⟨b, -, hb⟩ := real_ent hr he
    cases b <;> simp only [EntryReal] at hb
    exact cellReal_owned_false (fun v hv => by cases v <;> simp [VTyC, VTy] at hv) hb
  · cases h2

private theorem structAt_real {σ : Store} {Γ : Ctx} {env : Env} {x : String} {t : Ty} {o : Bool}
    {n : String} (hr : Real p C σ Γ env) (hf : Γ.find x = some (.loc t o))
    (h : Γ.structAt o t = some n) : t = .struct n ∧ o = true := by
  obtain ⟨c, -, hc, -⟩ := real_find_loc hr hf
  cases t with
  | struct m =>
    cases o <;> simp [Ctx.structAt] at h
    exact ⟨by rw [h], rfl⟩
  | box t1 =>
    cases o <;> simp [Ctx.structAt] at h
    exact (cellReal_owned_false (fun v hv => by cases v <;> simp [VTyC, VTy] at hv) hc).elim
  | rbox r t1 =>
    cases o <;> simp [Ctx.structAt] at h
    exact (cellReal_owned_false (fun v hv => by cases v <;> simp [VTyC, VTy] at hv) hc).elim
  | rref r t1 =>
    simp only [Ctx.structAt, regionLive_real hr r] at h
    cases h
  | _ => simp [Ctx.structAt] at h

private theorem placeStruct_hasGen {Γ : Ctx} : ∀ (q : Place) {n : String},
    placeStruct p Γ q = some n → q.hasGen = false
  | .var _, _, _ => rfl
  | .selfField _, _, _ => rfl
  | .deref (.var _), _, _ => rfl
  | .deref (.selfField _), _, h | .deref (.deref _), _, h | .deref (.field ..), _, h
  | .deref (.gen ..), _, h => by simp [placeStruct] at h
  | .field q _, _, h => by
    simp only [placeStruct, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, -⟩ := h
    simp only [Place.hasGen]
    exact placeStruct_hasGen q hm
  | .gen .., _, h => by simp [placeStruct] at h

/-- Every object a value holds is a live one. -/
private def Alive (s : State) (v : Value) : Prop :=
  ∀ o ∈ valObjs v, ∃ ob, s.objs[o]? = some ob ∧ ob.destroyed = false

/-- Location `L`, rooted at a cell, is read as `mv` says without changing the state: its value
`v` if `mv = some v`, else every read of it stops ill-formed. -/
private def Reads (s : State) (L : Loc) (mv : Option Value) : Prop :=
  (∃ c, L.root = .cell c) ∧
  (∀ Q : Option Value → State → Prop, (∀ v, mv = some v → Q (some v) s) → WP (locVal L) s Q) ∧
  (∀ Q : Option Value → State → Prop, (∀ v, mv = some v → Q (some v) s) → WP (slotVal L) s Q) ∧
  (∀ Q : Unit → State → Prop, (mv.isSome → Q () s) → WP (checkRoot L) s Q)

private theorem reads_cell {s : State} {c : Nat} {cell : Cell} {v : Value}
    (hc : s.cells[c]? = some cell) (hl : cell.live = true) (hv : cell.val = some v) :
    Reads s (.cell c) (some v) := by
  refine ⟨⟨c, rfl⟩, fun Q h => ?_, fun Q h => ?_, fun Q h => wp_checkRoot_cell hc hl (h rfl)⟩
  · simp only [locVal]
    rw [wp_bind]
    refine wp_cellAt c fun cell' hc' => ?_
    rw [hc] at hc'; cases hc'
    simp only [hl, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [wp_pure, hv]
    exact h v rfl
  · simp only [slotVal]
    rw [wp_bind]
    refine wp_cellAt c fun cell' hc' => ?_
    rw [hc] at hc'; cases hc'
    rw [wp_pure, hv]
    exact h v rfl

private theorem fieldsVTy_get {σ : Store} : ∀ {fs : List (Option Value)} {ts : List Ty} {j : Nat}
    {t : Ty}, FieldsVTy p σ fs ts → ts[j]? = some t → ∃ v, fs[j]? = some (some v) ∧ DataVTy p σ v t
  | [], [], _, _, _, h => by simp at h
  | some v :: _, _ :: _, 0, _, h, hj => by
    simp only [FieldsVTy] at h; simp at hj; subst hj; exact ⟨v, rfl, h.1⟩
  | some _ :: _, _ :: _, _ + 1, _, h, hj => by
    simp only [FieldsVTy] at h; simp at hj; simpa using fieldsVTy_get h.2 hj
  | [], _ :: _, _, _, h, _ | none :: _, _, _, _, h, _ | some _ :: _, [], _, _, h, _ => by
    simp [FieldsVTy] at h

private theorem slotObjs_mem : ∀ {fs : List (Option Value)} {j : Nat} {v : Value},
    fs[j]? = some (some v) → ∀ o ∈ valObjs v, o ∈ slotObjs fs
  | some _ :: _, 0, _, h, o, ho => by simp at h; subst h; simp [slotObjs, ho]
  | some _ :: _, _ + 1, _, h, o, ho => by simp at h; simp [slotObjs, slotObjs_mem h o ho]
  | none :: _, 0, _, h, _, _ => by simp at h
  | none :: _, _ + 1, _, h, o, ho => by simp at h; simp [slotObjs, slotObjs_mem h o ho]
  | [], _, _, h, _, _ => by simp at h

private theorem findIdx?_of_find? {α : Type} {l : List α} {q : α → Bool} {b : α}
    (h : l.find? q = some b) : ∃ i, l.findIdx? q = some i ∧ l[i]? = some b := by
  obtain ⟨hb, i, hi, hib, hlt⟩ := List.find?_eq_some_iff_getElem.1 h
  exact ⟨i, List.findIdx?_eq_some_iff_getElem.2 ⟨hi, by rw [hib]; exact hb,
    fun j hj => by simpa using hlt j hj⟩, by rw [List.getElem?_eq_getElem hi, hib]⟩

private theorem reads_of_locVal {s : State} {L : Loc} {f : String} {mv : Option Value} {c : Nat}
    (hroot : L.root = .cell c)
    (h : ∀ Q : Option Value → State → Prop, (∀ v, mv = some v → Q (some v) s) →
      WP (locVal (.member L f)) s Q) :
    Reads s (.member L f) mv := by
  refine ⟨⟨c, by simpa [Loc.root] using hroot⟩, h, fun Q hq => by simp only [slotVal]; exact h Q hq,
    fun Q hq => ?_⟩
  simp only [checkRoot]
  rw [show discard (locVal (.member L f)) =
    (locVal (.member L f) >>= fun _ => pure PUnit.unit) from rfl, wp_bind]
  exact h _ fun v hv => by rw [wp_pure]; exact hq (by simp [hv])

/-- A field step from a location read as a struct of `n`: the field's slot, read as a value of the
field's type, or ill-formed. -/
private theorem reads_member {s : State} {L : Loc} {mv : Option Value} {n f : String} {t' : Ty}
    (hp : s.prog = p) (hr : Reads s L mv)
    (hd : ∀ v, mv = some v → DataVTy p (s.store g) v (.struct n) ∧ Alive s v)
    (hft : structFieldTy p n f = some t') :
    ∃ mv', Reads s (.member L f) mv' ∧
      ∀ v', mv' = some v' → DataVTy p (s.store g) v' t' ∧ Alive s v' := by
  obtain ⟨⟨c, hroot⟩, hloc, -, -⟩ := hr
  cases mv with
  | none =>
    refine ⟨none, reads_of_locVal hroot fun Q _ => ?_, fun _ h => nomatch h⟩
    simp only [locVal]
    rw [wp_bind]
    exact hloc _ fun v hv => nomatch hv
  | some v =>
    obtain ⟨hdv, hal⟩ := hd v rfl
    cases v with
    | obj o =>
      refine ⟨none, reads_of_locVal hroot fun Q _ => ?_, fun _ h => nomatch h⟩
      simp only [locVal]
      rw [wp_bind]
      refine hloc _ fun v hv => ?_
      cases hv
      simp only [showV]
      rw [wp_bind, wp_bind, wp_get, wp_pure]
      exact wp_ill _
    | fobj o fs =>
      simp only [DataVTy] at hdv
      obtain ⟨ob, sd, hob, hty, hsd, -, hfs⟩ := hdv
      have hob' : s.objs[o]? = some ob := hob
      obtain ⟨ob2, hob2, hdes⟩ := hal o (by simp [valObjs])
      rw [hob'] at hob2; cases hob2
      simp only [structFieldTy, hsd, Option.bind_some, Option.map_eq_some_iff] at hft
      obtain ⟨fd, hfd, rfl⟩ := hft
      obtain ⟨j, hj, hfj⟩ := findIdx?_of_find? hfd
      obtain ⟨v', hv', hdv'⟩ := fieldsVTy_get (j := j) (t := fd.ty) hfs (by simp [hfj])
      refine ⟨some v', reads_of_locVal hroot fun Q hq => ?_, fun v'' h => ?_⟩
      · simp only [locVal]
        rw [wp_bind]
        refine hloc _ fun v hv => ?_
        cases hv
        simp only
        rw [wp_bind]
        unfold checkObj
        rw [wp_bind]
        refine wp_objAt o fun ob' h' => ?_
        rw [hob'] at h'; cases h'
        simp only [hdes, Bool.false_eq_true, ite_false]
        rw [wp_pure, wp_bind]
        unfold fieldIdx
        rw [wp_bind]
        refine wp_objAt o fun ob' h' => ?_
        rw [hob'] at h'; cases h'
        simp only [wp_bind, wp_get, hp, hty, hsd, Option.bind_some, hj, wp_pure, hv']
        exact hq v' rfl
      · cases h
        exact ⟨hdv', fun o' ho' => hal o' (by
          simp only [valObjs, List.mem_cons]; exact .inr (slotObjs_mem hv' o' ho'))⟩
    | _ => simp only [DataVTy] at hdv

private theorem alive_of_cell {s : State} {c : Nat} {cell : Cell} {v : Value} (hobj : ObjInv s)
    (hc : s.cells[c]? = some cell) (hv : cell.val = some v) : Alive s v := fun o ho =>
  hobj.2 o (by
    simp only [heldObjs, cellObjs, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inr ⟨cell, List.mem_of_getElem? hc, by simp [cellValObjs, hv, ho]⟩))))

/-- A field step `q.f` from a place `q` read as a struct of `m`, whose field `f` is of type `t'`:
the field's slot, read as a value of `t'`, or ill-formed. -/
private theorem wp_place_field {s : State} {env : Env} {q : Place} {m f : String} {t' : Ty}
    (hp : s.prog = p) (hft : structFieldTy p m f = some t')
    (hq : ∀ Q : Loc × Nat × Zone → State → Prop, (∀ L mv, Reads s L mv →
      (∀ v, mv = some v → DataVTy p (s.store g) v (.struct m) ∧ Alive s v) → Q (L, 0, .clear) s) →
      WP (place env q) s Q)
    {Q : Loc × Nat × Zone → State → Prop}
    (h : ∀ L mv, Reads s (.member L f) mv →
      (∀ v, mv = some v → DataVTy p (s.store g) v t' ∧ Alive s v) → Q (.member L f, 0, .clear) s) :
    WP (place env (.field q f)) s Q := by
  simp only [place]
  rw [wp_bind]
  refine hq _ fun L mv hr hd => ?_
  obtain ⟨mv', hr', hd'⟩ := reads_member hp hr hd hft
  obtain ⟨⟨c, hroot⟩, -, hslot, hchk⟩ := hr
  simp only [walk]
  rw [wp_bind, wp_bind]
  refine hchk _ fun _ => ?_
  simp only [enterZone, hroot, autoDeref, wp_bind, wp_pure, wp_get]
  refine hslot _ fun v hv => ?_
  obtain ⟨hdv, -⟩ := hd v hv
  cases v <;> simp only [DataVTy] at hdv <;> (simp only [wp_pure]; exact h L mv' hr' hd')

private theorem wp_place_struct {s : State} {Γ : Ctx} {env : Env} (hp : s.prog = p)
    (hreal : Real p C (s.store g) Γ env) (hobj : ObjInv s) :
    ∀ (q : Place) (sn : String) {Q : Loc × Nat × Zone → State → Prop}, placeStruct p Γ q = some sn →
      (∀ L mv, Reads s L mv →
        (∀ v, mv = some v → DataVTy p (s.store g) v (.struct sn) ∧ Alive s v) →
          Q (L, 0, .clear) s) →
      WP (place env q) s Q
  | .var x, sn, Q, hps, h => by
    simp only [placeStruct] at hps
    split at hps
    · rename_i t o hf
      obtain ⟨rfl, rfl⟩ := structAt_real hreal hf hps
      obtain ⟨c, hl, ⟨cell, hc, hlive, hsome, hvty, -⟩, -⟩ := real_find_loc hreal hf
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsome rfl)
      have hc' : s.cells[c]? = some cell := hc
      simp only [place, hl]
      rw [wp_pure]
      refine h _ (some v) (reads_cell hc' hlive hv) fun v' hv' => ?_
      cases hv'
      exact ⟨data_of_vty (vty_of_vtyC (hvty v hv) rfl), alive_of_cell hobj hc' hv⟩
    · cases hps
  | .deref (.var x), sn, Q, hps, _ => by
    simp only [placeStruct] at hps
    split at hps
    · cases hps
    · rename_i t o hnt hf
      obtain ⟨rfl, rfl⟩ := structAt_real hreal hf hps
      exact (hnt _ rfl).elim
    · cases hps
  | .field q f, sn, Q, hps, h => by
    simp only [placeStruct, Option.bind_eq_some_iff] at hps
    obtain ⟨m, hm, hfs⟩ := hps
    split at hfs
    · rename_i n' hft
      cases hfs
      exact wp_place_field hp hft (fun Q' h' => wp_place_struct hp hreal hobj q m hm h')
        fun L mv hr hd => h _ mv hr hd
    · cases hfs
  | .deref (.selfField _), _, _, hps, _ | .deref (.deref _), _, _, hps, _
  | .deref (.field ..), _, _, hps, _ | .deref (.gen ..), _, _, hps, _ | .selfField _, _, _, hps, _
  | .gen .., _, _, hps, _ => by simp [placeStruct] at hps

private theorem wp_copyable_data {s : State} {v : Value} {t : Ty} {Q : Bool → State → Prop}
    (hp : s.prog = p) (hd : DataVTy p (s.store g) v t) (hc : copyTy p t = true) (h : Q true s) :
    WP (copyable v) s Q := by
  have hvt := vty_of_data hd
  cases v with
  | obj o =>
    cases t <;> simp only [DataVTy] at hd
    obtain ⟨ob, hob, hty⟩ := hd
    simp only [copyable]
    rw [wp_bind, wp_get, wp_bind]
    refine wp_objAt o fun ob' h' => ?_
    rw [show s.objs[o]? = some ob from hob] at h'; cases h'
    simp only [copyTy] at hc
    rw [wp_pure, hp, hty, hc]
    exact h
  | fobj o fs =>
    cases t <;> simp only [DataVTy] at hd
    obtain ⟨ob, sd, hob, hty, -⟩ := hd
    simp only [copyable]
    rw [wp_bind, wp_get, wp_bind]
    refine wp_objAt o fun ob' h' => ?_
    rw [show s.objs[o]? = some ob from hob] at h'; cases h'
    simp only [copyTy] at hc
    rw [wp_pure, hp, hty, hc]
    exact h
  | enum ty x ps =>
    cases t <;> simp only [DataVTy] at hd
    have hf := flatPs_of_payVTy hd.2.2.2.choose_spec.choose_spec.2.2.2
    simp only [copyable, copyablePs_flat hf, pure_bind, Bool.and_true]
    rw [wp_bind, wp_get, wp_pure]
    cases hb : (findEnum s.prog ty).any (·.copy)
    · rw [hp] at hb; rw [copyTy_of_enum_false hvt hb] at hc; cases hc
    · exact h
  | unit | int _ | bool _ | str _ => simp only [copyable]; exact h
  | _ => cases t <;> simp only [DataVTy] at hd

private theorem objInv_copy {s s' : State} {v : Value} {new : List Obj} (h : ObjInv s)
    (hheld : heldObjs s' = valObjs v ++ heldObjs s) (hobjs : s'.objs = s.objs ++ new)
    (hnew : ∀ ob ∈ new, ob.destroyed = false) (hnd : (valObjs v).Nodup)
    (hrg : ∀ o ∈ valObjs v, s.objs.length ≤ o ∧ o < s.objs.length + new.length) : ObjInv s' := by
  have hlt : ∀ o ∈ heldObjs s, o < s.objs.length := fun o ho => by
    obtain ⟨ob, hob, -⟩ := h.2 o ho; exact (List.getElem?_eq_some_iff.mp hob).1
  unfold ObjInv
  rw [hheld]
  refine ⟨List.nodup_append.2 ⟨hnd, h.1, fun a ha b hb hab => ?_⟩, fun o ho => ?_⟩
  · have := (hrg a ha).1; have := hlt b hb; omega
  · rw [hobjs]
    rcases List.mem_append.1 ho with ho | ho
    · obtain ⟨h1, h2⟩ := hrg o ho
      refine ⟨new[o - s.objs.length]'(by omega), ?_, hnew _ (List.getElem_mem _)⟩
      rw [List.getElem?_append_right h1, List.getElem?_eq_getElem]
    · obtain ⟨ob, hob, hd⟩ := h.2 o ho
      exact ⟨ob, by rw [List.getElem?_append_left (hlt o ho)]; exact hob, hd⟩

private theorem naNote_objs (s : State) (L : Loc) (via : Nat) (wr : Bool) :
    (naNote s L via wr).objs = s.objs := by
  unfold naNote; split <;> rfl

section
variable {s : State} {env : Env} {Γ Γk : Ctx} {o : Out} {w n : Nat} {l : Nat}
  (hwf : WfState p C s) (hmo : modeObjs s.mode = []) (hreal : RealW p C (s.store g) Γ env w)
  (henv : EnvOK w env) (hw : w ≤ s.cells.length) (hnI : n ≤ s.insts.length)
  (hfb : FinOK Γ env n s.k)
  (hle : o.ty ≠ .never → Ctx.Le p o.ctx Γk)
  (hkty : KTy p C (s.store g) Γk env o.ty o.os o.ab w n s.k)
  (habok : AbOK p C (s.store g) o.arr Γ env w n s.k)
  (hcap : ∀ x ∈ envCaps env, x ∈ modeCaps s.mode) (hsus : SusOK (s.store g) Γ env s.k)
include hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus

/-- A literal with fields evaluates its operands in written order (`args` under `Then.struct`),
then builds its object (`thenDo`'s `.struct` arm). Group G10. -/
theorem eval_fieldLit {ln : Nat} {ty : String} {fs : List (String × Nat)} {es : List Expr}
    (hchk : chk p C Γ (.fieldLit ln ty fs es) = some o)
    (hcode : CodeOK p C (s.store g) Γ env s.k (.fieldLit ln ty fs es))
    (hcc : Ctx.Bnd Γ) (hph : ∀ f, s.k.head? = some f → ¬ PendRef f) :
    WP (eval (.fieldLit ln ty fs es) env) { s with line := l } (Post p C) := by
  have hin := codeOK_w4 hcode (fun _ => ⟨by simp [W4.tailInW4m], fun _ => by simp [W4.finTailM]⟩)
  have h1 : (!fs.isEmpty && W4.exprsInW4m (matchOk p) es) = true := by
    simpa only [W4.exprInW4m] using hin.1
  rw [Bool.and_eq_true] at h1
  have hes : W4.exprsInW4m (matchOk p) es = true ∧ SelfOK p Γ (W4.finsInM (matchOk p) · es) ∧
      W4.argsIns (W4.sigOf p) es = true :=
    ⟨h1.2, hin.2.1.mono fun _ h => by simp only [W4.finInM, Bool.and_eq_true] at h; exact h.2,
      by simpa only [W4.argsIn] using hin.2.2⟩
  have hfs : fs ≠ [] := by intro h; simp [h] at h1
  obtain ⟨ts, dead, aos, hts, hargs, hty, hos⟩ := chk_fieldLit_eq hchk
  obtain ⟨sd, hsd, hlit⟩ : ∃ sd, findStruct p ty = some sd ∧ litTys sd fs = some ts := by
    simpa [Option.bind_eq_some_iff] using hts
  unfold litTys at hlit
  split at hlit
  case isFalse => cases hlit
  rename_i hcond
  have hdrop : sd.drop = none := by
    have hm : sd ∈ p.structs := List.mem_of_find?_eq_some (by unfold findStruct at hsd; exact hsd)
    have := (frag_fieldsF hwf.frag hm).1
    simp only [W4.fieldsF, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff,
      Option.isNone_iff_eq_none] at this
    rcases this.2 with h | h
    · exact absurd (List.length_eq_zero_iff.mp (by rw [hcond.2, h]; rfl)) hfs
    · exact h
  have hfst : findStruct ({ s with line := l } : State).prog ty = some sd := by
    rw [show ({ s with line := l } : State).prog = p from hwf.prog]; exact hsd
  simp only [eval]
  rw [wp_bind, wp_get]
  simp only [hfst]
  rw [wp_bind]
  refine wp_literalSlots sd fs fun slots hsl => ?_
  obtain ⟨hlen, hnd, hlt, hts'⟩ := slots_spec sd fs slots ts hsl hlit hcond.1
  have hth : ThenTy p C (s.store g) (.struct ty slots) ts (.struct ty) :=
    ⟨sd, hsd, hdrop, rfl, hlen.trans hcond.2, hnd, hlt, hts'⟩
  have hok := argsOkTs_noRef es
    (thenTy_noRef_ne hwf.frag hth (fun _ _ h => by cases h) fun _ _ h => by cases h)
  refine eval_args_then (hph := hph) hwf hmo hreal henv hw hnI hfb hkty habok hcap hsus hth
    (fun x hx => by simp [thenCaps] at hx) trivial hes hok hcc hargs (fun _ h => h) fun hd =>
      ThenK.of_tgt hle (fun _ _ _ _ h => nomatch h) (Ctx.Le.refl _) trivial
        (fun t' ht' => by simp [ThenTgt] at ht')
        (fun _ => ⟨by simp [hty, hd], Ctx.Le.refl _⟩) (fun _ => by simp [tyOs, isRefTy, hos])
        (fun _ => trivial)

omit hcap hsus in
/-- A copy field read in place (`check₂`'s `fieldRead`): the walk reaches a present field slot of
a live `fobj` (`FieldsVTy`), whose copy is of the field's type. Group G10. -/
theorem eval_readField {ln : Nat} {q : Place} {f : String}
    (hchk : chk p C Γ (.read ln (.field q f)) = some o) :
    WP (eval (.read ln (.field q f)) env) { s with line := l } (Post p C) := by
  obtain ⟨t, hfr, rfl⟩ := chk_readField_eq hchk
  simp only [Out.ab_nil] at hle hkty
  simp only [fieldRead, Option.bind_eq_some_iff] at hfr
  obtain ⟨sn, hps, hfl⟩ := hfr
  obtain ⟨hft, hct⟩ := Option.filter_eq_some_iff.1 hfl
  have hp0 : ({ s with line := l } : State).prog = p := hwf.prog
  have hgen := placeStruct_hasGen q hps
  simp only [eval, readGuarded, Place.hasGen, hgen, Bool.false_eq_true, ite_false]
  rw [wp_bind]
  refine wp_place_field hp0 hft
    (fun Q h => wp_place_struct hp0 hreal.real hwf.objects q sn hps h) fun L mv hr hd => ?_
  obtain ⟨⟨c, hroot⟩, -, hslot, hchk⟩ := hr
  simp only [readLoc, walkTo, walk, wp_bind]
  refine hchk _ fun _ => ?_
  simp only [enterZone, Loc.root] at hroot ⊢
  simp only [hroot, wp_pure, wp_bind]
  refine wp_frozenAt (fun t ht => by simp [Zone.clear] at ht) ?_
  refine hslot _ fun v hv => ?_
  obtain ⟨hdv, -⟩ := hd v hv
  simp only [wp_bind]
  refine wp_copyable_data hp0 hdv hct ?_
  simp only [↓reduceIte, naAccess, wp_bind, wp_modify, Zone.clear]
  refine wp_copyV_dataF (g := g) v (dataVTy_monoF (fun o ob h => ⟨ob, by
      simpa [State.store, naNote_objs] using h, rfl⟩) v t hdv)
    fun v' new s' ⟨hs', hnew, hnd, hrg⟩ hdv' => ?_
  subst hs'
  rw [naNote_objs]
  refine post_naNote_read_objs ?_
  rw [naNote_objs] at hrg
  have hne : t ≠ .never := fun h => by subst h; cases v' <;> simp [DataVTy] at hdv'
  have hnr : isRefTy t = false := by
    cases t <;> simp only [isRefTy] <;> cases v' <;> simp [DataVTy] at hdv'
  have hag : StoreAgree (fun _ => True) (s.store g) ⟨s.cells, s.objs ++ new, s.insts, g, s.conts,
      s.writes, s.acts, s.parent, s.writeVia⟩ :=
    storeAgree_objs_appendL _ _ _ _ _ new
  refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γk, env, t, [], false, w, n,
    realW_le (hle hne) (realW_mono (hag.weaken fun _ _ => trivial)
      (SelfKeep.of_insts rfl) (FldAll.of_insts rfl).ref hreal), henv, hw, hnI,
    FinOK.le (hle hne) hfb,
    ValW.of_vty (vty_of_data (dataVTy_monoF (fun o ob h => ⟨ob, by
      simpa [State.store, naNote_objs] using h, rfl⟩) v' t hdv')) hnr,
    kty_mono_keep ((hag.weaken fun _ _ => trivial).e0 rfl) (InstKeep.of_insts rfl)
      (PendFz.of_same rfl rfl) (kty_os_sub (List.nil_subset _) hkty)⟩,
    objInv_copy hwf.objects (by simp [heldObjs, modeObjs]; exact hmo) rfl hnew hnd hrg,
    inv_ret (s := s) (by rfl) (by rfl) (by rfl) (Kept.of_eq rfl rfl rfl (objs_le_append rfl))
      hwf.scope, hwf.frozen, hwf.noalias, hwf.acts, hwf.nabnd.same rfl (NaFw.of_eq rfl rfl rfl) rfl,
    hwf.pend.notEval rfl rfl fun _ _ h => nomatch h⟩

end

/-- A step of a destruction of fields: the `destroyList` frame `f` on top of `k` is replaced by
`push` (`destroyList` and `dropBody` frames), the store keeping its cells and instances. -/
private theorem post_dl {s s2 : State} {f : Frame} {k push : List Frame} {m : Mode} {v : Value}
    (hwf : WfState p C s) (hm : s.mode = .ret v) (hk : s.k = f :: k)
    (hf : ∃ ys e, f = .destroyList ys none e) (hk2 : s2.k = push ++ k)
    (hpush : ∀ g ∈ push, (∃ ys e, g = .destroyList ys none e) ∨ ∃ o, g = .dropBody o)
    (hmc : modeCaps m = []) (hp : s2.prog = s.prog) (hi : s2.insts = s.insts)
    (hc : s2.cells = s.cells) (hn : s2.conts = s.conts) (hkept : Kept s { s2 with mode := m })
    (hfz : s2.frozen = s.frozen) (hna : s2.noalias = s.noalias) (hac : s2.acts = s.acts)
    (hacts : NaOK { s2 with mode := m })
    (hcfg : Config p C { s2 with mode := m }) (hobj : ObjInv { s2 with mode := m }) :
    Post p C m s2 := by
  obtain ⟨ys, e, rfl⟩ := hf
  have hpr : ∀ g ∈ push, g.params? = none := fun g hg => by
    rcases hpush g hg with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  exact ⟨hp.trans hwf.prog, hwf.checked, hwf.frag, hcfg, hobj,
    inv_pop (s := s) (s' := { s2 with mode := m }) hi hm hk hk2 rfl
      (fun g hg => by rcases hpush g hg with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
      (by
        rintro x (hx | ⟨g, hg, hx⟩)
        · simp [hmc] at hx
        · rcases hpush g hg with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [frameCaps] at hx)
      hkept (fun _ _ _ h => nomatch h)
      (fun g hg => by rcases hpush g hg with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact fun _ _ _ h => nomatch h)
      hwf.scope,
    hfz.trans hwf.frozen, hna.trans hwf.noalias, hacts,
    hwf.nabnd.step (pop := [_]) (push := push) (base := k) hk hk2 (by simp [Frame.params?]) hpr
      (NaFw.of_eq hi hc hn) fun a h => ⟨a, hac ▸ h, rfl, rfl⟩,
    hwf.pend.pop1 hk push hk2
      (fun g hg => by rcases hpush g hg with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [PendRef]) hn⟩

private theorem vty_of_dataVTy {σ : Store} {v : Value} {t : Ty} (h : DataVTy p σ v t) :
    VTy p σ v t := by
  cases v <;> cases t <;> simp only [DataVTy, VTy] at h ⊢ <;> exact h

private theorem fieldItems_objs : ∀ fs : List (Option Value),
    (fieldItems fs).flatMap valObjs = slotObjs fs
  | [] => rfl
  | none :: fs => by simp [fieldItems, slotObjs] at *; exact fieldItems_objs fs
  | some v :: fs => by
    have ih := fieldItems_objs fs
    simp only [fieldItems] at ih
    cases v <;> simp [fieldItems, slotObjs, valObjs, ih]

private theorem fieldItems_data {σ : Store} : ∀ {fs : List (Option Value)} {ts : List Ty},
    FieldsVTy p σ fs ts → ∀ v ∈ fieldItems fs, ∃ t ∈ ts, DataVTy p σ v t
  | [], [], _, v, hv => by simp [fieldItems] at hv
  | some x :: fs, t :: ts, h, v, hv => by
    simp only [FieldsVTy] at h
    have ih := fieldItems_data h.2
    simp only [fieldItems, List.mem_filterMap] at hv ih
    obtain ⟨a, ha, hav⟩ := hv
    rcases List.mem_cons.mp ha with rfl | ha
    · refine ⟨t, by simp, ?_⟩
      cases x <;> simp at hav <;> subst hav <;> exact h.1
    · obtain ⟨t', ht', h'⟩ := ih v ⟨a, ha, hav⟩
      exact ⟨t', by simp [ht'], h'⟩
  | none :: _, _ :: _, h, _, _ => by simp [FieldsVTy] at h
  | [], _ :: _, h, _, _ => by simp [FieldsVTy] at h
  | _ :: _, [], h, _, _ => by simp [FieldsVTy] at h

set_option maxHeartbeats 1000000 in
/-- The frame destroying what is left of a struct's fields (F1, `destroyV` of an `fobj`): the
next value is destroyed under the same frame, and once none is left `()` goes on. Group G11. -/
theorem ret_destroyList {s : State} {v : Value} {k : List Frame} {Γ : Ctx} {env : Env} {T : Ty}
    {os : List Node} {ab : Bool} {w n : Nat} {vs : List Value} {ex : Option (List Nat)}
    {env' : Env} (hwf : WfState p C s) (hm : s.mode = .ret v)
    (hk : s.k = .destroyList vs ex env' :: k) (hreal : RealW p C (s.store g) Γ env w)
    (henv : EnvOK w env) (hw : w ≤ s.cells.length) (hn : n ≤ s.insts.length)
    (hfb : FinOK Γ env n k) (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.destroyList vs ex env' :: k)) :
    WP (retFrame (.destroyList vs ex env') v) { s with k := k } (Post p C) := by
  rw [KTy] at hkty
  obtain ⟨-, hT, rfl, hall, Γk, hk2, hle⟩ := hkty
  have hne := vty_ne_never hv.vty
  have hvu : v = .unit := vty_unit (hT hne ▸ hv.vty)
  subst hvu
  have hle' := hle hne
  have hrk := realW_le hle' hreal
  have hfbk := FinOK.le hle' hfb
  cases vs with
  | nil =>
    simp only [retFrame]
    rw [wp_pure]
    refine post_dl hwf hm hk ⟨_, _, rfl⟩ (push := []) rfl (fun _ h => nomatch h) rfl rfl rfl rfl rfl
      (Kept.of_eq rfl rfl) rfl rfl rfl hwf.acts
      ⟨g, Γk, env, .unit, [], false, w, n, hrk, henv, hw, hn, hfbk, ValW.of_vty trivial rfl, hk2⟩
      (objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩)
    simp only [heldObjs, hm, hk, modeObjs, frameObjs, valObjs, List.flatMap_cons,
      List.flatMap_nil, List.count_append, List.nil_append]
    omega
  | cons x rest =>
    have hkd : KTy p C (s.store g) Γk env .unit [] false w n (.destroyList rest none env' :: k) := by
      rw [KTy]
      exact ⟨rfl, fun _ => rfl, rfl, fun y hy => hall y (List.mem_cons_of_mem _ hy), Γk, hk2,
        fun _ => Ctx.Le.refl _⟩
    have hfbd : FinOK Γk env n (.destroyList rest none env' :: k) := FinOK.push [_] hfbk
    obtain ⟨t, hdt, hdl⟩ := hall x (by simp)
    simp only [retFrame]
    rw [wp_bind]
    refine wp_push _ ?_
    cases x
    case obj o =>
      obtain ⟨nm, rfl⟩ : ∃ nm, t = .struct nm := by
        cases t <;> first | exact ⟨_, rfl⟩ | simp only [DataVTy] at hdt
      simp only [DataVTy] at hdt
      obtain ⟨ob, hob, hty⟩ := hdt
      simp only [State.store] at hob
      obtain ⟨ob', hob', hd⟩ := hwf.objects.2 o (by simp [heldObjs, hk, frameObjs, valObjs])
      rw [hob] at hob'; cases hob'
      have hlin' : isLinear p nm = false := by
        cases hf : findStruct p nm with
        | none => simp [isLinear, hf]
        | some sd =>
          simp only [destrTy, hf, Option.map_some, Option.getD_some] at hdl
          simp only [isLinear, hf, Option.any_some]
          cases hd : sd.destr <;> rw [hd] at hdl <;> first | rfl | exact absurd rfl hdl
      refine wp_destroyObj (by exact hob) hd (by rw [hwf.prog, hty]; exact hlin')
        (by simpa [hwf.prog] using glue_noCaps hwf.checked) (fun body hb => ?_) fun _ => ?_
      · -- drop glue runs with the object held by its frame, then the rest of the fields
        obtain ⟨sd, hsd, hdrop⟩ := Option.bind_eq_some_iff.mp hb
        have hmem : sd ∈ p.structs := by
          rw [hwf.prog] at hsd; exact List.mem_of_find?_eq_some hsd
        obtain ⟨og, hog, hty', hab'⟩ := glueOk_spec ((check₂_spec hwf.checked).2.1 sd hmem) hdrop
        refine post_dl hwf hm hk ⟨_, _, rfl⟩ (push := [.dropBody o, .destroyList rest none env'])
          rfl (by simp) (by simp [modeCaps, envCaps]) rfl rfl rfl rfl (Kept.of_eq rfl rfl) rfl rfl
          rfl hwf.acts ⟨g, [("self", .other)], og.ctx, og, s.cells.length, s.insts.length,
          RealW.of_noRef ⟨rfl, trivial, trivial⟩ (fun e he => by simp at he; subst he; rfl)
            (Ctx.CopyOwned.of_owned (by simp)) (SelfFree.of_noClause (by simp))
            (FinReach.of_noFin fun _ hn fs he _ => by
              obtain ⟨y, hy⟩ := Ctx.ent_mem he; simp at hy)
            (InstReach.of_none fun _ _ he => by obtain ⟨y, hy⟩ := Ctx.ent_mem he; simp at hy)
            (InstRes.of_none fun _ _ he => by obtain ⟨y, hy⟩ := Ctx.ent_mem he; simp at hy)
            (CapsInst.of_noCap (C := C) (σ := s.store g) ⟨rfl, trivial, trivial⟩
              fun _ x hx s => by simp at hx; subst hx; simp)
            (Cover.of_noCap (Ctx.InstBnd.of_noReach fun x i hx => by simp at hx)
              fun l c h => by obtain ⟨y, hy⟩ := envAt_mem h; simp at hy)
            (Ctx.SelfU.of_noSelf (by simp))
            (fun _ _ _ _ h => by
              unfold envInst at h
              split at h <;>
                first | (rename_i hb; obtain ⟨y, hy⟩ := envAt_mem hb; simp at hy) | cases h),
          ⟨by simp [cellsOf], by simp [cellsOf]⟩,
          Nat.le_refl _, Nat.le_refl _, FinOK.of_old (fun e he => by simp at he; subst he; rfl),
          hog, fun _ => Ctx.Le.refl _, ?_,
          ⟨fun i hi => by simp [envCaps] at hi, fun r hr => by
            have hoarr : og.arr = [] := by simpa [Out.ab] using hab'
            rw [hoarr] at hr; cases hr⟩,
          .inl ⟨W4.exprInW4m_of_w4b _ _ (W4.exprInW4b_of_w4l _ (frag_drop hwf.frag hmem hdrop)),
            selfOK_noFin (by simp), frag_drop_argsIn hwf.frag hmem hdrop⟩, fun y i sg _ hf => ?_,
          Ctx.NoRef.bnd (fun e he => by simp at he; subst he; rfl)
            (Ctx.InstBnd.of_noReach fun x i hx => by simp at hx)⟩
          (objInv_le hwf.objects (fun o' => ?_) fun _ _ ob h1 h2 => ⟨ob, h1, h2⟩)
        · rw [KTy]
          refine ⟨hab', fun h => by rcases hty' with h' | h' <;> simp_all, Γk, env, w, n, hrk,
            ⟨fun j ⟨m, i, h1, _⟩ => by
                rcases m with _ | m <;> simp [envInst, envAt] at h1,
              fun m i h1 => by rcases m with _ | m <;> simp [envInst, envAt] at h1,
              fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨m, i, h1, _⟩ => by
                rcases m with _ | m <;> simp [envInst, envAt] at h1⟩,
            henv, fun c' hc' => real_cells_lt hreal.real c' hc', hw,
            real_selfs_lt hreal.real, hn, hfbd, hkd⟩
        · unfold Ctx.capSig at hf
          by_cases hy : "self" = y
          · subst hy; simp [Ctx.find] at hf
          · rw [find_cons_ne hy] at hf; simp [Ctx.find] at hf
        · simp only [heldObjs, hm, hk, modeObjs, frameObjs, valObjs, List.flatMap_cons,
            List.count_append, List.nil_append]
          omega
      · -- no glue: the object is destroyed and held by nobody
        have hagree : ∀ S, StoreAgree S (s.store g)
            ⟨s.cells, upd s.objs o fun x => { x with destroyed := true }, s.insts, g, s.conts,
              s.writes, s.acts, s.parent, s.writeVia⟩ :=
          fun S => storeAgree_objs_upd _ _ _ _ _ _ _ (fun _ => rfl) fun _ => ⟨fun _ => rfl, id⟩
        have hnd := List.nodup_iff_count.mp hwf.objects.1 o
        refine post_dl hwf hm hk ⟨_, _, rfl⟩ (push := [_]) rfl (by simp) rfl rfl rfl rfl rfl
          (Kept.of_agree (g := g) (hagree fun _ => False)) rfl rfl rfl hwf.acts
          ⟨g, Γk, env, .unit, [], false, w, n,
            realW_mono (hagree _) (SelfKeep.of_insts rfl) (FldAll.of_insts rfl).ref hrk, henv, hw,
            hn, hfbd, ValW.of_vty trivial rfl,
            kty_mono_keep ((hagree _).e0 rfl) (InstKeep.of_insts rfl) (PendFz.of_same rfl rfl)
              hkd⟩
          (objInv_le hwf.objects (fun o' => ?_) fun o' ho' ob h1 h2 => ?_)
        · simp only [heldObjs, hm, hk, modeObjs, frameObjs, valObjs, List.flatMap_cons,
            List.count_append, List.nil_append]
          omega
        · have hne : o' ≠ o := by
            rintro rfl
            have h0 := List.count_pos_iff.mpr ho'
            simp only [heldObjs, hm, hk, modeObjs, frameObjs, valObjs, List.flatMap_cons,
              List.count_append, List.nil_append, List.count_singleton_self] at hnd h0
            omega
          exact ⟨ob, by simp only [getElem?_upd_ne _ _ hne]; exact h1, h2⟩
    case fobj o fs =>
      obtain ⟨nm, rfl⟩ : ∃ nm, t = .struct nm := by
        cases t <;> first | exact ⟨_, rfl⟩ | simp only [DataVTy] at hdt
      simp only [DataVTy] at hdt
      obtain ⟨ob, sd, hob, hty, hsd, hdrop, hfv⟩ := hdt
      simp only [State.store] at hob
      obtain ⟨ob', hob', hd⟩ := hwf.objects.2 o (by simp [heldObjs, hk, frameObjs, valObjs])
      rw [hob] at hob'; cases hob'
      have hlin' : isLinear p nm = false := by
        simp only [destrTy, hsd, Option.map_some, Option.getD_some] at hdl
        simp only [isLinear, hsd, Option.any_some]
        cases hd : sd.destr <;> rw [hd] at hdl <;> first | rfl | exact absurd rfl hdl
      have hmem : sd ∈ p.structs := List.mem_of_find?_eq_some hsd
      have hnl : ∀ f ∈ sd.fields, destrTy p f.ty ≠ .linear := by
        have hff := (frag_fieldsF hwf.frag hmem).1
        simp only [W4.fieldsF, Bool.and_eq_true, List.all_eq_true] at hff
        intro f hf h
        have := hff.1.1.1.2 f hf
        rw [h] at this
        revert this; decide
      unfold destroyV checkObj
      rw [wp_bind, wp_bind]
      refine wp_objAt o fun ob' hob' => ?_
      rw [show ({ ({ s with k := k } : State) with k := .destroyList rest none env' :: k } :
        State).objs = s.objs from rfl, hob] at hob'
      cases hob'
      simp only [hd, Bool.false_eq_true, ite_false]
      rw [wp_pure, wp_bind, wp_get, wp_bind]
      refine wp_objAt o fun ob' hob' => ?_
      rw [show ({ ({ s with k := k } : State) with k := .destroyList rest none env' :: k } :
        State).objs = s.objs from rfl, hob] at hob'
      cases hob'
      have hl2 : isLinear s.prog nm = false := by rw [hwf.prog]; exact hlin'
      have hb2 : (findStruct s.prog nm).bind (·.drop) = none := by
        rw [hwf.prog, hsd]; exact hdrop
      simp only [hty, hl2, hb2, Bool.false_eq_true, ite_false]
      rw [wp_bind]
      refine wp_modifyObj _ _ ?_
      rw [wp_bind]
      refine wp_push _ ?_
      rw [wp_pure]
      have hagree : ∀ S, StoreAgree S (s.store g)
          ⟨s.cells, upd s.objs o fun x => { x with destroyed := true }, s.insts, g, s.conts,
            s.writes, s.acts, s.parent, s.writeVia⟩ :=
        fun S => storeAgree_objs_upd _ _ _ _ _ _ _ (fun _ => rfl) fun _ => ⟨fun _ => rfl, id⟩
      have hki : KTy p C (s.store g) Γk env .unit [] false w n
          (.destroyList (fieldItems fs) none env' :: .destroyList rest none env' :: k) := by
        rw [KTy]
        refine ⟨rfl, fun _ => rfl, rfl, fun y hy => ?_, Γk, hkd, fun _ => Ctx.Le.refl _⟩
        obtain ⟨t, ht, hdy⟩ := fieldItems_data hfv y hy
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
        exact ⟨_, hdy, hnl f hf⟩
      have hnd := List.nodup_iff_count.mp hwf.objects.1 o
      refine post_dl hwf hm hk ⟨_, _, rfl⟩ (push := [_, _]) rfl (by simp) rfl rfl rfl rfl rfl
        (Kept.of_agree (g := g) (hagree fun _ => False)) rfl rfl rfl hwf.acts
        ⟨g, Γk, env, .unit, [], false, w, n,
          realW_mono (hagree _) (SelfKeep.of_insts rfl) (FldAll.of_insts rfl).ref hrk, henv, hw,
          hn, FinOK.push [_] hfbd, ValW.of_vty trivial rfl,
          kty_mono_keep ((hagree _).e0 rfl) (InstKeep.of_insts rfl) (PendFz.of_same rfl rfl)
            hki⟩
        (objInv_le hwf.objects (fun o' => ?_) fun o' ho' ob h1 h2 => ?_)
      · simp only [heldObjs, hm, hk, modeObjs, frameObjs, valObjs, List.flatMap_cons,
          List.count_append, List.nil_append, fieldItems_objs, List.count_cons]
        omega
      · have hne : o' ≠ o := by
          rintro rfl
          have h0 := List.count_pos_iff.mpr ho'
          simp only [heldObjs, hm, hk, modeObjs, frameObjs, valObjs, List.flatMap_cons,
            List.count_append, List.nil_append, fieldItems_objs, List.count_cons] at hnd h0
          simp at hnd h0
          omega
        exact ⟨ob, by simp only [getElem?_upd_ne _ _ hne]; exact h1, h2⟩
    all_goals first
      | (exfalso; cases t <;> simp only [DataVTy] at hdt <;> done)
      | skip
    all_goals
      refine wp_destroyV_plain (fun ty vn pl h => ?_) (fun _ h => by cases h)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ h => by cases h) ?_
      · obtain ⟨a, b⟩ := enum_facts (vty_of_dataVTy hdt) ty vn pl h
        exact ⟨by simpa [hwf.prog] using a, b⟩
      · exact post_dl hwf hm hk ⟨_, _, rfl⟩ (push := [_]) rfl (by simp) rfl rfl rfl rfl rfl
          (Kept.of_eq rfl rfl) rfl rfl rfl hwf.acts
          ⟨g, Γk, env, .unit, [], false, w, n, hrk, henv, hw, hn, hfbd, ValW.of_vty trivial rfl,
            hkd⟩
          (objInv_le hwf.objects (fun o => by
            simp only [heldObjs, hm, hk, modeObjs, frameObjs, valObjs, List.flatMap_cons,
              List.count_append, List.nil_append]
            omega) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩)

end KW.Soundness
