/-
Calls and performs: what `thenDo` does with evaluated operands, typed by `ThenTy`, and the ret
transition into an `args` frame.
-/
module

public import KW.Soundness.SuspendStep
public import KW.Soundness.StepWith

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert} {g : Ghost}

theorem fnOk_spec {fd : FnDecl} (h : fnOk p C fd = true) :
    (fnSigs p C fd).length = fd.caps.length ∧ (fnCalls p C fd).length = fd.caps.length ∧
    ∃ o, chk p C (fnCtxW p C fd) fd.body = some o ∧ (o.ty = fd.ret ∨ o.ty = .never) ∧
      (o.ty ≠ .never → o.ctx.mdFree p = true) ∧
      (∀ r ∈ o.arr, fnArrOk fd (fnCalls p C fd) r = true) ∧
      ∀ x ∈ o.ctx.reach (tyOs o.ty o.os), fnOsOk ((C.borrows.lookup fd.name).getD []) x = true := by
  unfold fnOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  obtain ⟨⟨hl, hl'⟩, h⟩ := h
  refine ⟨hl, hl', ?_⟩
  split at h
  · contradiction
  · rename_i o ho
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact ⟨o, ho, h1, fun hn => h2.resolve_left hn, h3, h4⟩

theorem fnArrOk_spec {fd : FnDecl} {bs : List Sig} {r : Arr} (h : fnArrOk fd bs r = true) :
    r.val = .never ∧ (∃ cp b, (cp, b) ∈ fd.caps.zip bs ∧ cp.name = r.cap) ∧
      ∀ cp b, (cp, b) ∈ fd.caps.zip bs → cp.name = r.cap → b.ab = true ∧
        ∀ o ∈ r.ops, (b.kinds.lookup o).any kindAb = true := by
  unfold fnArrOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.all_eq_true] at h
  obtain ⟨⟨h1, ⟨⟨cp, b⟩, hm, hn⟩⟩, h3⟩ := h
  refine ⟨h1, ⟨cp, b, hm, by simpa using hn⟩, fun cp' b' hm' hn' => ?_⟩
  have := h3 (cp', b') hm'
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, List.all_eq_true] at this
  exact this.resolve_left (by simpa using hn')

theorem out_ab_mem {o : Out} (h : o.ab = true) : ∃ r, r ∈ o.arr := by
  cases hA : o.arr with
  | nil => simp [Out.ab, hA] at h
  | cons r _ => exact ⟨r, by simp⟩

/-- What a name means in a callee's environment: a parameter's cell or a capability argument. -/
theorem lookup_fnEnv {l : List (Param × Value)} {n0 : Nat} {fd : FnDecl} {ids : List Nat}
    {x : String} {b : Bind}
    (hl : lookup (bindLoop l n0 ((fd.caps.zip ids).foldl
      (fun e (q, c) => (q.name, Bind.cap c) :: e) []) []).1 x = some b) :
    (∃ c, b = .cell c) ∨ ∃ (j : Nat) (q : CapParam) (c : Nat), fd.caps[j]? = some q ∧
      ids[j]? = some c ∧ q.name = x ∧ b = .cap c := by
  rcases lookup_bindLoop _ _ _ _ hl with h1 | h1
  · exact .inl h1
  · have h3 := lookup_mem_env h1
    simp only [capEnv_foldl, List.append_nil] at h3
    obtain ⟨q, c, hqc, hqn, rfl⟩ := mem_capEnv h3
    obtain ⟨j, h4, h5⟩ := mem_zip_idx hqc
    exact .inr ⟨j, q, c, h4, h5, hqn, rfl⟩

theorem kindLe_raise {k : Kind} (h : kindLe k .raise = true) : k = .raise := by
  cases k <;> revert h <;> decide

theorem findOp_mem {eff op : String} {od : OpDecl} (h : findOp p eff op = some od) :
    od ∈ effOps p eff := by
  simp only [findOp, Option.bind_eq_some_iff] at h
  obtain ⟨ed, h1, h2⟩ := h
  simp only [effOps, h1, Option.map_some, Option.getD_some]
  exact List.mem_of_find?_eq_some h2

theorem vtys_snoc {σ : Store} {done : List Value} {v : Value} {ts : List Ty} {T : Ty}
    (hd : ∀ (j : Nat) v', done[j]? = some v' → ∃ tj, ts[j]? = some tj ∧ VTy p σ v' tj)
    (ht : ts[done.length]? = some T) (hv : VTy p σ v T) :
    ∀ (j : Nat) v', (done ++ [v])[j]? = some v' → ∃ tj, ts[j]? = some tj ∧ VTy p σ v' tj := by
  intro j v' hj
  by_cases hlt : j < done.length
  · rw [List.getElem?_append_left hlt] at hj; exact hd j v' hj
  · rw [List.getElem?_append_right (by omega)] at hj
    have : j - done.length = 0 := by
      cases h : j - done.length with
      | zero => rfl
      | succ m => rw [h] at hj; simp at hj
    rw [this] at hj; simp at hj; subst hj
    have : j = done.length := by omega
    subst this; exact ⟨T, ht, hv⟩

theorem opTy_of_le {k c : Kind} {od : OpDecl} (h : kindLe k c = true)
    (hc : c = .tail ∨ c = .fallible) : opTy k od = od.ret := by
  rcases hc with rfl | rfl <;> cases k <;> first | rfl | exact absurd h (by decide)

/-- A clause that suspends serves only ops that suspend. -/
theorem kindS_of_le {k c : Kind} (h : kindLe k c = true) (hc : kindS c = true) : kindS k = true := by
  revert h hc; cases k <;> cases c <;> decide

theorem ResRoot.pw {σ : Store} {i : Nat} {M : Nat → Prop} {Γ Δ : Ctx} {env : Env}
    {os : List Node} (h : Ctx.Pw (Entry.Weaker p) Γ Δ) (hr : ResRoot p σ i M Γ env os) :
    ResRoot p σ i M Δ env os := fun j f u hj hm hf => by
  obtain ⟨hs, m, hm', i', h1, h2⟩ := hr j f u hj hm hf
  exact ⟨hs, m, hm', i', h1, by rw [h.param (fun a b hab => hab.2.2.2.1) m]; exact h2⟩

/-- What an op result borrows of handler state is rooted at the perform site (5c-op-c): for a
field of an instance the performed one (`i`, bound at level `l`) enters, that the clause may hand
back (`M`), `opOrigins` names a level standing for it: the capability's own state, or one its
reach stands for (`InstReach`); a parameter's (results unknown, `InstRes`) stands for all it
enters. A suspending op's origins are all it enters; otherwise the pair's flags (`OpMay`). -/
theorem resRoot_perform {σ : Store} {Γ : Ctx} {env : Env} {i l : Nat} {op : String}
    {M : Nat → Prop} {os : List Node} (_hf : Frag p) (hor : W4.opRetRef p = true)
    (hcr : CellRooted p σ Γ env) (hl : envAt env l = some (.cap i))
    (hres : ∀ ie, Γ.ent l = some (.inst ie) → ∃ k,
      (kindS k = false → ∀ j, M j → OpMay σ i op j) ∧ opOrigins Γ ie l op k ⊆ os) :
    ResRoot p σ i M Γ env os := by
  intro j f u hj hm hfo
  have hst := fieldOf_stateful hfo
  refine ⟨hor, ?_⟩
  obtain ⟨ie, he⟩ := hcr.capI hst l i hl
  obtain ⟨k, hkM, hsub⟩ := hres ie he
  have hei : envInst env l = some i := by simp [envInst, hl]
  obtain ⟨hrs, hrsP⟩ := hcr.res l ie i he hei
  cases hr : ie.res with
  | none =>
    have hrn : ie.reach = none := by
      rw [hr] at hrs; cases h' : ie.reach <;> simp_all
    have hpar : Γ.param l = true := by simp [Ctx.param, he, hrn]
    exact ⟨l, hsub (by simp [opOrigins, hr]), i, hei, .inr ⟨hpar, hj⟩⟩
  | some rs =>
    obtain ⟨ls, hls⟩ : ∃ ls, ie.reach = some ls := by
      cases h' : ie.reach with
      | none => rw [hr, h'] at hrs; simp at hrs
      | some ls => exact ⟨ls, rfl⟩
    have hreach := hcr.reach l ie ls i he hls hei j hj
    by_cases hS : kindS k = true
    · have hor' : opOrigins Γ ie l op k = (Γ.entered [l]).map .state := by
        simp [opOrigins, hr, hS]
      rcases hreach with hji | ⟨l', hl', -, hst'⟩
      · exact ⟨l, hsub (by rw [hor']; simp [Ctx.entered]), i, hei, .inl hji⟩
      · exact ⟨l', hsub (by rw [hor']; simp [Ctx.entered, he, hls, hl']), hst'⟩
    · have hO := hkM (by simpa using hS) j hm
      obtain ⟨ce, hce, hcer⟩ := hrsP rs hr
      have hor' : opOrigins Γ ie l op k =
          (if ((rs.lookup op).getD {}).state then [Node.state l] else []) ++
            (if ((rs.lookup op).getD {}).inst then ls.map .state else []) := by
        simp [opOrigins, hr, hS, hls]
      rcases hO with ⟨hji, ce', hce', hst0, -⟩ | ⟨hne, ce', hce', hin0, -⟩
      · rw [hce] at hce'; cases hce'; rw [hcer] at hst0
        exact ⟨l, hsub (by rw [hor']; simp [hst0]), i, hei, .inl hji⟩
      · rw [hce] at hce'; cases hce'; rw [hcer] at hin0
        rcases hreach with hji | ⟨l', hl', -, hst'⟩
        · exact absurd hji hne
        · exact ⟨l', hsub (by rw [hor']; simp [hin0, hl']), hst'⟩

/-- What a function's result borrows of handler state through a capability argument bound at
level `l` (5c-res-c): `callBorrows` names the states of what `l` enters, so a level among them
stands for each field the capability's instance enters (`InstReach`; a parameter's own state
stands for all it enters). -/
theorem resRoot_call {σ : Store} {Γ : Ctx} {env : Env} {i l : Nat} {os : List Node}
    (hcr : CellRooted p σ Γ env) (hl : envAt env l = some (.cap i))
    (hsub : ∀ x ∈ Γ.entered [l], Node.state x ∈ os) :
    ResRoot p σ i (fun _ => W4.opRetRef p = true) Γ env os := by
  intro j f u hj hm hfo
  refine ⟨hm, ?_⟩
  obtain ⟨ie, he⟩ := hcr.capI (fieldOf_stateful hfo) l i hl
  have hei : envInst env l = some i := by simp [envInst, hl]
  have hll : l ∈ Γ.entered [l] := by simp [Ctx.entered]
  cases hrc : ie.reach with
  | none =>
    have hpar : Γ.param l = true := by simp [Ctx.param, he, hrc]
    exact ⟨l, hsub l hll, i, hei, .inr ⟨hpar, hj⟩⟩
  | some ls =>
    rcases hcr.reach l ie ls i he hrc hei j hj with hji | ⟨l', hl', -, hst'⟩
    · exact ⟨l, hsub l hll, i, hei, .inl hji⟩
    · exact ⟨l', hsub l' (by simp [Ctx.entered, he, hrc, hl']), hst'⟩

theorem find_name_of_nodup : ∀ (l : List EnumDecl), (l.map fun e => e.name).Nodup →
    ∀ {en : EnumDecl}, en ∈ l → l.find? (·.name == en.name) = some en
  | [], _, _, h => by simp at h
  | e :: l, hn, en, hen => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hen with rfl | hen'
    · simp
    · have hne : (e.name == en.name) = false := by
        cases h : (e.name == en.name)
        · rfl
        · exfalso
          apply hn.1
          rw [beq_iff_eq] at h
          rw [h]
          exact List.mem_map_of_mem hen'
      rw [List.find?_cons, hne]
      exact find_name_of_nodup l hn.2 hen'

theorem enumDecl_of_nodup {p : Program} (hn : (p.enums.map fun e => e.name).Nodup)
    {en : EnumDecl} (he : en ∈ p.enums) : Check.enumDecl p en.name = some en :=
  find_name_of_nodup p.enums hn he

theorem variantDecl_spec : ∀ (l : List EnumDecl) {v : String} {en : EnumDecl} {vd : VariantDecl},
    l.findSome? (fun e => (e.variants.find? (·.name == v)).map (e, ·)) = some (en, vd) →
    en ∈ l ∧ vd ∈ en.variants ∧ vd.name = v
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
        exact ⟨by simp, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
    · obtain ⟨h1, h2, h3⟩ := variantDecl_spec l h
      exact ⟨by simp [h1], h2, h3⟩

/-- A field of an F1 struct (`W4.fieldsF`) is of a W₂ type, so no borrow. -/
private theorem fieldsF_noRef {sd : StructDecl} (h : W4.fieldsF p sd = true) :
    ∀ f ∈ sd.fields, isRefTy f.ty = false := by
  simp only [W4.fieldsF, Bool.and_eq_true, List.all_eq_true] at h
  exact fun f hf => isRefTy_of_tyW2 (h.1.1.1.1.1.2 f hf)

/-- A list of `n` distinct naturals below `n` holds every one of them. -/
private theorem mem_of_nodup_lt {l : List Nat} {n : Nat} (hd : l.Nodup) (hs : ∀ j ∈ l, j < n)
    (hl : l.length = n) {j : Nat} (hj : j < n) : j ∈ l := by
  refine Classical.byContradiction fun hn => ?_
  have hsub : l ⊆ (List.range n).erase j := fun x hx =>
    (List.mem_erase_of_ne (fun (h : x = j) => hn (h ▸ hx))).2 (List.mem_range.2 (hs x hx))
  have := hd.length_le_of_subset hsub
  rw [List.length_erase_of_mem (List.mem_range.2 hj), List.length_range] at this
  omega

private theorem getElem?_filterMap_of_isSome {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ a ∈ l, (f a).isSome) → ∀ i : Nat, (l.filterMap f)[i]? = l[i]?.bind f
  | [], _, i => by simp
  | a :: l, h, i => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a (by simp))
    rw [List.filterMap_cons_some hb]
    cases i with
    | zero => simp [hb]
    | succ i => simpa using getElem?_filterMap_of_isSome f l (fun a ha => h a (by simp [ha])) i

private theorem length_filterMap_of_isSome {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ a ∈ l, (f a).isSome) → (l.filterMap f).length = l.length
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a (by simp))
    rw [List.filterMap_cons_some hb, List.length_cons, List.length_cons,
      length_filterMap_of_isSome f l fun a ha => h a (by simp [ha])]

private theorem slotObjs_eq_flatMap : ∀ (l : List (Option Value)),
    slotObjs l = l.flatMap fun a => slotObjs [a]
  | [] => by simp [slotObjs]
  | some v :: l => by simp [slotObjs, slotObjs_eq_flatMap l]
  | none :: l => by simp [slotObjs, slotObjs_eq_flatMap l]

private theorem fieldsVTy_of_getElem {σ : Store} : ∀ (fs : List (Option Value)) (tys : List Ty),
    fs.length = tys.length →
    (∀ (j : Nat) t, tys[j]? = some t → ∃ v, fs[j]? = some (some v) ∧ DataVTy p σ v t) →
    FieldsVTy p σ fs tys
  | [], [], _, _ => by simp [FieldsVTy]
  | f :: fs, t :: tys, hl, h => by
    obtain ⟨v, hv, hd⟩ := h 0 t rfl
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
    subst hv
    simp only [FieldsVTy]
    exact ⟨hd, fieldsVTy_of_getElem fs tys (by simpa using hl) fun j t' ht =>
      h (j + 1) t' (by simpa using ht)⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- A value of a type that is no borrow is one a field may hold. -/
private theorem dataVTy_of_vty {σ : Store} {v : Value} {t : Ty} (h : VTy p σ v t)
    (hr : isRefTy t = false) : DataVTy p σ v t := by
  cases v <;> cases t <;> first | exact h | simp [isRefTy] at hr

/-- What a variant or `with` takes is no borrow (5c-op-a: a perform's operands may be). -/
theorem thenTy_noRef_ne {σ : Store} {th : Then} {ts : List Ty} {R : Ty} (hf : Frag p)
    (h : ThenTy p C σ th ts R) (hne : ∀ fd ids, th ≠ .fn fd ids) (hnp : ∀ i op, th ≠ .perform i op) :
    ∀ u ∈ ts, isRefTy u = false := by
  intro u hu
  cases th with
  | fn fd ids => exact absurd rfl (hne fd ids)
  | perform i op => exact absurd rfl (hnp i op)
  | variant ty v =>
    obtain ⟨en, vd, hv, -, rfl, -⟩ := h
    obtain ⟨hen, hvd, -⟩ := variantDecl_spec p.enums (by simpa [Check.variantDecl] using hv)
    have := (frag_enum hf en hen).2 vd hvd u hu
    cases u <;> simp_all [payloadW2, isRefTy]
  | with_ hd c ids body =>
    obtain ⟨hfd, rfl⟩ := h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
    exact isRefTy_of_tyW2 ((frag_handler hf (List.mem_of_find?_eq_some hfd)).1 q hq)
  | struct =>
    obtain ⟨sd, hsd, -, -, -, -, -, rfl⟩ := h
    obtain ⟨j, -, hjt⟩ := List.mem_filterMap.mp hu
    obtain ⟨f, hfj, rfl⟩ := Option.map_eq_some_iff.mp hjt
    exact fieldsF_noRef (frag_fieldsF hf (List.mem_of_find?_eq_some hsd)).1 f
      (List.mem_of_getElem? hfj)
  | push | allocRef | genNew | genGet | genSet | genFree | genLive => exact absurd h id

/-- A type an operand's parameter type may hold a borrow of is one some function or op parameter
may (5c-param, 5c-op-a, decision 795): operands that take a borrow are a function's or a
perform's. -/
theorem thenTy_paramRefTo {σ : Store} {th : Then} {ts : List Ty} {R : Ty} (hf : Frag p)
    (h : ThenTy p C σ th ts R) {t : Ty} (ht : t ∈ ts) :
    ∀ u, W4.refTo u t = true → W4.paramRefTo p u = true := by
  intro u hu
  cases th with
  | fn fd ids =>
    obtain ⟨hfd, rfl, -⟩ := h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    exact paramRefTo_fn hfd hq hu
  | perform i op =>
    obtain ⟨s, k, od, -, -, hod, rfl, -⟩ := h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    exact (findOp_frag hf hod).2.1 q hq u hu
  | _ =>
    have := W4.isRefTy_of_refTo hu
    rw [thenTy_noRef_ne hf h (fun _ _ h => by cases h) (fun _ _ h => by cases h) t ht] at this
    cases this

/-- An operand's parameter type may hold no payload borrow where no parameter may (step 6c: no
payload borrow is an operand). -/
theorem thenTy_payRefTy {σ : Store} {th : Then} {ts : List Ty} {R : Ty} (hf : Frag p)
    (h : ThenTy p C σ th ts R) {u : Ty} (hu : u ∈ ts) (hp : W4.payParam p = false) :
    W4.payRefTy u = false := by
  cases th with
  | fn fd ids =>
    obtain ⟨hfd, rfl, -⟩ := h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
    exact fn_payRefTy hp hfd hq
  | perform i op =>
    obtain ⟨s, k, od, -, -, hod, rfl, -⟩ := h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
    exact findOp_payRefTy hp hod hq
  | _ =>
    have hr := thenTy_noRef_ne hf h (fun _ _ h => by cases h) (fun _ _ h => by cases h) u hu
    cases hu' : W4.payRefTy u
    · rfl
    · rw [W4.isRefTy_of_payRefTy hu'] at hr; cases hr

/-- A parameter but the last of a list each but whose last may hold no payload borrow. -/
theorem payLastPs_get {ps : List Param} (h : W4.payLastPs ps = true) {j : Nat} {q : Param}
    (hq : ps[j]? = some q) (hl : j + 1 < ps.length) : W4.payRefTy q.ty = false := by
  simp only [W4.payLastPs, List.all_eq_true, Bool.not_eq_true'] at h
  refine h q (List.mem_iff_getElem?.mpr ⟨j, ?_⟩)
  rw [List.getElem?_dropLast, ite_eq_left (by omega)]
  exact hq

/-- An operand's parameter type but the last's may hold no payload borrow where a parameter that
may hold one is last (decision 797: a payload borrow operand is never pending). -/
theorem thenTy_payLast {σ : Store} {th : Then} {ts : List Ty} {R : Ty} (hf : Frag p)
    (h : ThenTy p C σ th ts R) (hp : W4.payLast p = true) {j : Nat} {u : Ty}
    (hu : ts[j]? = some u) (hl : j + 1 < ts.length) : W4.payRefTy u = false := by
  simp only [W4.payLast, Bool.and_eq_true, List.all_eq_true] at hp
  cases th with
  | fn fd ids =>
    obtain ⟨hfd, rfl, -⟩ := h
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hu
    obtain ⟨q, hq, rfl⟩ := hu
    exact payLastPs_get (hp.1 fd hfd) hq (by simpa using hl)
  | perform i op =>
    obtain ⟨s, k, od, -, -, hod, rfl, -⟩ := h
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hu
    obtain ⟨q, hq, rfl⟩ := hu
    simp only [findOp, findEffect, Option.bind_eq_some_iff] at hod
    obtain ⟨ed, h1, h2⟩ := hod
    exact payLastPs_get (hp.2 ed (List.mem_of_find?_eq_some h1) od (List.mem_of_find?_eq_some h2))
      hq (by simpa using hl)
  | _ =>
    have hr := thenTy_noRef_ne hf h (fun _ _ h => by cases h) (fun _ _ h => by cases h) u
      (List.mem_of_getElem? hu)
    cases hu' : W4.payRefTy u
    · rfl
    · rw [W4.isRefTy_of_payRefTy hu'] at hr; cases hr

/-- No operand's parameter type is `&mut _` (decision 8120): a function's or an op's parameters
are of W₄ types (`W4.tyW4` excludes `.refMut`), and the others take no borrow. -/
theorem thenTy_noMut {σ : Store} {th : Then} {ts : List Ty} {R : Ty} (hf : Frag p)
    (h : ThenTy p C σ th ts R) {t : Ty} (ht : t ∈ ts) : isMutRef t = false := by
  have hw : W4.tyW4 t = true → isMutRef t = false := fun h4 => by
    cases t <;> simp_all [W4.tyW4, tyW2, isMutRef]
  cases th with
  | fn fd ids =>
    obtain ⟨hfd, rfl, -⟩ := h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    exact hw (frag_fn_params hf hfd q hq)
  | perform i op =>
    obtain ⟨s, k, od, -, -, hod, rfl, -⟩ := h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    exact hw ((findOp_frag hf hod).1 q hq)
  | _ =>
    have hr := thenTy_noRef_ne hf h (fun _ _ h => by cases h) (fun _ _ h => by cases h) t ht
    cases t <;> simp_all [isRefTy, isMutRef]

/-- One operand off `chkArgs` (5c-res-b): a borrow operand is held as a pending pseudo-local while
the operands after it, atomic (`W4.argsOkTs`), are checked as below it (`chkArgs_pend`), and popped
alive; they abort nowhere. -/
theorem chkArgs_consA (hf : Frag p) {Γ : Ctx} {done ts : List Ty} {e : Expr} {es : List Expr}
    {r : Ctx × List Arr × Bool × List Node} (hok : W4.argsOkTs ts (e :: es) = true)
    (hA : W4.argsIn (W4.sigOf p) e = true) (hbnd : Ctx.Bnd Γ)
    (h : chkArgs p C Γ done ts (e :: es) = some r) :
    ∃ t ts', ts = t :: ts' ∧ ∃ o, chk p C Γ e = some o ∧ (o.ab = true → anyMd p done = false) ∧
      ((o.ty = .never ∧ r = (o.ctx, o.arr, true, [])) ∨
       (o.ty ≠ .never ∧ o.ty = t ∧ isRefTy t = false ∧ W4.argsOkTs ts' es = true ∧
          ∃ Γ' arr' d' os', chkArgs p C o.ctx (done ++ [t]) ts' es = some (Γ', arr', d', os') ∧
          r = (Γ', o.arr ++ arr', d', os')) ∨
       (o.ty ≠ .never ∧ o.ty = t ∧ isRefTy t = true ∧ W4.atomsTs ts' es = true ∧
          ∃ Γ' d' os', chkArgs p C o.ctx (done ++ [t]) ts' es = some (Γ', [], d', os') ∧
          (d' = false → Γ'.alive p o.os = true) ∧ r = (Γ', o.arr, d', o.os ++ os'))) := by
  cases ts with
  | nil => simp [chkArgs] at h
  | cons t ts' =>
    refine ⟨t, ts', rfl, ?_⟩
    simp only [chkArgs] at h
    split at h
    · contradiction
    rename_i o ho
    refine ⟨o, ho, ?_⟩
    split at h
    · contradiction
    rename_i hab
    refine ⟨fun h1 => by simpa [h1] using hab, ?_⟩
    split at h
    · rename_i hn; cases h; exact .inl ⟨hn, rfl⟩
    rename_i hn
    split at h
    · contradiction
    rename_i ht
    have ht' : o.ty = t := by simpa using ht
    split at h
    · rename_i hr
      simp only [W4.argsOkTs, hr, ite_true] at hok
      have hb1 := (chk_bnd hf e ho hA hbnd).1
      rw [show (("", Entry.ref ⟨t, o.os, false, true⟩) :: o.ctx) =
          [("", Entry.ref ⟨t, o.os, false, true⟩)] ++ o.ctx from rfl,
        chkArgs_pend _ (by simp) es hok hb1] at h
      cases hr' : chkArgs p C o.ctx (done ++ [t]) ts' es with
      | none => simp [hr'] at h
      | some r' =>
        obtain ⟨Γ', arr, dead, os⟩ := r'
        obtain ⟨a0, -, -, -⟩ := chkArgs_atoms es hok hb1 hr'
        simp only at a0
        subst a0
        simp only [hr', Option.map_some, List.singleton_append] at h
        split at h
        · rename_i hal
          simp only [Option.some.injEq] at h
          subst h
          refine .inr (.inr ⟨hn, ht', hr, hok, Γ', dead, os, rfl, fun hd => ?_, by simp⟩)
          simpa [hd] using hal
        · contradiction
    · rename_i hr
      simp only [W4.argsOkTs, ite_eq_right hr] at hok
      split at h
      · contradiction
      rename_i Γ' arr' d' os' hr'
      cases h
      exact .inr (.inl ⟨hn, ht', by simpa using hr, hok, Γ', arr', d', os', hr', rfl⟩)

/-- A hop of a value rooted in `Γ` (`ValExt`) whose origins reach only live nodes is the cell of a
local the origins reach, at the hop's type, or past a parameter's referent, which the rest of the
chain is (5c-res: a callee's hops are rooted in its caller), or (decision 797) a payload the value
itself borrows, of a local's enum (`PayRoot`) or an outer one (`OutPay`). -/
theorem hop_rooted {σ : Store} {Γ : Ctx} {env : Env} {w L : Nat} (hr : RealW p C σ Γ env w)
    {t : Ty} {v : Value} {l : Loc} {u : Ty} (hh : Hop σ L t v l u) :
    ∀ {os : List Node}, ValExt p σ w Γ env v t os → OsLive Γ.length (Γ.reach os) →
      (∃ m c, l = .cell c ∧ Node.loc m ∈ Γ.reach os ∧ envAt env m = some (.cell c) ∧
          Ctx.entTy Γ m = some u ∧ isCont u = false ∧ ∀ r, Γ.ent m = some (.ref r) → r.mu = false) ∨
        (OuterIn (Γ.reach os) ∧ ∀ ep wr, FrozenOK σ (.ref l ep wr) → ep.inst = [] →
          ExtOK p σ w (.ref u) (.ref l ep wr)) ∨
        PayRoot p Γ env l u (Γ.reach os) ∨ OutPay p σ w l u (Γ.reach os) := by
  have hsub : ∀ os : List Node, os ⊆ Γ.reach os := fun os o ho => Ctx.reachF_self _ _ _ ho
  induction hh with
  | @here u0 c0 ep0 wr0 hc0 =>
    intro os hv hl
    rcases hv (.cell c0) ep0 u0 rfl rfl (hl.sub (hsub os)) with
      (⟨m, c1, hm, hce, he, hty, hnc, hnm⟩ | ⟨m, i, hn, own, f, -, -, he, -⟩ | ⟨m, j, f, -, -, he, -⟩ |
        ⟨m, c1, x1, j1, en1, -, -, he, -⟩ | ⟨_, _, _, _, _, _, _, _, -, -, he, -⟩) | ⟨hx, hext⟩ |
        ⟨⟨-, -, ⟨_, _, _, he⟩, -⟩, -⟩
    · cases he
      exact .inl ⟨m, c0, rfl, hsub os hm, hce, hty, hnc, hnm⟩
    · cases he
    · cases he
    · cases he
    · cases he
    · exact .inr (.inl ⟨hx.reach, fun ep wr hf hie => extR_hop (.here hc0) hext ep wr hf hie⟩)
    · cases he
  | @pay u0 c0 ep0 j0 x0 wr0 hc0 =>
    intro os hv hl
    rcases hv _ ep0 u0 rfl rfl (hl.sub (hsub os)) with
      (⟨m, c1, hm, hce, he, -⟩ | ⟨m, i, hn, own, f, -, -, he, -⟩ | ⟨m, j, f, -, -, he, -⟩ |
        hpr | ⟨_, _, _, _, _, _, _, _, -, -, he, -⟩) | ⟨hx, hext⟩ | hop
    · cases he
    · cases he
    · cases he
    · exact .inr (.inr (.inl (hpr.mono_os (hsub os))))
    · cases he
    · exact .inr (.inl ⟨hx.reach, fun ep wr hf hie => extR_hop (.pay hc0) hext ep wr hf hie⟩)
    · exact .inr (.inr (.inr (hop.mono_os (hsub os))))
  | @next u0 c0 ep0 wr0 v' l' u' hc0 hlh hh' ih =>
    intro os hv hl
    rcases hv (.cell c0) ep0 u0 rfl rfl (hl.sub (hsub os)) with
      (⟨m, c1, hm, hce, he, hty, hnc, -⟩ | ⟨m, i, hn, own, f, -, -, he, -⟩ | ⟨m, j, f, -, -, he, -⟩ |
        ⟨m, c1, x1, j1, en1, -, -, he, -⟩ | ⟨_, _, _, _, _, _, _, _, -, -, he, -⟩) | ⟨hx, hext⟩ |
        ⟨⟨-, -, ⟨_, _, _, he⟩, -⟩, -⟩
    · cases he
      obtain ⟨u1, rfl⟩ := hh'.ref_ty
      obtain ⟨e, hent, hety⟩ : ∃ e, Γ.ent m = some e ∧ Entry.ty? e = some (.ref u1) := by
        simpa [Ctx.entTy, Option.bind_eq_some_iff] using hty
      obtain ⟨r, rfl⟩ := hr.rooted.refTy m e _ hent hety rfl
      simp only [Entry.ty?, Option.some.injEq] at hety
      obtain ⟨cell, h1, -, h3⟩ := hlh
      have hmr : Node.loc m ∈ Γ.reach os := hsub os hm
      have hsub' : Γ.reach r.os ⊆ Γ.reach os := fun o ho =>
        Ctx.reach_reach (Ctx.reach_mono (Ctx.reach_closed hmr hent) ho)
      have hv' := hr.ext m r c0 cell v' hent hce h1 h3
      rw [hety] at hv'
      rcases ih hv' (hl.sub hsub') with ⟨m', c', h0', h1', h2', h3', h4', h5'⟩ | ⟨h1', h2'⟩ | h' | h'
      · exact .inl ⟨m', c', h0', hsub' h1', h2', h3', h4', h5'⟩
      · exact .inr (.inl ⟨h1'.mono hsub', h2'⟩)
      · exact .inr (.inr (.inl (h'.mono_os hsub')))
      · exact .inr (.inr (.inr (h'.mono_os hsub')))
    · cases he
    · cases he
    · cases he
    · cases he
    · exact .inr (.inl ⟨hx.reach, fun ep wr hf hie => extR_hop (.next hc0 hlh hh') hext ep wr
        hf hie⟩)
    · cases he

/-- No local's type is `&mut _` (decision 8120): a borrow type is a borrow entry's (`refTy`),
which records `&u` (`EntryReal`; a `let` of `&mut x` records `shareTy`). -/
theorem entTy_noMut {σ : Store} {Γ : Ctx} {env : Env} {w m : Nat} {u : Ty}
    (hr : RealW p C σ Γ env w) (hty : Ctx.entTy Γ m = some u) : isMutRef u = false := by
  cases hu : isRefTy u
  · revert hu; cases u <;> simp [isRefTy, isMutRef]
  · obtain ⟨e, hent, hety⟩ : ∃ e, Γ.ent m = some e ∧ Entry.ty? e = some u := by
      simpa [Ctx.entTy, Option.bind_eq_some_iff] using hty
    obtain ⟨r, rfl⟩ := hr.rooted.refTy m e u hent hety hu
    simp only [Entry.ty?, Option.some.injEq] at hety
    obtain ⟨u', hu'⟩ := real_ent_ref hr.real hent
    rw [← hety, hu']; rfl

/-- A value realized in a context whose cells, and watermark, are below `L`, with origins alive
there, is a chain below `L` for an activation at `L` (5c-param): a borrow of a local's cell holds
what the local's own origins root; no borrow of a field is of a type a parameter may borrow
(`W4.fieldB`, decision 795), and (6c) no value of a type that may hold no payload borrow is one. -/
theorem extS_of_valW {σ : Store} {Γ : Ctx} {env : Env} {w L : Nat}
    (hr : RealW p C σ Γ env w) (hc : ∀ c ∈ cellsOf env, c < L) (hw : w ≤ L)
    (henum : ∀ e ∈ p.enums, ∀ vd ∈ e.variants, ∀ t ∈ vd.payload, payloadW2 t = true) :
    ∀ {T : Ty} {v : Value} {os : List Node}, (∀ u, W4.refTo u T = true → W4.paramRefTo p u = true) →
      (W4.payParam p = false → W4.payRefTy T = false) →
      ValW p σ Γ env w v T os → Γ.alive p os = true → ExtS p σ L T v := by
  intro T
  induction T with
  | ref u ih =>
    intro v os hnf hpt hv hal
    cases v with
    | ref l ep =>
      have hfzv := (hv.epoch (osLive_of_alive hal) rfl).2.2.2.2.1
      have hirv := (hv.epoch (osLive_of_alive hal) rfl).2.2.2.2.2.1
      rcases hv.ext l ep u rfl rfl (osLive_of_alive hal) with
        (⟨m, c, hm, hce, rfl, hty, hnc, hnm⟩ | ⟨m, i, hn, own, f, -, -, -, -, -, hft, hfb⟩ |
          ⟨m, j, f, -, -, -, ⟨inst, hd, caps, q, -, -, hfh, hq, hqn, hqt⟩, -, hfb⟩ | hpr) | ⟨-, hx⟩ |
          ⟨⟨-, -, ⟨c, x, j, rfl⟩, hpu, hpl⟩, hlt, -, v', hh, hvt⟩
      · obtain ⟨-, hok⟩ := hv.strong (.cell c) ep u rfl rfl hal
        obtain ⟨v', hlh, hvt⟩ := hok.2 (fun i f h => by simp [Loc.root] at h)
        refine ⟨hc c (envAt_cell_mem hce), trivial, hnc, entTy_noMut hr hty, hfzv,
          hirv.nil fun _ _ h => by simp [Loc.root] at h, v', hlh, hvt, ?_⟩
        cases hu : isRefTy u
        · exact extR_of_noRef hu
        · obtain ⟨e, hent, hety⟩ : ∃ e, Γ.ent m = some e ∧ Entry.ty? e = some u := by
            simpa [Ctx.entTy, Option.bind_eq_some_iff] using hty
          obtain ⟨r, rfl⟩ := hr.rooted.refTy m e u hent hety hu
          simp only [Entry.ty?, Option.some.injEq] at hety
          subst hety
          obtain ⟨cell, h1, -, h3⟩ := hlh
          have hal' : Γ.alive p r.os = true :=
            Ctx.alive_sub (Ctx.reach_closed (Ctx.reachF_self Γ _ os hm) hent) (Ctx.alive_reach hal)
          obtain ⟨u', hu'⟩ := real_ent_ref hr.real hent
          exact ih (fun u' h => hnf u' (W4.refTo_ref h)) (fun h => payRefTy_ref (hpt h)) ⟨hvt,
            hr.org m r c cell v' hent hce h1 h3,
            hr.ext m r c cell v' hent hce h1 h3,
            fun hl _ => hr.rooted.epoch m r c cell v' hent (hnm r hent) hl hce h1 h3,
            fun _ h => by rw [hu'] at h; cases h⟩ hal'
      · obtain ⟨hd, q, hfh, hq, hqn, hqt⟩ := fieldTy_spec hft
        have hmem : hd ∈ p.handlers := by
          unfold findHandler at hfh; exact List.mem_of_find?_eq_some hfh
        have := W4.paramRefTo_of_fieldB hfb hmem hq hqn
        rw [hqt, hnf u (W4.refTo_self u)] at this; cases this
      · have hmem : hd ∈ p.handlers := by
          unfold findHandler at hfh; exact List.mem_of_find?_eq_some hfh
        have := W4.paramRefTo_of_fieldB hfb hmem hq hqn
        rw [hqt, hnf u (W4.refTo_self u)] at this; cases this
      · rcases hpr with hpr | hpr
        · -- a payload of a local's enum (decision 797): a cell of the caller, below `L`
          obtain ⟨hpu, hpl⟩ := hpr.payload henum
          obtain ⟨m, c, x, j, en, -, hce, rfl, -⟩ := hpr
          obtain ⟨-, hok⟩ := hv.strong _ ep u rfl rfl hal
          obtain ⟨v', hlh, hvt⟩ := hok.2 (fun i f h => by simp [Loc.root] at h)
          exact ⟨hc c (envAt_cell_mem hce), trivial, hpu, hpl, hfzv,
            hirv.nil fun _ _ h => by simp [Loc.root] at h, v', hlh, hvt⟩
        · obtain ⟨hpu, hpp⟩ := hpr.payload henum
          exact absurd (payRefTy_of_payload hpu) (by simp [hpt hpp])
      · exact extR_le hw (extR_sub (fun _ _ _ => trivial) hx)
      · exact ⟨Nat.lt_of_lt_of_le (hlt c x j rfl) hw, trivial, hpu, hpl, hfzv,
          hirv.nil fun _ _ h => by simp [Loc.root] at h, v', hh, hvt⟩
    | _ => simp [ExtR]
  | _ => intro v _ _ _ _ _; cases v <;> simp [ExtR]

/-- A caller without cells of its own hands its callee no hop (5c-res, 5c-op-a): a hop of a
borrow operand is the cell of one of its locals or a payload of one, or past a parameter's
referent or (6c) a payload of one the caller's `match` borrowed, which need the caller's
watermark below the cells. -/
theorem argHops_none {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} (hreal : RealW p C σ Γ env w)
    (henv : EnvOK w env) {vs : List Value} {ts : List Ty} {aos : List Node}
    (hvx : ∀ (j : Nat) v tj, vs[j]? = some v → ts[j]? = some tj → isRefTy tj = true →
      ∃ osj, ValExt p σ w Γ env v tj osj ∧ Γ.alive p osj = true ∧ osj ⊆ aos)
    (hwL : w = σ.cells.length) : ∀ l u, ¬ ArgHops σ σ.cells.length vs ts l u := by
  rintro l u ⟨j, v, t, hj, htj, hh⟩
  obtain ⟨u0, rfl⟩ := hh.ref_ty
  obtain ⟨osj, hvj, halj, -⟩ := hvx j v _ hj htj rfl
  obtain ⟨c0, hl0, hc0⟩ := hh.lt
  rcases hop_rooted hreal hh hvj (osLive_of_alive (Ctx.alive_reach halj)) with
    ⟨m, c, rfl, -, hce, -⟩ | ⟨-, hx⟩ | ⟨m, c, x, j, en, -, hce, rfl, -⟩ | ⟨-, -, hwl, -⟩
  · rcases hl0 with h | ⟨_, _, h⟩ <;> cases h
    have := henv.2 _ (envAt_cell_mem hce); omega
  · obtain ⟨_, -, -, ⟨hl, -⟩, -⟩ :=
      extR_loc (hx { epoch := 0, past := .handle } false frozenOK_atFree rfl)
    have : w < σ.cells.length := hl
    omega
  · rcases hl0 with h | ⟨_, _, h⟩ <;> cases h
    have := henv.2 _ (envAt_cell_mem hce); omega
  · omega

theorem enumLinear_frag {p : Program} (h : Frag p) {en : EnumDecl}
    (hn : (p.enums.map fun e => e.name).Nodup) (he : en ∈ p.enums) :
    enumLinear p en.name = false := by
  have hf : findEnum p en.name = some en := find_name_of_nodup p.enums hn he
  simp only [enumLinear, hf, Option.any_some, (frag_enum h en he).1]
  decide

theorem enumNeedsDrop_frag {p : Program} (h : Frag p) (n : String) :
    enumNeedsDrop p n = false := by
  unfold enumNeedsDrop
  generalize p.enums.length = k
  cases k with
  | zero => rfl
  | succ k =>
    simp only [enumNeedsDrop.go]
    cases hf : findEnum p n with
    | none => rfl
    | some e =>
      obtain ⟨hd, hpay⟩ := frag_enum h e (List.mem_of_find?_eq_some hf)
      simp only [Option.any_some, hd]
      rw [Bool.or_eq_false_iff]
      refine ⟨by decide, ?_⟩
      rw [List.any_eq_false]
      intro v hv
      refine fun hany => ?_
      obtain ⟨t, ht, hT⟩ := List.any_eq_true.mp hany
      have hT2 := hpay v hv t ht
      revert hT hT2
      cases t <;> simp [W2.payloadW2]

theorem scalarVTy_of_vty {p : Program} {σ : Store} {v : Value} {t : Ty}
    (ht : W2.payloadW2 t = true) (h : VTy p σ v t) : ScalarVTy v t := by
  cases v <;> cases t <;> simp_all [VTy, ScalarVTy, W2.payloadW2]

theorem payVTy_of_vals {p : Program} {σ : Store} : ∀ (vs : List Value) (ts : List Ty),
    vs.length = ts.length →
    (∀ (j : Nat) (w : Value), vs[j]? = some w → ∃ tj, ts[j]? = some tj ∧ VTy p σ w tj) →
    (∀ t ∈ ts, W2.payloadW2 t = true) → PayVTy (vs.map some) ts
  | [], [], _, _, _ => by simp [PayVTy]
  | v :: vs, t :: ts, hlen, hvs, hts => by
    simp only [List.map_cons, PayVTy]
    refine ⟨?_, payVTy_of_vals (p := p) (σ := σ) vs ts (by simpa using hlen) (fun j w hw => ?_)
      (fun u hu => hts u (List.mem_cons_of_mem _ hu))⟩
    · obtain ⟨tj, h1, h2⟩ := hvs 0 v rfl
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
      subst h1
      exact scalarVTy_of_vty (hts t (by simp)) h2
    · obtain ⟨tj, h1, h2⟩ := hvs (j + 1) w (by simpa using hw)
      exact ⟨tj, by simpa using h1, h2⟩
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

/-- A function of `Frag` has no `&mut` parameter (`tyW4`), so `naEnter` marks only `noalias
readonly` ones. -/
theorem frag_fn_noRefMut (hf : Frag p) {fd : FnDecl} (hfd : fd ∈ p.fns) :
    ∀ q ∈ fd.params, ∀ u, q.ty ≠ .refMut u := by
  intro q hq u he
  have := List.all_eq_true.mp (frag_fn hf hfd).2.1 q hq
  rw [he] at this; simp [W4.tyW4, tyW2] at this

set_option maxHeartbeats 800000 in
/-- `thenDo` with operands of the types its target expects, in a context realised by the caller's
cells, above a stack typed for its result. `hsc`: the scope invariants hold with the operands'
frame on the stack, as just before its last operand returned. What doing it goes on with is
`hthen` (`ThenK`): a call's or perform's aborts and result, a `with`'s rest. -/
theorem wp_thenDo {s s0 : State} {t : Then} {ts : List Ty} {R : Ty} {vs : List Value}
    {Γ Γk : Ctx} {env : Env} {T2 : Ty} {osk : List Node} {abk : Bool} {w n : Nat}
    (hwf : WfState p C s)
    (hp : s0.prog = p) (hfz : s0.frozen = none) (hna : s0.noalias = none) (hacts : NaOK s0)
    (hnb : NaBnd s0)
    (hobjs : s0.objs = s.objs)
    (hsc : ScopeInv { s0 with k := .args [] vs env t :: s0.k, mode := .ret .unit })
    (hpd : PendShape { s0 with k := .args [] vs env t :: s0.k, mode := .ret .unit })
    (hth : ThenTy p C (s0.store g) t ts R) (hlen : vs.length = ts.length)
    (hvs : ∀ (j : Nat) v, vs[j]? = some v → ∃ tj, ts[j]? = some tj ∧ VTy p (s0.store g) v tj)
    (hext : ∀ (j : Nat) v tj, vs[j]? = some v → ts[j]? = some tj →
      ExtS p (s0.store g) s0.cells.length tj v)
    (hreal : RealW p C (s0.store g) Γ env w) (henv : EnvOK w env) (hw : w ≤ s0.cells.length)
    (hnI : n ≤ s0.insts.length) (hfb : FinOK Γ env n s0.k)
    {ab2 : Bool} {aos : List Node}
    (hvx : ∀ (j : Nat) v tj, vs[j]? = some v → ts[j]? = some tj → isRefTy tj = true →
      ∃ osj, ValExt p (s0.store g) w Γ env v tj osj ∧ Γ.alive p osj = true ∧ osj ⊆ aos)
    (hthen : ThenK p C (s0.store g) (fun t' Γa => UTy p C (s0.store g) t' Γa env w n s0.k) t Γ env R
      ab2 Γk T2 osk aos) (hab2 : ab2 = true → abk = true)
    (hk : KTy p C (s0.store g) Γk env T2 osk abk w n s0.k)
    (hts : ThenSus p C (s0.store g) s0.k t) (hte : ThenEnv env t)
    (hsusΓ : SusOK (s0.store g) Γ env s0.k)
    (hbnd : Ctx.Bnd Γ)
    (hcnt : ∀ o, (vs.flatMap valObjs ++ cellObjs s0.cells ++ s0.k.flatMap frameObjs ++
      contsObjs s0.conts ++ instObjs s0.insts).count o ≤ (heldObjs s).count o) :
    WP (thenDo t vs env) s0 (Post p C) := by
  have hck := check₂_spec hwf.checked
  have hnames := check₂_enums hwf.checked
  have objsOK : ∀ s' : State, s'.objs = s.objs →
      (∀ o, (heldObjs s').count o ≤ (heldObjs s).count o) → ObjInv s' :=
    fun s' ho hc => objInv_le hwf.objects hc fun o _ ob h1 h2 => ⟨ob, ho ▸ h1, h2⟩
  -- the operands' frame leaves; what replaces it names only what it named
  have hpop : ∀ (s' : State) (push : List Frame), s'.insts = s0.insts → s'.k = push ++ s0.k →
      (∀ g ∈ push, frameInst g = []) →
      (∀ x, (x ∈ modeCaps s'.mode ∨ ∃ g ∈ push, x ∈ frameCaps g) →
        x ∈ envCaps env ∨ x ∈ thenCaps t) →
      Kept { s0 with k := .args [] vs env t :: s0.k, mode := .ret .unit } s' →
      (∀ g ∈ push, ∀ j l cn, g ≠ .resumeRet j l cn) → ScopeInv s' :=
    fun s' push hi hk' hpush hU hkept hpushR =>
      inv_pop (s := { s0 with k := .args [] vs env t :: s0.k, mode := .ret .unit }) hi rfl rfl hk'
        (by simp [liveFree]) hpush (fun x hx => by simpa [frameCaps] using hU x hx) hkept
        (fun _ _ _ h => nomatch h) hpushR hsc
  -- an instance the operands' target names is active
  have hlive : ∀ x ∈ thenCaps t, ∃ inst, s0.insts[x]? = some inst ∧ inst.active = true :=
    fun x hx => ScopeInv.active_top hsc rfl
      (plainF_of (.inr (by simp [liveFree])) (fun _ _ _ h => nomatch h)) x
      (by simp [frameCaps, hx])
  have hnbS : NaBnd { s0 with k := .args [] vs env t :: s0.k, mode := .ret .unit } :=
    NaBnd.step (pop := []) (push := [_]) hnb rfl rfl (by simp) (by simp [Frame.params?])
      (NaFw.of_eq rfl rfl rfl) fun a h => ⟨a, h, rfl, rfl⟩
  have hroots0 := hnb.roots_lt (σ := s0.store g) rfl rfl hk hw
  cases t with
  | fn fd ids =>
    simp only [ThenTy] at hth
    obtain ⟨Γu, hleU, hkill, hab, hR⟩ := hthen
    obtain ⟨hmem, rfl, rfl, hids, -, hcaps⟩ := hth
    have hplen : fd.params.length = vs.length := by simpa using hlen.symm
    have hnbox : (∀ v ∈ vs, ∀ o, v ≠ .box o) ∧ ∀ v ∈ vs, holdsBox v = false := by
      constructor <;> intro v hv <;> obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hv <;>
        obtain ⟨tj, -, hty⟩ := hvs j v hj
      · exact vty_ne_box hty
      · exact holdsBox_of_vty hty
    refine wp_thenDo_fn fd ids vs env hids.symm hplen hnbox ?_
    intro cenv r
    obtain ⟨hsl, hcl, o, ho, hoty, hofree, harr, hfos⟩ := fnOk_spec (hck.1 fd hmem)
    have hcw : Ctx.asCap (fnCtxW p C fd) =
        paramsCtx fd.params .ext ++ capsCtx fd.caps (fnSigs p C fd) := fnCtxW_asCapP
    let l := fd.params.zip vs
    -- the callee's hops: what its parameters reach below it (5c-res)
    let H := ArgHops (s0.store g) s0.cells.length vs (fd.params.map (·.ty))
    let σ0 : Store := ⟨s0.cells ++ newCells l, s0.objs, s0.insts, g, s0.conts, s0.writes, s0.acts,
      s0.parent, s0.writeVia⟩
    let σ' : Store := ⟨s0.cells ++ newCells l, s0.objs, s0.insts, g.setHops s0.cells.length H,
      s0.conts, s0.writes, s0.acts, s0.parent, s0.writeVia⟩
    have hcfwd : ∀ (c : Nat) (cell : Cell), (s0.store g).cells[c]? = some cell →
        σ'.cells[c]? = some cell := fun c cell h => by
      have h' : s0.cells[c]? = some cell := h
      show (s0.cells ++ newCells l)[c]? = _
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h').1]; exact h'
    have hagree0 : StoreAgree (· < s0.cells.length) (s0.store g) σ0 :=
      storeAgree_append _ _ _ _ _ (fun _ h => h) (newCells_noCont hvs)
    -- a caller without cells of its own has operands with no hop
    have hHw : w = s0.cells.length → ∀ c u, ¬ H c u := fun hwL =>
      argHops_none hreal henv hvx hwL
    have hLw : (∀ c, c < s0.cells.length → c < w) → w = s0.cells.length := fun hx => by
      rcases Nat.eq_zero_or_pos s0.cells.length with h0 | h0
      · omega
      · have := hx _ (Nat.sub_lt h0 Nat.one_pos); omega
    have hagree : StoreAgree (· < w) (s0.store g) σ' :=
      (hagree0.weaken fun c hc => Nat.lt_of_lt_of_le hc hw).setHops s0.cells.length H
        fun hx => ⟨fun c u h => absurd h (hHw (hLw hx) c u), fun hl => absurd hl (Nat.lt_irrefl _)⟩
    have hcellsr : cellsOf r.1 = (List.range' s0.cells.length l.length).reverse := by
      simp only [r, cellsOf_bindLoop, cenv, capEnv_foldl, List.append_nil, cellsOf_caps]; rfl
    have hreal' : RealW p C σ' Γu env w :=
      RealW.mono_cells hagree.objs hagree.insts
        (fun c hc => hagree0.cells c (real_cells_lt hreal.real c hc)) (fun c hc => hagree.cells c hc)
        (hagree.hops_grow fun _ hc => hc) (sf_writesOff_eq rfl) (FldAll.of_insts rfl).ref
        (SelfKeep.of_insts rfl)
        (real_mono' hagree.objs hagree.insts
          (fun c hc => hagree0.cells c (real_cells_lt hreal.real c hc)) (SelfKeep.of_insts rfl)
          (realW_le hleU hreal).real) rfl (realW_le hleU hreal)
    have hfbU := FinOK.le hleU hfb
    -- the callee's instances are the capability arguments, capabilities of the caller
    have hcallee : ∀ m x, envInst r.1 m = some x → x ∈ ids := fun m x hx => by
      have key : ∀ b, envAt r.1 m = some b → (b = .cap x ∨ b = .selfInst x) → x ∈ ids :=
        fun b hb hbx => by
          obtain ⟨y, hy⟩ := envAt_mem hb
          rcases mem_bindLoop _ _ _ _ hy with ⟨c, rfl⟩ | hy
          · rcases hbx with h | h <;> cases h
          simp only [cenv, capEnv_foldl, List.append_nil, List.mem_reverse, List.mem_map] at hy
          obtain ⟨⟨q, c⟩, hm, he⟩ := hy
          cases he
          rcases hbx with h | h <;> cases h
          exact (List.of_mem_zip hm).2
      rcases envInst_bind hx with h | h
      · exact key _ h (.inl rfl)
      · exact key _ h (.inr rfl)
    have hunder : Under σ' Γu env n r.1 :=
      ⟨fun j ⟨m, x, h1, h2⟩ => .inl (by
        obtain ⟨n', hn'⟩ := hte x (hcallee m x h1)
        exact ⟨n', x, hn', h2⟩),
       fun m x h1 => by
        obtain ⟨inst, hx, -⟩ := hlive x (by simpa [thenCaps] using hcallee m x h1)
        exact (List.getElem?_eq_some_iff.mp hx).1,
       -- the use killed the borrows of what the callee's capabilities may enter
       fun nn r' c cell x f ep _ hn hl hce hcell hv hx ⟨m, y, h1, h2⟩ => by
        obtain ⟨l, hl', hk⟩ := hkill.1 y (hcallee m y h1)
        exact avoid_of_kill hreal' hl' hk nn r' c cell x f ep hn hl hce hcell hv hx h2⟩
    have hnoS : ∀ x ∈ Ctx.asCap (fnCtxW p C fd), ∀ hn own, x.2 ≠ .selfS hn own := by
      rw [hcw]
      intro x hx hn own he
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨q, -, rfl⟩ := paramsCtx_mem hx
        rcases paramE_cases q.ty .ext with ⟨h, -⟩ | ⟨h, -⟩ <;> simp only [h] at he <;> cases he
      · simp only [capsCtx, List.mem_map] at hx
        obtain ⟨⟨c, s⟩, -, rfl⟩ := hx; cases he
    have hslt : SelfLt env s0.insts.length := real_selfs_lt hreal.real
    have hcs : ∀ c ∈ r.2, c ∈ cellsOf r.1 := fun c hc => by
      simp only [r, bindLoop_cells, List.nil_append] at hc
      rw [hcellsr, List.mem_reverse]; exact hc
    -- the callee's parameters and capabilities
    have hrealℓ : Real p C σ' (fnCtx p C fd) r.1 := by
      have hcaps' : Real p C σ' (capsCtx fd.caps (fnSigs p C fd)) cenv := by
        have := real_reverse (real_caps (p := p) (C := C) (σ := σ') fd.caps (fnSigs p C fd) ids
          hsl.symm hids.symm fun j b i h1 h2 => serves_mono hagree.insts (hcaps j b i h1 h2))
        simp only [cenv, capEnv_foldl, List.append_nil, capsCtx, List.map_reverse]
        exact this
      have := real_bindLoop (p := p) l s0.cells.length cenv [] _ (fun j q v hj => ?_) hcaps'
      · have hmap : (l.map fun (q, _) => (q.name, Entry.loc q.ty true)) =
            fd.params.map fun q => (q.name, Entry.loc q.ty true) := by
          have := List.map_fst_zip (l₁ := fd.params) (l₂ := vs) (by omega)
          rw [← this, List.map_map]; rfl
        rw [hmap, ← List.map_reverse] at this
        exact this
      · refine ⟨?_, ?_⟩
        · show (s0.cells ++ newCells l)[s0.cells.length + j]? = _
          rw [List.getElem?_append_right (by simp)]
          simp [newCells, hj]
        · obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hj
          obtain ⟨tj, h3, h4⟩ := hvs j v h2
          simp only [List.getElem?_map, h1, Option.map_some, Option.some.injEq] at h3
          subst h3; exact vty_mono hagree.objs h4
    have hrealc : Real p C σ' (paramsCtx fd.params .ext ++ capsCtx fd.caps (fnSigs p C fd)) r.1 :=
      real_paramsE (X := capsCtx fd.caps (fnSigs p C fd)) fd.params.reverse
        (fun q hq => isMutRef_of_tyW4 (frag_fn_params hwf.frag hmem q (List.mem_reverse.mp hq)))
        hrealℓ
    have hold : Ctx.Old (fnCtx p C fd) := by
      unfold fnCtx
      exact Ctx.Old.append (fun x hx => by obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx; rfl)
        (plain_caps _ _).2
    have hcapS : ∀ x, Ctx.capSig (paramsCtx fd.params .ext ++ capsCtx fd.caps (fnSigs p C fd)) x =
        Ctx.capSig (fnCtx p C fd) x := fun x => capSig_paramsE (o := .ext) x fd.params.reverse
    -- the callee's entry context: no borrow but the parameters', which point into `ext`
    have hE0 : ∀ x ∈ fnCtxW p C fd, Entry.noRef x.2 = true ∨
        ∃ q ∈ fd.params, isRefTy q.ty = true ∧ x.2 = .ref ⟨q.ty, [.ext], false, false⟩ := by
      intro x hx
      unfold fnCtxW at hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨q, hq, rfl⟩ := paramsCtx_mem hx
        rcases paramE_cases q.ty .ext with ⟨h, hr⟩ | ⟨h, hr⟩ <;> simp only [h]
        · exact .inl (by simp [Entry.noRef, hr])
        · exact .inr ⟨q, hq, hr, rfl⟩
      · refine .inl (Ctx.NoRef.asCap_iff.mp ?_ _ hx)
        rw [capsCtxW_asCap]; exact (plain_caps _ _).1
    have hNoRefW : W4.fnRef fd = false → Ctx.NoRef (fnCtxW p C fd) := fun hfr x hx => by
      rcases hE0 x hx with h | ⟨q, hq, hr, -⟩
      · exact h
      · simp only [W4.fnRef, List.any_eq_false] at hfr; exact absurd hr (hfr q hq)
    have hbndW : Ctx.Bnd (fnCtxW p C fd) := ⟨fun n' rr hn => by
      obtain ⟨y, hy⟩ := Ctx.ent_mem hn
      rcases hE0 _ hy with h | ⟨q, -, -, h⟩
      · simp [Entry.noRef] at h
      · simp only [Entry.ref.injEq] at h; subst h
        intro o ho m hm; simp only [List.mem_singleton] at ho; subst ho; simp [Node.lvl] at hm,
      fnCtxW_instBnd fd⟩
    have hnoL : ∀ y t, (y, Entry.loc t false) ∉ Ctx.asCap (fnCtxW p C fd) := by
      rw [hcw]
      intro y t hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨q, -, he⟩ := paramsCtx_mem hx
        simp only [Prod.mk.injEq] at he
        rcases paramE_cases q.ty .ext with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at he <;> simp at he
      · exact capsCtx_notLoc _ hx t rfl
    -- each borrow parameter holds its operand: `ExtOK` at the callee's watermark (5c-res-b: the
    -- entry at a level and the cell it binds are the same parameter's)
    have hcen : ∀ y c, (y, Bind.cell c) ∉ cenv := fun y c h => by
      simp only [cenv, capEnv_foldl, List.append_nil, List.mem_reverse, List.mem_map] at h
      obtain ⟨⟨q, c'⟩, -, he⟩ := h
      cases he
    have hlenX : (capsCtxW p ((C.loans.lookup fd.name).getD []) ((C.modes.lookup fd.name).getD [])
        fd.caps (fnSigs p C fd)).length = cenv.length := by
      rw [capsCtxW_length]
      simp [cenv, List.length_zip, hsl, hids]
    have hxE : ∀ n' rr c cell v, (fnCtxW p C fd).ent n' = some (.ref rr) →
        envAt r.1 n' = some (.cell c) → σ'.cells[c]? = some cell → cell.val = some v →
        ExtOK p σ' s0.cells.length rr.ty v := by
      intro n' rr c cell v hn hce hcell hv
      have hc := envAt_cell_mem hce
      obtain ⟨j, q, hqj, rfl, rfl, hqr⟩ := param_at (ps := fd.params) (vs := vs) hcen hlenX hn hce
      obtain ⟨u, hu⟩ : ∃ u, q.ty = .ref u := by
        have h4 := frag_fn_params hwf.frag hmem q (List.mem_of_getElem? hqj)
        cases h : q.ty <;> simp_all [isRefTy, W4.tyW4, tyW2]
      rw [hcellsr, List.mem_reverse, List.mem_range'_1] at hc
      have hj : j < l.length := by omega
      obtain ⟨⟨pj, vj⟩, hlj⟩ : ∃ x, l[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
      have hcj : σ'.cells[s0.cells.length + j]? = some ⟨pj.name, some vj, true⟩ := by
        show (s0.cells ++ newCells l)[s0.cells.length + j]? = _
        rw [List.getElem?_append_right (by simp)]
        simp [newCells, hlj]
      rw [hcj] at hcell; cases hcell
      simp only [Option.some.injEq] at hv; subst hv
      obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hlj
      obtain rfl : pj = q := by rw [h1] at hqj; exact Option.some.inj hqj
      show ExtOK p σ' s0.cells.length pj.ty vj
      cases vj with
      | ref lv ep =>
        -- the chain below the callee, through the hops recorded for it (5c-res)
        have hlt : s0.cells.length < σ'.cells.length := by
          show s0.cells.length < (s0.cells ++ newCells l).length
          simp [newCells]; omega
        refine extR_of_hops (extR_mono hagree.objs (fun c hc => hagree0.cells c hc)
          (sf_writesOff_eq rfl) (hext j _ pj.ty h2 (by simp [h1]))) fun c u hh => ⟨hlt, ?_⟩
        show (g.setHops s0.cells.length H).hops s0.cells.length c u
        simp only [Ghost.setHops]
        exact ⟨j, _, pj.ty, h2, by simp [h1],
          Hop.mono (σ := σ') (σ' := s0.store g) (fun c hc => (hagree0.cells c hc).symm) hh⟩
      | _ => simp only [hu, ExtR]
    -- the callee's capability arguments find their delimiters below the `call` frame
    have hsus : SusOK σ' (fnCtx p C fd) r.1 (.call r.2 :: s0.k) := by
      intro x i sg hl hf
      rcases lookup_bindLoop _ _ _ _ hl with ⟨c, hc⟩ | hli'
      · cases hc
      have hf0 : Ctx.find ((fd.params.reverse.map fun (q : Param) =>
          (q.name, Entry.loc q.ty true)) ++ capsCtx fd.caps (fnSigs p C fd)) x =
          some (.cap sg) := Ctx.find_cap_of_capSig hold hf
      have hfs' := find_append_cap (fun x hx => by
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx; exact .inr ⟨q.ty, true, rfl⟩) hf0
      obtain ⟨j, -, -, -, hjs, hjc⟩ := capsCtx_find_lookup hsl hids hfs' hli'
      obtain ⟨h1, h2⟩ := hts j sg i hjs hjc
      exact ⟨inBodyS_push (X := [.call r.2]) (freshWB_of (by simp))
          (inBodyS_mono hagree.insts h1),
        inBodyH_push (X := [.call r.2]) (freshWB_of (by simp)) (inBodyH_mono hagree.insts h2)⟩
    -- the entry cover: the callee's capabilities are its `capsCtxW` parameters, whose modes and
    -- loan pairs the call site checked (`callUse`, 5c-op-d)
    have hcovF : Cover p σ' (fnCtxW p C fd) r.1 := by
      cases hst : stateful p
      · exact Cover.of_stateless (fnCtxW_instBnd fd) hst
      have hentC : ∀ m, m < ids.length → ∃ s, (fnCtxW p C fd).ent m =
          some (capWE ((C.loans.lookup fd.name).getD []) ((C.modes.lookup fd.name).getD []) s m) := by
        intro m hm
        unfold fnCtxW
        rw [Ctx.ent_pend _ (by rw [capsCtxW_length, List.length_zip]; omega)]
        exact capsCtxW_ent hst (by rw [List.length_zip]; omega)
      obtain ⟨ls, halign, hmok, hlb, -⟩ := hkill.2
      refine Cover.of_capsW (fnCtxW_instBnd fd) (fun m c hm => ?_) (fun m x hx => ?_)
        (modesOK_of_site hreal' halign hmok) (loansOK_of_site hreal' halign hlb)
      · rcases envAt_fnEnv_cases hids hm with ⟨c', h1, h2⟩ | ⟨c', h2⟩ <;> cases h2
        exact ⟨h1, hentC m (List.getElem?_eq_some_iff.mp h1).1⟩
      · rcases envInst_bind hx with h3 | h3 <;>
          rcases envAt_fnEnv_cases hids h3 with ⟨c', h1, h2⟩ | ⟨c', h2⟩ <;> cases h2
        exact .inl ⟨h1, hentC m (List.getElem?_eq_some_iff.mp h1).1⟩
    -- what the callee may enter has the fields its clauses name: the call's use passed
    -- `Ctx.reentryOk` (`FinOwned`, step 6d)
    have hpresF : PresEnv p σ' (fnCtxW p C fd) r.1 := by
      obtain ⟨ls, halign, -, -, hown⟩ := hkill.2
      intro hg x m j hm hen _
      obtain ⟨a, ha⟩ := List.mem_iff_getElem?.mp (hcallee m j hm)
      obtain ⟨l, hla, hl⟩ := halign a j ha
      exact clausePres_of_use hreal' (fun x' inst' hd' caps' hi' hk' ha' q hq hc => by
          have hfi := hsc.fields x' inst' hi'
          rw [hk'] at hfi
          exact hfi.2.2.2.1 ha' q hq (by simpa [hp] using hc))
        hg hl (List.mem_of_getElem? hla) hown hen
    have hge : ∀ c ∈ r.2, s0.cells.length ≤ c := fun c hc => by
      have := hcs c hc
      rw [hcellsr, List.mem_reverse, List.mem_range'_1] at this
      exact this.1
    have hpinR : ∀ c, r.2.head? = some c → c ≤ s0.cells.length := fun c hc => by
      have hr2 : r.2 = List.range' s0.cells.length l.length := by
        simp only [r, bindLoop_cells, List.nil_append]; rfl
      rw [hr2] at hc
      cases hl : l.length with
      | zero => simp [hl] at hc
      | succ m => simp [hl, List.range'_succ] at hc; omega
    refine wp_naEnter_post (frag_fn_noRefMut hwf.frag hmem) hcs
      (paramsRoot_new (cells0 := s0.cells) rfl hge
        (argsRoot_of_extR (frag_fn_noRefMut hwf.frag hmem) hvs fun j v u hj ht => hext j v _ hj ht))
      rfl
      (paramsLt_new (cells0 := s0.cells) rfl hge
        (argsLt_of_extR (frag_fn_noRefMut hwf.frag hmem) hvs fun j v u hj ht => hext j v _ hj ht))
      ?_
    have hroots := hnb.roots_lt (σ := s0.store g) rfl rfl hk hw
    refine ⟨hp, hwf.checked, hwf.frag, ⟨g.setHops s0.cells.length H, ?_⟩, ?_, ?_, hfz, hna, hacts,
      hnb.push1 rfl (NaFw.app rfl (newCells_noCont hvs) rfl rfl) rfl
        (fun F ⟨_, _, _, _, _, _, he, _⟩ => by cases he)
        (fun a ha r0 hr cs0 hcs0 c hc => by
          simp only [Frame.params?, Option.some.injEq] at hcs0; subst hcs0
          exact Nat.lt_of_lt_of_le (hroots a ha r0 hr) (hge c hc)),
      hpd.pop1 rfl [.call _]⟩
    · refine ⟨fnCtxW p C fd, o.ctx, o, s0.cells.length, s0.insts.length,
        RealW.of_outer (.inl rfl) (real_asCap.mp (by rw [hcw]; exact hrealc))
          (fun x hx => (hE0 x hx).imp id fun ⟨q, _, _, h⟩ => ⟨q.ty, h⟩)
          (fun y t hm => absurd (Ctx.mem_asCap hm) (hnoL y t))
          (SelfFree.of_noClause fun ⟨y, e⟩ hx hn he => hnoS _ (Ctx.mem_asCap hx) hn none (by
            simp only at he ⊢; subst he; rfl))
          (finReach_of_noOwn fun x hx hn fs => hnoS x hx hn _) (UnitCaps.fnW fd) hcovF
          (selfU_fnCtxW C fd) hpresF
          (fun _ => hxE), ?_, by simp,
        by simp,
        FinOK.asCap_iff.mp ⟨FinAll.of_noOwn fun x hx hn fs => hnoS x hx hn _,
          FinAll.of_noOwn fun x hx hn fs => hnoS x hx hn _⟩, ho,
        fun _ => Ctx.Le.refl _, ?_, ?_, .inl ⟨W4.exprInW4m_of_finInM _ (frag_fn hwf.frag hmem).1,
          selfOK_asCap (selfOK_noFin fun x hx hn fs => hnoS x hx hn _),
          frag_fn_argsIn hwf.frag hmem⟩,
        susOK_asCap.mp (by
          rw [hcw]; exact fun x i s hl hf => hsus x i s hl (by rw [← hcapS x]; exact hf)),
        hbndW⟩
      · refine ⟨?_, fun c hc => ?_⟩
        · rw [hcellsr, List.pairwise_reverse]
          exact List.pairwise_lt_range' 1 (by omega)
        · rw [hcellsr, List.mem_reverse, List.mem_range'_1] at hc; exact hc.1
      · -- the `call` frame
        have hk' := kty_mono_keep (hagree.e0 rfl) (InstKeep.of_insts rfl) (PendFz.of_append rfl rfl) hk
        show KTy _ _ _ _ _ _ _ _ _ _ (Frame.call r.2 :: s0.k)
        rw [KTy]
        refine ⟨hcs, hpinR, fun hn => ⟨hofree hn, fun hr => ?_⟩, ?_⟩
        · -- a borrow result's origins are its parameters' referents, or capability states, and
          -- name levels the context has (5c-res, 5c-res-c)
          have hos : ∀ x ∈ o.os, x = .ext ∨ ∃ m, x = .state m :=
            fun x hx => by
              have := hfos x (by unfold tyOs; rw [ite_eq_left hr]; exact Ctx.reachF_self _ _ _ hx)
              cases x <;> simp_all [fnOsOk]
          refine ⟨⟨fun hs => ?_, ?_⟩, hos⟩
          · rcases hos _ hs with h | ⟨_, h⟩ <;> cases h
          · have := (chk_bnd hwf.frag fd.body ho (frag_fn_argsIn hwf.frag hmem) hbndW).2
            rw [(chk_gle fd.body ho).length]; exact this
        by_cases hRn : fd.ret = .never
        · have : o.ty = .never := by rcases hoty with h | h <;> simp_all
          refine ⟨Γu, env, w, n, abk, osk, hreal', hunder, henv, real_cells_lt hreal.real, hw,
            hslt, hnI, hfbU, fun h => by rw [this] at h; simp [isRefTy] at h,
            fun h => by rw [this] at h; simp [isRefTy] at h, ?_⟩
          rw [this]; exact kty_never hk'
        · obtain ⟨rfl, hle, hos2, hres⟩ := hR hRn
          refine ⟨Γk, env, w, n, abk, osk, realW_le hle hreal',
            ⟨hunder.nest, hunder.old, Avoid.pw (Ctx.Pw.weaker_of_le hle) hunder.avoid⟩, henv,
            real_cells_lt hreal.real, hw, hslt, hnI, FinOK.le hle hfbU, ?_, ?_, ?_⟩
          · -- each hop the callee reaches is rooted in the caller under the result's origins
            intro hr c u ep wr hc hfc hie
            have hR' : isRefTy fd.ret = true := by
              rcases hoty with h | h
              · rw [← h]; exact hr
              · rw [h] at hr; simp [isRefTy] at hr
            have hc' : H c u := by
              have : (g.setHops s0.cells.length H).hops s0.cells.length c u := hc
              simpa [Ghost.setHops] using this
            obtain ⟨j, v, t, hj, htj, hh⟩ := hc'
            obtain ⟨u0, rfl⟩ := hh.ref_ty
            obtain ⟨osj, hvj, halj, hsub⟩ := hvx j v _ hj (by simpa using htj) rfl
            intro l ep' u' _ hv ht hlive
            cases hv; cases ht
            have hsk : Γu.reach aos ⊆ osk := by
              have := hos2; unfold tyOs at this; rwa [ite_eq_left hR'] at this
            have hst : Node.stale ∉ Γu.reach aos := fun h => hlive.1 (hsk h)
            have hsub2 : Γ.reach osj ⊆ osk := fun x hx =>
              hsk (Ctx.reach_weaker (Ctx.Pw.weaker_of_le hleU) hst (Ctx.reach_mono hsub hx))
            rcases hop_rooted hreal hh hvj (osLive_of_alive (Ctx.alive_reach halj)) with
              ⟨m, c', rfl, hm, hce, hty, hnc, hnm⟩ | ⟨hx, hext⟩ | hpr | hop
            · exact .inl (locRooted_pw (Ctx.Pw.weaker_of_le (hleU.trans hle)) hsub2
                (.inl ⟨m, c', hm, hce, rfl, hty, hnc, hnm⟩))
            · exact .inr (.inl ⟨hx.mono hsub2, extOK_mono hagree.objs (fun c hc => hagree.cells c hc)
                (hagree.hops_grow fun _ hc => hc) (sf_writesOff_eq rfl)
                (hext ep wr (sf_frozenOK_of_fwd hcfwd rfl (FzKeep.of_insts rfl) hfc) hie)⟩)
            · -- a payload of a caller's local (decision 797): its origins are the result's
              exact .inl (LocRooted.mono hagree.insts (locRooted_pw
                (Ctx.Pw.weaker_of_le (hleU.trans hle)) hsub2 (.inr (.inr (.inr (.inl hpr))))))
            · exact .inr (.inr ((hop.mono_os hsub2).mono hagree.objs
                (fun c hc => hagree.cells c hc)))
          · -- each field of handler state a capability of the callee enters is rooted in the
            -- caller under the result's origins (`callBorrows`, 5c-res-c)
            intro hr m c hm hc
            have hR' : isRefTy fd.ret = true := by
              rcases hoty with h | h
              · rw [← h]; exact hr
              · rw [h] at hr; simp [isRefTy] at hr
            have hmb : m ∈ (C.borrows.lookup fd.name).getD [] := by
              have := hfos (.state m) (by
                unfold tyOs; rw [ite_eq_left hr]; exact Ctx.reachF_self _ _ _ hm)
              simpa [fnOsOk] using this
            have hcm : ids[m]? = some c := by
              rcases envInst_bind hc with h3 | h3 <;>
                rcases envAt_fnEnv_cases hids h3 with ⟨c', h1, h2⟩ | ⟨c', h2⟩ <;> cases h2
              exact h1
            obtain ⟨l, hl, hsub⟩ := hres hR' m c hmb hcm
            exact ResRoot.pw (Ctx.Pw.weaker_of_le hle) (resRoot_call hreal'.rooted hl hsub)
          rcases hoty with h | h
          · rw [h]; exact hk'
          · rw [h]; exact kty_never hk'
      · -- the callee's abort path: its parameters are consumed, then the caller's abort path to
        -- the capability argument's targets, if it can abort
        refine ⟨fun x hx => ?_, fun ra hra => ⟨fun hv => absurd (fnArrOk_spec (harr ra hra)).1 hv,
          fun Γa hg _ hf t ht => ?_⟩⟩
        · simp only [r, envCaps_bindLoop, cenv, capEnv_foldl, List.append_nil] at hx
          obtain ⟨q, hq⟩ := mem_envCaps_caps _ hx
          obtain ⟨j, h1, h2⟩ := mem_zip_idx hq
          have hj : j < (fnSigs p C fd).length := by
            have := (List.getElem?_eq_some_iff.mp h1).1; omega
          exact serves_inst (serves_mono hagree.insts
            (hcaps j _ x (List.getElem?_eq_getElem hj) h2))
        · have hlk : ∃ b, lookup r.1 ra.cap = some b ∧ (∀ c, b ≠ .cell c) ∧
              ThenTgt p C (s0.store g) (.fn fd ids) t := by
            rcases ht with ⟨i, sg, hli, hfs, hca, hti⟩ | ⟨i, hli, -⟩
            · rcases lookup_bindLoop _ _ _ _ hli with ⟨c, hc⟩ | hli'
              · cases hc
              replace hfs : Ctx.capSig (fnCtx p C fd) ra.cap = some sg := by
                rw [← hcapS, ← hcw, Ctx.capSig_asCap]; exact hfs
              have hfs0 : Ctx.find ((fd.params.reverse.map fun (q : Param) =>
                  (q.name, Entry.loc q.ty true)) ++ capsCtx fd.caps (fnSigs p C fd)) ra.cap =
                  some (.cap sg) := Ctx.find_cap_of_capSig hold hfs
              have hfs' := find_append_cap (fun x hx => by
                obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx; exact .inr ⟨q.ty, true, rfl⟩) hfs0
              obtain ⟨j, q, hq, hqn, hjs, hjc⟩ := capsCtx_find_lookup hsl hids hfs' hli'
              refine ⟨_, hli, (fun _ h => by cases h), ?_⟩
              simp only [ThenTgt]
              have hI : InstsLe σ' (s0.store g) := InstsLe.of_eq rfl rfl
              -- the call bound the caller reads for parameter `j`, which lists each op of the
              -- abort at an aborting kind (`fnArrOk`)
              have hjN : j < (fnCalls p C fd).length := by
                rw [hcl]; exact (List.getElem?_eq_some_iff.mp hq).1
              have hjb : (fnCalls p C fd)[j]? = some (fnCalls p C fd)[j] := List.getElem?_eq_getElem hjN
              have hmem : (q, (fnCalls p C fd)[j]) ∈ fd.caps.zip (fnCalls p C fd) :=
                List.mem_iff_getElem?.mpr ⟨j, List.getElem?_zip_eq_some.mpr ⟨hq, hjb⟩⟩
              have hab := ((fnArrOk_spec (harr ra hra)).2.2 q _ hmem hqn).2
              have hN : ∀ o ∈ ra.ops, ∃ k, (fnCalls p C fd)[j].kinds.lookup o = some k ∧
                  kindAb k = true := fun o ho => by
                have := hab o ho
                cases hk : (fnCalls p C fd)[j].kinds.lookup o with
                | none => simp [hk] at this
                | some k => simp only [hk, Option.any_some] at this; exact ⟨k, rfl, this⟩
              -- the op the abort is by: the one it ends at `i` by, or the one whose clause escapes
              rcases Tgt.single hti with rfl | ⟨o, ho, hao, hto⟩
              · obtain ⟨op, -, -, -, h3, hop⟩ := hca
                obtain ⟨k, h1, h2⟩ := hN op hop
                exact ⟨j, _, _, op, hjb, hjc,
                  canAb_mono hI ⟨op, k, h1, h2, h3, List.mem_singleton_self _⟩, .refl _ _⟩
              · obtain ⟨k, hk, hab⟩ := hN o ho
                exact ⟨j, _, i, o, hjb, hjc,
                  canAb_mono hI ⟨o, k, hk, hab, hao, List.mem_singleton_self _⟩,
                  tgt_mono hI hto⟩
            · rcases lookup_fnEnv hli with ⟨c, hc⟩ | ⟨j, q, c, -, -, -, hb⟩
              · cases hc
              · cases hb
          obtain ⟨b, hlb, hbc, htt⟩ := hlk
          show UTy _ _ _ _ _ _ _ _ (Frame.call r.2 :: s0.k)
          rw [UTy]
          refine ⟨?_, hcs, hpinR, Γu, env, w, n, hreal', hunder, henv, real_cells_lt hreal.real, hw,
            hslt, hnI, hfbU,
            uty_mono_keep (hagree.e0 rfl) (InstKeep.of_insts rfl) (PendFz.of_append rfl rfl)
              (hab t htt)⟩
          have hg' : Ctx.GLe p (Ctx.asCap Γa)
              (paramsCtx fd.params .ext ++ capsCtx fd.caps (fnSigs p C fd)) := hcw ▸ hg.asCap
          have hf' : (Ctx.asCap Γa).abortFreeTo p ra.cap = true := by
            rw [Ctx.abortFreeTo_asCap]; exact hf
          rw [← Ctx.mdFree_asCap]
          refine mdFree_of_abortFreeToE (fun x hx => ?_) (fun x hx => ?_) hrealc hg' hlb hbc hf'
          · obtain ⟨q, -, rfl⟩ := paramsCtx_mem hx
            rcases paramE_cases q.ty .ext with ⟨h, -⟩ | ⟨h, -⟩ <;> simp only [h]
            · exact .inl ⟨q.ty, true, rfl⟩
            · exact .inr ⟨_, rfl⟩
          · simp only [capsCtx, List.mem_map] at hx
            obtain ⟨⟨c, s⟩, -, rfl⟩ := hx
            exact .inr (.inl ⟨s, rfl⟩)
    · refine objsOK _ hobjs fun o => ?_
      have := hcnt o
      simp only [heldObjs, modeObjs, frameObjs, cellObjs_append,
        cellObjs_newCells _ _ hplen, List.flatMap_cons, List.count_append, List.nil_append] at this ⊢
      omega
    · refine hpop _ [.call r.2] rfl rfl (by simp [frameInst]) (fun x hx => .inr ?_)
        (Kept.of_agree (g := g) hagree0) (by simp)
      simp only [modeCaps, frameCaps, List.mem_singleton, exists_eq_left, List.not_mem_nil,
        or_false, r, envCaps_bindLoop, cenv, capEnv_foldl, List.append_nil] at hx
      obtain ⟨q, hq⟩ := mem_envCaps_caps _ hx
      exact List.of_mem_zip hq |>.2
  | perform i op =>
    simp only [ThenTy] at hth
    obtain ⟨Γu, hleU, ⟨mi, hmi, hki, hfo⟩, hab, hR⟩ := hthen
    have hrealU := realW_le hleU hreal
    have hfbU := FinOK.le hleU hfb
    -- what the clause's instance may enter has the fields its clauses name (step 6d): the use
    -- passed `Ctx.reentryOk` (`FinOwned`)
    have hpresI : FinGuard p → ∀ x, Enters (s0.store g) i x → ClausePres p (s0.store g) x :=
      fun hg x hx => clausePres_of_use hrealU (fun x' inst' hd' caps' hi' hk' ha' q hq hc => by
          have hfi := hsc.fields x' inst' hi'
          rw [hk'] at hfi
          exact hfi.2.2.2.1 ha' q hq (by simpa [hp] using hc))
        hg hmi (List.mem_singleton_self _) hfo hx
    obtain ⟨sg, k, od, hserv, hkop, hod, rfl, rfl⟩ := hth
    obtain ⟨inst0, hi0, hact⟩ := hlive i (by simp [thenCaps])
    have hU0 : AbAt (s0.store g) i op → UTy p C (s0.store g) i Γu env w n s0.k := fun h =>
      hab i (by simp only [ThenTgt]; exact ⟨h, .refl i _⟩)
    cases hserv with
    | root hi hkind heff hk0 hle hret =>
      rename_i inst e k0
      change s0.insts[i]? = some inst at hi
      rw [hi0] at hi; cases hi
      subst heff
      simp only [thenDo]
      refine wp_perform_root op vs hi0 hact hkind hfz hna (fun hab' => ?_) (fun hret' tr => ?_)
      · have hk0' : k0 = .raise := by simp [rootKind, hab'] at hk0; exact hk0.symm
        subst hk0'
        have := kindLe_raise (hle op k hkop); subst this
        refine ⟨hp, hwf.checked, hwf.frag, ⟨g, ?_, Γu, env, w, n, hrealU, henv, hw, hnI,
          hfbU,
          hU0 ⟨inst0, hi0, .inl ⟨_, hkind, hab'⟩⟩⟩,
          objsOK _ hobjs fun o => ?_, hpop _ [] rfl rfl (by simp) (fun x hx => ?_)
            (Kept.of_eq rfl rfl) (by simp), hfz, hna, hacts,
            hnb.same rfl (NaFw.of_eq rfl rfl rfl) rfl, hpd.pop1 rfl []⟩
        · simp only [PayOK]; exact .inl ⟨inst0, sg.effect, hi0, hkind⟩
        · have := hcnt o
          simp only [heldObjs, modeObjs, payObjs, List.count_append] at this ⊢
          omega
        · simp [modeCaps] at hx
      · have hk0' : k0 = .tail := by simp [rootKind, hret'] at hk0; exact hk0.symm
        subst hk0'
        have hR' : opTy k od = .unit := by
          rw [opTy_of_le (hle op k hkop) (.inl rfl)]
          simp [hret hret' od (findOp_mem hod)]
        obtain ⟨hT2, hle', -⟩ := hR (by simp [hR'])
        rw [hR'] at hT2; subst hT2
        refine ⟨hp, hwf.checked, hwf.frag, ⟨g, Γk, env, .unit, [], abk, w, n, realW_le hle' hrealU,
          henv, hw, hnI, FinOK.le hle' hfbU, ValW.of_vty trivial rfl,
          kty_os_sub (List.nil_subset _) hk⟩, objsOK _ hobjs fun o => ?_,
          hpop _ [] rfl rfl (by simp) (fun x hx => ?_)
            (Kept.of_eq rfl rfl) (by simp), hfz, hna, hacts,
            hnb.same rfl (NaFw.of_eq rfl rfl rfl) rfl, hpd.pop1 rfl []⟩
        · have := hcnt o
          simp only [heldObjs, modeObjs, valObjs, List.count_append, List.nil_append] at this ⊢
          omega
        · simp [modeCaps] at hx
    | user hi hkind hfind hce hceh hcl hcaps heff hcls hgce hfc hmo hlo =>
      rename_i inst h caps ce
      change s0.insts[i]? = some inst at hi
      rw [hi0] at hi; cases hi
      obtain ⟨cl, hfcl, hkcl⟩ := hcls op k hkop
      obtain ⟨h', hf', hok, -⟩ := certOk_spec (hck.2.2.2 ce hce)
      rw [hceh, hfind] at hf'; cases hf'
      obtain ⟨-, -, hcls'⟩ := handlerOk_spec hok
      have hclm : cl ∈ h.clauses := List.mem_of_find?_eq_some hfcl
      have hclop : cl.op = op := by simpa using List.find?_some hfcl
      obtain ⟨od', hod', -, hpty, o, ho, hout⟩ := clauseOk_spec (hcls' cl hclm)
      rw [hclop, ← heff, hod] at hod'; cases hod'
      have hplen : cl.params.length = vs.length := by
        have := congrArg List.length hpty
        simp only [List.length_map] at this hlen; omega
      have hvs0 := hvs
      rw [← hpty] at hvs
      -- the clause's hops: what its parameters reach below it (5c-op-a)
      let H := ArgHops (s0.store g) s0.cells.length vs (cl.params.map (·.ty))
      have hHL : ∀ l u, H l u → ∃ c, l.root = .cell c ∧ c < s0.cells.length :=
        fun l u ⟨_, _, _, _, _, hh⟩ => let ⟨c, hl, hc⟩ := hh.lt; ⟨c, Loc.root_of_cases hl, hc⟩
      have hLw : (∀ c, c < s0.cells.length → c < w) → w = s0.cells.length := fun hx => by
        rcases Nat.eq_zero_or_pos s0.cells.length with h0 | h0
        · omega
        · have := hx _ (Nat.sub_lt h0 Nat.one_pos); omega
      have hHw : w = s0.cells.length → ∀ c u, ¬ H c u := fun hwL =>
        argHops_none hreal henv (fun j v tj hj ht hr => hvx j v tj hj (by rw [← hpty]; exact ht) hr)
          hwL
      have hHx : ∀ (j : Nat) v tj, vs[j]? = some v → (cl.params.map (·.ty))[j]? = some tj →
          ExtR p (s0.store g) s0.cells.length H tj v := fun j v tj hj ht =>
        extR_of_hops (hext j v tj hj (by rw [← hpty]; exact ht)) fun c u hh => ⟨j, v, tj, hj, ht, hh⟩
      let σ' := clauseStore s0 (g.setHops s0.cells.length H) i (!h.shared) (cl.params.zip vs)
      have hag : StoreAgree (· < w) (s0.store g) σ' :=
        clauseStore_agreeH (newCells_noCont hvs) (fun c hc => Nat.lt_of_lt_of_le hc hw)
          fun hx c u h => absurd h (hHw (hLw hx) c u)
      have hcl0 : ∀ c, c < s0.cells.length → σ'.cells[c]? = (s0.store g).cells[c]? := fun c hc =>
        (clauseStore_agree (g := g) (s0 := s0) (i := i) (ex := !h.shared)
          (newCells_noCont hvs)).cells c hc
      have hfcl' : h.clauses.find? (·.op == cl.op) = some cl := by rw [hclop]; exact hfcl
      have hnest : ∀ j, Enters (s0.store g) i j →
          CapEnters (s0.store g) env j ∨ (n ≤ j ∧ SelfLt env j) := fun j hj => .inl ⟨mi, i, hmi, hj⟩
      -- the perform's use killed the borrows of what `i` may enter
      have hav : Avoid (s0.store g) Γu env (Enters (s0.store g) i) := avoid_of_kill hrealU hmi hki
      have hreal' : RealW p C σ' Γu env w :=
        RealW.mono_cells hag.objs hag.insts (fun c hc => hcl0 c (real_cells_lt hreal.real c hc))
          (fun c hc => hcl0 c (Nat.lt_of_lt_of_le hc hw)) (hag.hops_grow fun _ hc => hc)
          (sf_writesOff_eq rfl)
          (RefEnt.of_avoid (E := (· = i)) (fldSame_upd_ne (σ' := σ') (f := enterInst _) rfl)
            (hav.sub fun j hj => by subst hj; exact .refl _))
          (SelfKeep.of_keep (clauseStore_keep s0 i _ _))
          (real_mono' hag.objs hag.insts (fun c hc => hcl0 c (real_cells_lt hreal.real c hc))
            (SelfKeep.of_keep (clauseStore_keep s0 i _ _)) hrealU.real) rfl hrealU
      have hav' : Avoid σ' Γu env (Enters (s0.store g) i) :=
        Avoid.store (fun c hc => hcl0 c (real_cells_lt hreal.real c hc))
          (fun j hx hj => ⟨excl_back hag.insts
            ⟨_, List.getElem?_eq_getElem (enters_lt hj (List.getElem?_eq_some_iff.mp hi0).1)⟩ hx,
            hj⟩) hav
      have hagE : StoreAgreeE p (· < w) (· = i) (s0.store g) σ' :=
        clauseStore_agreeEH hag (clauseStore_fieldsTy (s0 := s0)
          (ss := { s0 with k := .args [] vs env (.perform i op) :: s0.k, mode := .ret .unit })
          hp hsc.fields rfl rfl rfl)
      have hEi : ∀ j, j = i → EntersEnv (s0.store g) env j ∨ n ≤ j := fun j hj => by
        subst hj; exact .inl (CapEnters.entersEnv ⟨mi, j, hmi, .refl j⟩)
      have hk' := kty_mono_keep hagE (clauseStore_keep s0 i _ _) (PendFz.of_append rfl rfl) hk hEi
      -- an abort of the clause, to its own `with` or through the handler's capabilities, unwinds
      -- from the perform site
      have hUc : AbAt (s0.store g) i op → ∀ t, (t = i ∨ Esc σ' op i t) → ∃ Γc envc wc nl,
          RealW p C σ' Γc envc wc ∧
          (∀ j, Enters (s0.store g) i j → CapEnters (s0.store g) envc j ∨ (nl ≤ j ∧ SelfLt envc j)) ∧
          Avoid σ' Γc envc (Enters (s0.store g) i) ∧
          EnvOK wc envc ∧ (∀ c ∈ cellsOf envc, c < s0.cells.length) ∧
          wc ≤ s0.cells.length ∧ nl ≤ s0.insts.length ∧ FinOK Γc envc nl ([] ++ s0.k) ∧
          UTy p C σ' t Γc envc wc nl ([] ++ s0.k) := by
        intro ha t ht
        have htt : Tgt (s0.store g) i [op] t := by
          rcases ht with rfl | he
          · exact .refl _ _
          · obtain ⟨inst, hd, ids, ce', j, c, s', O', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
              escVia_back hag.insts ⟨inst0, hi0⟩ he
            exact .esc h1 h2 h3 (List.mem_singleton_self op) ha h4 h5 h6 h7 h8 h9
        exact ⟨Γu, env, w, n, hreal', hnest, hav', henv, real_cells_lt hreal.real, hw, hnI,
          hfbU, uty_mono_keep hagE (clauseStore_keep s0 i _ _) (PendFz.of_append rfl rfl)
            (hab t (by simp only [ThenTgt]; exact ⟨ha, htt⟩)) hEi⟩
      have hcnt' : ∀ (pre : List Frame), pre.flatMap frameObjs = [] → ∀ o,
          (vs.flatMap valObjs ++ cellObjs s0.cells ++ (pre ++ s0.k).flatMap frameObjs ++
            contsObjs s0.conts ++ instObjs s0.insts).count o ≤ (heldObjs s).count o :=
        fun pre hpre o => by
          rw [List.flatMap_append, hpre, List.nil_append]; exact hcnt o
      -- each hop the clause reaches through its parameters is rooted at the perform site under
      -- the origins its result goes on with (5c-op-b), as a callee's in its caller (5c-res)
      have hHR : ∀ {Γc : Ctx} {osc : List Node}, Ctx.Le p Γu Γc → Γu.reach aos ⊆ osc →
          ∀ c u ep, ∀ {wr}, H c u → FrozenOK (s0.store g) (.ref c ep wr) → ep.inst = [] →
            ValExt p (s0.store g) w Γc env (.ref c ep wr) (.ref u) osc := by
        intro Γc osc hle' hsk c u ep wr hc hfc hie
        obtain ⟨j, v, t, hj, htj, hh⟩ := hc
        obtain ⟨u0, rfl⟩ := hh.ref_ty
        obtain ⟨osj, hvj, halj, hsub⟩ := hvx j v _ hj (by rw [← hpty]; exact htj) rfl
        intro l ep' u' _ hv ht hlive
        cases hv; cases ht
        have hst : Node.stale ∉ Γu.reach aos := fun h => hlive.1 (hsk h)
        have hsub2 : Γ.reach osj ⊆ osc := fun x hx =>
          hsk (Ctx.reach_weaker (Ctx.Pw.weaker_of_le hleU) hst (Ctx.reach_mono hsub hx))
        rcases hop_rooted hreal hh hvj (osLive_of_alive (Ctx.alive_reach halj)) with
          ⟨m, c', rfl, hm, hce, hty, hnc, hnm⟩ | ⟨hx, hext⟩ | hpr | hop
        · exact .inl (locRooted_pw (Ctx.Pw.weaker_of_le (hleU.trans hle')) hsub2
            (.inl ⟨m, c', hm, hce, rfl, hty, hnc, hnm⟩))
        · exact .inr (.inl ⟨hx.mono hsub2, hext ep wr hfc hie⟩)
        · -- a payload of a perform site's local (decision 797)
          exact .inl (locRooted_pw (Ctx.Pw.weaker_of_le (hleU.trans hle')) hsub2
            (.inr (.inr (.inr (.inl hpr)))))
        · exact .inr (.inr (hop.mono_os hsub2))
      have hHk : isRefTy (opTy k od) = true → ∀ c u ep, ∀ {wr}, H c u →
          FrozenOK (s0.store g) (.ref c ep wr) → ep.inst = [] →
          ValExt p (s0.store g) w Γk env (.ref c ep wr) (.ref u) osk := fun hr =>
        have ⟨_, hle', hos2, _⟩ := hR (fun h => by rw [h] at hr; simp [isRefTy] at hr)
        hHR hle' (by have := hos2; unfold tyOs at this; rwa [ite_eq_left hr] at this)
      -- what the result borrows of handler state is rooted at the perform site (5c-op-c-shared)
      have hRk : ∀ {M : Nat → Prop}, isRefTy (opTy k od) = true →
          (kindS cl.kind = false → ∀ j, M j → OpMay (s0.store g) i op j) →
          ResRoot p (s0.store g) i M Γk env osk := fun {M} hr hM => by
        obtain ⟨-, hle', -, l, hl, hres⟩ := hR (fun h => by rw [h] at hr; simp [isRefTy] at hr)
        have hret : isRefTy od.ret = true := by cases k <;> simp_all [opTy, isRefTy]
        have hres' : ∀ ie, Γu.ent l = some (.inst ie) → ∃ k',
            (kindS k' = false → ∀ j, M j → OpMay (s0.store g) i op j) ∧
            opOrigins Γu ie l op k' ⊆ osk := by
          intro ie he
          obtain ⟨k', hk', hsub⟩ := hres ie he
          refine ⟨k', fun hS => hM ?_, ?_⟩
          · -- the clause serving `op` at the entry's kind `k'` suspends only if the op does
            obtain ⟨e', he', her⟩ := real_envAt hrealU.real hl
            rw [he] at he'; cases he'
            simp only [EntryReal] at her
            cases her with
            | root h1 h2 =>
              rw [show (s0.store g).insts = s0.insts from rfl, hi0] at h1; cases h1
              rw [hkind] at h2; cases h2
            | user h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
              rw [show (s0.store g).insts = s0.insts from rfl, hi0] at h1; cases h1
              rw [hkind] at h2; cases h2
              obtain ⟨cl', hfcl2, hle2⟩ := h9 op k' hk'
              rw [hfcl] at hfcl2; cases hfcl2
              cases hc : kindS cl.kind
              · rfl
              · rw [kindS_of_le hle2 hc] at hS; cases hS
          · have := hsub; unfold tyOs at this; rwa [ite_eq_left hr] at this
        exact ResRoot.pw (Ctx.Pw.weaker_of_le hle')
          (resRoot_perform hwf.frag ((findOp_frag hwf.frag hod).2.2 hret) hrealU.rooted hl hres')
      -- a `tail` or `fallible` clause returns the op's result to the perform's continuation
      have hval : o.ty ≠ .never → o.ty = od.ret → (cl.kind = .tail ∨ cl.kind = .fallible) →
          ∃ Γc envc wc nl abc osc, RealW p C σ' Γc envc wc ∧
            (∀ j, Enters (s0.store g) i j → CapEnters (s0.store g) envc j ∨
              (nl ≤ j ∧ SelfLt envc j)) ∧ Avoid σ' Γc envc (Enters (s0.store g) i) ∧ EnvOK wc envc ∧
            (∀ c ∈ cellsOf envc, c < s0.cells.length) ∧ wc ≤ s0.cells.length ∧
            nl ≤ s0.insts.length ∧ FinOK Γc envc nl ([] ++ s0.k) ∧
            (isRefTy o.ty = true → CallHops p σ' s0.cells.length Γc envc wc osc ∧
              ResRoot p σ' i (OpMay σ' i cl.op) Γc envc osc) ∧
            KTy p C σ' Γc envc o.ty osc abc wc nl ([] ++ s0.k) := by
        intro hon hot hkd
        have hR' : opTy k od = od.ret := opTy_of_le hkcl hkd
        obtain ⟨hT2, hle', -⟩ := hR (by rw [hR', ← hot]; exact hon)
        rw [hR'] at hT2; subst hT2
        refine ⟨Γk, env, w, n, abk, osk, realW_le hle' hreal', hnest,
          Avoid.pw (Ctx.Pw.weaker_of_le hle') hav', henv, real_cells_lt hreal.real, hw,
          hnI, FinOK.le hle' hfbU, fun hr => ⟨fun c u ep _ hc hfc hie => ?_, ?_⟩,
          by rw [hot]; exact hk'⟩
        · have hc' : H c u := by
            have : (g.setHops s0.cells.length H).hops s0.cells.length c u := hc
            simpa [Ghost.setHops] using this
          exact (hHk (by rw [hR', ← hot]; exact hr) c u ep hc'
            (sf_frozenOK_of_fwd (fun c cell h => (hcl0 c (List.getElem?_eq_some_iff.mp h).1).trans h)
              rfl (FzKeep.of_noField fun _ _ _ hv' i' f' hr' => by
                cases hv'
                obtain ⟨c0, hr0, -⟩ := hHL _ _ hc'
                rw [hr0] at hr'; cases hr')
              hfc) hie).mono hag.objs hag.insts
            (fun c hc => hag.cells c hc) (hag.hops_grow fun _ hc => hc) (sf_writesOff_eq rfl)
        · rw [hclop]
          exact (hRk (by rw [hR', ← hot]; exact hr) fun _ _ h => h).mono hag.insts
            (List.getElem?_eq_some_iff.mp hi0).1 fun j h => h.back hag.insts ⟨inst0, hi0⟩
      have hvalN : o.ty = .never → ∃ Γc envc wc nl abc osc, RealW p C σ' Γc envc wc ∧
          (∀ j, Enters (s0.store g) i j → CapEnters (s0.store g) envc j ∨
            (nl ≤ j ∧ SelfLt envc j)) ∧ Avoid σ' Γc envc (Enters (s0.store g) i) ∧
          EnvOK wc envc ∧ (∀ c ∈ cellsOf envc, c < s0.cells.length) ∧ wc ≤ s0.cells.length ∧
          nl ≤ s0.insts.length ∧ FinOK Γc envc nl ([] ++ s0.k) ∧
          (isRefTy o.ty = true → CallHops p σ' s0.cells.length Γc envc wc osc ∧
            ResRoot p σ' i (OpMay σ' i cl.op) Γc envc osc) ∧
          KTy p C σ' Γc envc o.ty osc abc wc nl ([] ++ s0.k) := fun hon =>
        ⟨Γu, env, w, n, abk, osk, hreal', hnest, hav', henv, real_cells_lt hreal.real, hw, hnI,
          hfbU, fun hr => (by rw [hon] at hr; simp [isRefTy] at hr), by rw [hon]; exact kty_never hk'⟩
      refine wp_perform_user (inst := inst0) op vs hi0 hact hkind hfcl
        (fun htf => ?_) (fun hrs => ?_) (fun htm => ?_) (fun hks => ?_)
      · rcases htf with htl | hfl
        · rw [htl] at hout
          simp only [clauseOutOk, Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true,
            decide_eq_true_eq] at hout
          obtain ⟨hnil, hty⟩ := hout
          exact wp_enterClause (pre := []) (fal := true) hp hwf.checked hwf.frag hfz hna hacts hsc
            hpd rfl
            rfl rfl
            rfl
            rfl rfl
            (fun _ _ _ h => nomatch h) (by simp [liveFree]) (by simp [frameCaps, thenCaps])
            (by simp) (by simp) (by simp) hts.2 hi0 hkind hact hfind hce hceh hcl hgce hfc hcaps hmo
            hlo hpresI ho hfcl'
            (by rw [htl]; rfl) (by simp [hnil])
            (fun hn => (hty.resolve_left hn).2) hplen hvs
            hHL (fun _ => hHx)
            (by
              by_cases hon : o.ty = .never
              · exact hvalN hon
              · exact hval hon (hty.resolve_left hon).1 (.inl htl))
            (fun t hne _ => absurd hnil hne) hwf.objects hobjs (hcnt' [] rfl)
            hnbS rfl (by simp [Frame.params?]) (by simp) hroots0
        · rw [hfl] at hout
          simp only [clauseOutOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
            decide_eq_true_eq] at hout
          obtain ⟨hall, hty⟩ := hout
          have hka : AbAt (s0.store g) i op := ⟨inst0, hi0, .inr ⟨h, caps, cl, hkind, hfcl,
            by rw [hfl]; rfl⟩⟩
          exact wp_enterClause (pre := []) (fal := true) hp hwf.checked hwf.frag hfz hna hacts hsc
            hpd rfl
            rfl rfl
            rfl
            rfl rfl
            (fun _ _ _ h => nomatch h) (by simp [liveFree]) (by simp [frameCaps, thenCaps])
            (by simp) (by simp) (by simp) hts.2 hi0 hkind hact hfind hce hceh hcl hgce hfc hcaps hmo
            hlo hpresI ho hfcl'
            (by rw [hfl]; rfl) hall
            (fun hn => (hty.resolve_left hn).2) hplen hvs
            hHL (fun _ => hHx)
            (by
              by_cases hon : o.ty = .never
              · exact hvalN hon
              · exact hval hon (hty.resolve_left hon).1 (.inr hfl))
            (fun t _ ht => hUc hka t (ht.imp (fun h => h.2) (fun h => by rw [← hclop]; exact h)))
            hwf.objects hobjs (hcnt' [] rfl)
            hnbS rfl (by simp [Frame.params?]) (by simp) hroots0
      · -- a `raise` op unwinds to its `with`, where the clause runs
        have hka : AbAt (s0.store g) i op := ⟨inst0, hi0, .inr ⟨h, caps, cl, hkind, hfcl,
          by rw [hrs]; rfl⟩⟩
        refine ⟨hp, hwf.checked, hwf.frag, ⟨g, ?_, Γu, env, w, n, hrealU, henv, hw, hnI,
          hfbU, hU0 hka⟩,
          objsOK _ hobjs fun o => ?_, hpop _ [] rfl rfl (by simp) (fun x hx => ?_)
            (Kept.of_eq rfl rfl) (by simp), hfz, hna, hacts,
            hnb.same rfl (NaFw.of_eq rfl rfl rfl) rfl, hpd.pop1 rfl []⟩
        · simp only [PayOK]
          refine .inr ⟨inst0, h, caps, ce, hi0, hkind, hgce, hfind, hce, hceh, hcl, hcaps, hfc, cl,
            hfcl,
            hrs,
            hplen, fun j q v hq hv => ?_⟩
          obtain ⟨tj, h1, h2⟩ := hvs j v hv
          simp only [List.getElem?_map, hq, Option.map_some, Option.some.injEq] at h1
          subst h1; exact h2
        · have := hcnt o
          simp only [heldObjs, modeObjs, payObjs, List.count_append] at this ⊢
          omega
        · simp [modeCaps] at hx
      · -- a `terminal` clause does not return
        rw [htm] at hout
        simp only [clauseOutOk, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hout
        obtain ⟨hnil, hon⟩ := hout
        exact wp_enterClause (pre := [.terminal op]) (fal := true) hp hwf.checked hwf.frag hfz hna
          hacts hsc
          hpd rfl
          rfl rfl rfl rfl rfl (fun _ _ _ h => nomatch h) (by simp [liveFree])
          (by simp [frameCaps, thenCaps])
          (by simp [frameInst, frameCaps, frameObjs]) (by simp) (by simp [PendRef])
          (inBodyH_push (X := [.terminal op]) (freshWB_of (by simp)) hts.2) hi0 hkind hact hfind hce
          hceh hcl hgce hfc hcaps hmo hlo hpresI ho hfcl' (by rw [htm]; rfl)
          (by simp [hnil]) (fun hn => absurd hon hn) hplen hvs hHL (fun _ => hHx)
          ⟨Γu, env, w, n, false, [], hreal', hnest, hav', henv, real_cells_lt hreal.real, hw, hnI,
            hfbU.cons _, fun hr => (by rw [hon] at hr; simp [isRefTy] at hr), by
            simp only [List.singleton_append, KTy, hon, true_and]
            exact PinBelow.back (instsLe_upd (σ := s0.store g)
                (σ' := clauseStore s0 (g.setHops s0.cells.length H) i (!h.shared) (cl.params.zip vs))
                (f := enterInst _) (fun _ => rfl) rfl rfl) (by simp [clauseStore, State.store])
              (fun b c hb ⟨cell, h1, h2⟩ => ⟨cell, by
                have h1' : (s0.cells ++ newCells (cl.params.zip vs))[b]? = some cell := h1
                rwa [List.getElem?_append_left (show b < s0.cells.length from hb)] at h1', h2⟩)
              (PinWalk.below_sub hsc rfl (fun f hf => List.mem_cons_of_mem _ hf) (kty_pinWalk hk))⟩
          (fun t hne _ => absurd hnil hne) hwf.objects hobjs (hcnt' _ (by simp [frameObjs]))
          hnbS rfl (by simp [Frame.params?]) (by simp [Frame.params?]) hroots0
      · -- a `linear` or `once` clause suspends
        exact wp_suspend hwf hp hobjs hfz hna hacts hnb hsc hpd hi0 hkind hact hfind hce hceh hcl hcaps
          hmo hlo
          hpresI
          hgce hfc hfcl hks
          hkop hkcl heff hod (by simpa using hlen) hvs0 (H := H) hHL
          (fun j v tj hj ht => hHx j v tj hj (by rw [hpty]; exact ht)) hHw hrealU henv hw hnI hfbU
          hab (fun h => (hR h).imp id And.left) hk hHk
          (fun hr => hRk hr fun hns => by rw [hks] at hns; cases hns) hts ⟨mi, hmi, hki⟩
          hcnt
  | push | allocRef | genNew | genGet | genSet | genFree | genLive => simp [ThenTy] at hth
  | struct ty slots =>
    simp only [ThenTy] at hth
    obtain ⟨Γu, hleU, -, -, hR⟩ := hthen
    obtain ⟨sd, hsd, hdrop, rfl, hslen, hnd, hslt, rfl⟩ := hth
    obtain ⟨rfl, hle, -⟩ := hR (by simp)
    have hnr := fieldsF_noRef (frag_fieldsF hwf.frag (List.mem_of_find?_eq_some hsd)).1
    have hsome : ∀ j ∈ slots, ((sd.fields[j]?).map (·.ty)).isSome := fun j hj => by
      simpa using hslt j hj
    have hts := getElem?_filterMap_of_isSome (fun j => (sd.fields[j]?).map (·.ty)) slots hsome
    have hvl : vs.length = slots.length := by
      rw [hlen, length_filterMap_of_isSome (fun j => (sd.fields[j]?).map (·.ty)) slots hsome]
    -- `slots` is a permutation of the field indices: field `j` is operand `idx j`
    obtain ⟨idx, hidx⟩ : ∃ idx : Nat → Nat, ∀ j < slots.length,
        slots.findIdx? (· == j) = some (idx j) ∧ idx j < slots.length ∧ slots[idx j]? = some j :=
      ⟨fun j => (slots.findIdx? (· == j)).getD 0, fun j hj => by
        have hm := mem_of_nodup_lt hnd (fun j hj => by rw [hslen]; exact hslt j hj) rfl hj
        obtain ⟨i, hfi⟩ : ∃ i, slots.findIdx? (· == j) = some i := by
          cases hfi : slots.findIdx? (· == j) with
          | none =>
            have := List.findIdx?_eq_none_iff.mp hfi j hm
            simp at this
          | some i => exact ⟨i, rfl⟩
        obtain ⟨hi, hpi, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfi
        refine ⟨by simp only [hfi, Option.getD_some], by simp only [hfi, Option.getD_some]; exact hi,
          by simp only [hfi, Option.getD_some]; rw [List.getElem?_eq_getElem hi]; simpa using hpi⟩⟩
    let fields := (List.range slots.length).map fun j => (slots.findIdx? (· == j)).bind (vs[·]?)
    let σ1 : Store := ⟨s0.cells, s0.objs ++ [⟨ty, false, false, none⟩], s0.insts, g, s0.conts,
      s0.writes, s0.acts, s0.parent, s0.writeVia⟩
    have hag : StoreAgree (fun _ => True) (s0.store g) σ1 := storeAgree_objs_append _ _ _ _ _ _
    -- each field holds its operand, of the field's type
    have hfv : FieldsVTy p σ1 fields (sd.fields.map (·.ty)) := by
      refine fieldsVTy_of_getElem _ _ (by simp [fields, hslen]) fun j t ht => ?_
      rw [List.getElem?_map] at ht
      obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp ht
      have hj : j < slots.length := by rw [hslen]; exact (List.getElem?_eq_some_iff.mp hf).1
      obtain ⟨hfi, -, hsi⟩ := hidx j hj
      have hti : (slots.filterMap fun j => (sd.fields[j]?).map (·.ty))[idx j]? = some f.ty := by
        rw [hts, hsi]; simp [hf]
      obtain ⟨v, hv⟩ : ∃ v, vs[idx j]? = some v :=
        ⟨_, List.getElem?_eq_getElem (by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hti).1)⟩
      obtain ⟨tj, h1, h2⟩ := hvs _ v hv
      rw [hti] at h1; cases h1
      refine ⟨v, ?_, dataVTy_of_vty (vty_mono hag.objs h2) (hnr f (List.mem_of_getElem? hf))⟩
      simp [fields, List.getElem?_range hj, hfi, hv]
    -- the fields hold the operands' objects, each once
    have hperm : List.Perm (slotObjs fields) (vs.flatMap valObjs) := by
      have hLnd : ((List.range slots.length).map idx).Nodup :=
        List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun ha hb hab he => hab (by
          have h1 := (hidx _ (List.mem_range.mp ha)).2.2
          have h2 := (hidx _ (List.mem_range.mp hb)).2.2
          rw [he, h2] at h1
          exact (Option.some.inj h1).symm)) List.nodup_range)
      have hLlt : ∀ i ∈ (List.range slots.length).map idx, i < slots.length := fun i hi => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
        exact (hidx j (List.mem_range.mp hj)).2.1
      have hLp : List.Perm ((List.range slots.length).map idx) (List.range slots.length) :=
        (List.perm_ext_iff_of_nodup hLnd List.nodup_range).mpr fun a =>
          ⟨fun ha => List.mem_range.mpr (hLlt a ha),
            fun ha => mem_of_nodup_lt hLnd hLlt (by simp) (List.mem_range.mp ha)⟩
      have hf : fields = ((List.range slots.length).map idx).map (vs[·]?) := by
        rw [List.map_map]
        refine List.map_congr_left fun j hj => ?_
        simp only [Function.comp_apply, (hidx j (List.mem_range.mp hj)).1, Option.bind_some]
      have hvs' : (List.range slots.length).map (vs[·]?) = vs.map some := by
        refine List.ext_getElem? fun i => ?_
        simp only [List.getElem?_map]
        rcases Nat.lt_or_ge i vs.length with hi | hi
        · simp [List.getElem?_range (show i < slots.length by omega), hi]
        · rw [List.getElem?_eq_none (l := List.range slots.length) (by simp; omega),
            List.getElem?_eq_none hi]; rfl
      have hvo : vs.flatMap valObjs = slotObjs (vs.map some) := by
        rw [slotObjs_eq_flatMap, List.flatMap_map]
        simp [slotObjs]
      rw [hf, hvo, ← hvs', slotObjs_eq_flatMap, slotObjs_eq_flatMap]
      simpa only [List.flatMap_map] using hLp.flatMap_right fun i => slotObjs [vs[i]?]
    have hcnt' : ∀ o, ((s0.objs.length :: slotObjs fields) ++ cellObjs s0.cells ++
        s0.k.flatMap frameObjs ++ contsObjs s0.conts ++ instObjs s0.insts).count o ≤
        (heldObjs s).count o + if o = s.objs.length then 1 else 0 := by
      intro o
      have h := hcnt o
      simp only [List.count_cons, List.count_append] at h ⊢
      rw [hperm.count_eq o, hobjs]
      simp only [beq_iff_eq]
      split <;> split <;> omega
    simp only [thenDo]
    rw [wp_bind]
    refine wp_newObj _ ?_
    rw [wp_pure]
    exact ⟨hp, hwf.checked, hwf.frag, ⟨g, Γk, env, .struct ty, [], abk, w, n,
      realW_le hle (realW_le hleU (realW_mono (hag.weaken fun _ _ => trivial)
        (SelfKeep.of_insts rfl) (FldAll.of_insts rfl).ref hreal)), henv, hw, hnI,
      FinOK.le hle (FinOK.le hleU hfb),
      ValW.of_vty ⟨⟨ty, false, false, none⟩, sd, by simp [State.store], rfl, hsd, hdrop, hfv⟩ rfl,
      kty_mono_keep ((hag.weaken fun _ _ => trivial).e0 rfl) (InstKeep.of_insts rfl)
        (PendFz.of_same rfl rfl) (kty_os_sub (List.nil_subset _) hk)⟩,
      objInv_fresh hwf.objects ty (by simp [hobjs]) hcnt',
      hpop _ [] rfl (by simp) (by simp) (fun x hx => by simp [modeCaps] at hx)
        (Kept.of_eq rfl rfl rfl (objs_append_ty _)) (by simp), hfz, hna, hacts,
      hnb.same rfl (NaFw.of_eq rfl rfl rfl) rfl, hpd.pop1 rfl []⟩
  | with_ h c ids body =>
    obtain ⟨hfh, rfl⟩ := hth
    exact wp_install (sw := s) hwf hp hobjs hfz hna hacts hnb hsc hpd hfh (by simpa using hlen) hvs hreal
      henv
      hw hnI
      hfb
      hthen hab2 hk hsusΓ hbnd hcnt
  | variant ty v =>
    simp only [ThenTy] at hth
    obtain ⟨Γu, hleU, -, -, hR⟩ := hthen
    obtain ⟨en, vd, hvd, rfl, rfl, rfl⟩ := hth
    obtain ⟨hmem, hvdmem, hvdname⟩ := variantDecl_spec p.enums hvd
    obtain ⟨rfl, hle, -⟩ := hR (by simp)
    have hts : ∀ t ∈ vd.payload, W2.payloadW2 t = true := fun t ht =>
      (frag_enum hwf.frag en hmem).2 vd hvdmem t ht
    have hvty : VTy p (s0.store g) (.enum en.name v (vs.map some)) (.enum en.name) :=
      ⟨rfl, enumLinear_frag hwf.frag hnames hmem, enumNeedsDrop_frag hwf.frag _, en, vd,
        enumDecl_of_nodup hnames hmem, hvdmem, hvdname,
        payVTy_of_vals vs vd.payload hlen hvs hts⟩
    have hvo : valObjs (.enum en.name v (vs.map some)) = [] := rfl
    have hcnt' : ∀ o, (heldObjs { s0 with mode := .ret (.enum en.name v (vs.map some)) }).count o ≤
        (heldObjs s).count o := by
      intro o
      have h := hcnt o
      simp only [heldObjs, modeObjs, hvo, List.nil_append, List.count_append] at h ⊢
      omega
    simp only [thenDo]
    rw [wp_pure]
    exact ⟨hp, hwf.checked, hwf.frag, ⟨g, Γk, env, .enum en.name, [], abk, w, n,
      realW_le hle (realW_le hleU hreal), henv, hw, hnI, FinOK.le hle (FinOK.le hleU hfb),
      ValW.of_vty hvty rfl, kty_os_sub (List.nil_subset _) hk⟩,
      objsOK { s0 with mode := .ret (.enum en.name v (vs.map some)) } hobjs hcnt',
      hpop { s0 with mode := .ret (.enum en.name v (vs.map some)) } [] rfl (by simp) (by simp)
        (fun x hx => by simp [modeCaps] at hx) (Kept.of_eq rfl rfl) (by simp), hfz, hna, hacts,
      hnb.same rfl (NaFw.of_eq rfl rfl rfl) rfl, hpd.pop1 rfl []⟩

/-- An operand reaches its `args` frame: the next operand runs with it pending, or the last one
completes the operands and `thenDo` runs. Pending operands (5c-res-b): once one is a borrow, the
operands after it are atomic, so those pending stay typed (`DoneW`) where they run. -/
theorem ret_args {s : State} {v : Value} {k : List Frame} {Γ : Ctx} {env : Env} {T : Ty}
    {os : List Node} {ab : Bool} {w n : Nat} {rest : List Expr} {done : List Value} {env' : Env}
    {t : Then} (hwf : WfState p C s) (hm : s.mode = .ret v) (hk : s.k = .args rest done env' t :: k)
    (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env) (hw : w ≤ s.cells.length)
    (hnI : n ≤ s.insts.length) (hfb : FinOK Γ env n k) (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.args rest done env' t :: k)) :
    WP (retFrame (.args rest done env' t) v) { s with k := k } (Post p C) := by
  rw [KTy] at hkty
  obtain ⟨he, hsusT, hts, hte, ts, R, dos, Γk, T2, os2, ab2, hth, hlt, hdone, hpend, hk2, hb⟩ :=
    hkty
  subst env'
  have hTn := vty_ne_never hv.vty
  obtain ⟨hT, hok, pos, hrefT, hdpos, hatoms, Γf, arr, dead, aos, hargs, harr, habok, hdead⟩ :=
    hb hTn
  obtain ⟨hrest, hsus, hcc⟩ := hsusT hTn
  clear hsusT
  have hdone := hdone hTn
  have hvs := vtys_snoc (fun j v' h => by
    obtain ⟨tj, _, h1, _, h3⟩ := hdone j v' h
    exact ⟨tj, h1, h3.vty⟩) hT hv.vty
  have hdl : done.length ≤ dos.length := by
    rcases Nat.eq_zero_or_pos done.length with h0 | h0
    · omega
    · obtain ⟨_, _, -, h2, -⟩ := hdone (done.length - 1) _
        (List.getElem?_eq_getElem (l := done) (i := done.length - 1) (by omega))
      have := (List.getElem?_eq_some_iff.mp h2).1
      omega
  -- the pending operands' origins, the arriving one's last
  let dos' := dos.take done.length ++ [os]
  have hdos' : ∀ (j : Nat) osj, dos'[j]? = some osj →
      (j < done.length ∧ dos[j]? = some osj) ∨ (j = done.length ∧ osj = os) := by
    intro j osj h
    simp only [dos', List.getElem?_append, List.length_take, Nat.min_eq_left hdl] at h
    split at h
    · rename_i hj
      exact .inl ⟨hj, by simpa [List.getElem?_take, hj] using h⟩
    · rename_i hj
      simp only [List.getElem?_singleton] at h
      split at h
      · cases h; exact .inr ⟨by omega, rfl⟩
      · cases h
  have hdposN : ∀ (j : Nat) tj osj, ts[j]? = some tj → dos'[j]? = some osj → isRefTy tj = true →
      osj ⊆ pos := fun j tj osj h1 h2 hr => by
    rcases hdos' j osj h2 with ⟨-, h2'⟩ | ⟨rfl, rfl⟩
    · exact hdpos j tj osj h1 h2' hr
    · rw [hT] at h1; cases h1; exact hrefT hr
  -- the operands, the arriving one as it arrives (decision 797: a payload borrow is the last
  -- operand, so it is pending only if no other comes)
  have hD' : ∀ (j : Nat) v', (done ++ [v])[j]? = some v' → ∃ tj osj, ts[j]? = some tj ∧
      dos'[j]? = some osj ∧
      (DoneW p (s.store g) Γ env w v' tj osj ∨ (v' = v ∧ tj = T ∧ osj = os)) ∧
      (isRefTy tj = true → osj ⊆ pos) := by
    intro j v' h
    rcases Nat.lt_or_ge j done.length with hj | hj
    · rw [List.getElem?_append_left hj] at h
      obtain ⟨tj, osj, h1, h2, h3⟩ := hdone j v' h
      have h2' : dos'[j]? = some osj := by
        simp only [dos', List.getElem?_append, List.length_take, Nat.min_eq_left hdl, ite_eq_left hj]
        simpa [List.getElem?_take, hj] using h2
      exact ⟨tj, osj, h1, h2', .inl h3, hdposN j tj osj h1 h2'⟩
    · have hj' : j = done.length := by
        have := (List.getElem?_eq_some_iff.mp h).1; simp at this; omega
      subst hj'
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h
      simp only [List.getElem?_singleton, ite_eq_left, Option.some.injEq] at h
      subst h
      have h2' : dos'[done.length]? = some os := by
        simp [dos', List.length_take, Nat.min_eq_left hdl]
      exact ⟨T, os, hT, h2', .inr ⟨rfl, rfl, rfl⟩, hrefT⟩
  cases rest with
  | nil =>
    obtain ⟨hdrop, hr⟩ := chkArgs_nil hargs
    cases hr
    have hlen : ts.length = done.length + 1 := drop_nil hdrop (by omega)
    obtain ⟨halive, hthen⟩ := hdead rfl
    simp only [retFrame]
    refine wp_thenDo (s := s) (s0 := { s with k := k }) (aos := pos ++ []) hwf hwf.prog hwf.frozen
      hwf.noalias hwf.acts
      (hwf.nabnd.pop0 hk rfl (NaFw.of_eq rfl rfl rfl) (by simp [Frame.params?]) fun a h => h) rfl
      (inv_pop (s := s) (push := [.args [] (done ++ [v]) env t]) (by rfl) hm hk (by rfl)
        (by simp [liveFree]) (by simp [frameInst])
        (by rintro x (hx | ⟨g, hg, hx⟩) <;> simp_all [modeCaps, frameCaps]) (Kept.of_eq rfl rfl)
        (fun _ _ _ h => nomatch h) (by simp) hwf.scope)
      ⟨by have := hwf.pend.1; rw [hk] at this; exact this, hwf.pend.2.1, fun _ _ _ h => nomatch h⟩
      hth
      (by simp [hlen]) hvs ?_ hreal henv hw hnI hfb ?_
      hthen (fun h => by simp [h]) hk2 hts hte hsus hcc
      fun o => ?_
    · -- a borrow operand is a chain below the callee: its origins are alive where they end
      intro j v' tj h h1
      obtain ⟨tj', osj, h1', -, hd, hs⟩ := hD' j v' h
      rw [h1] at h1'; cases h1'
      have hvw : ValW p (s.store g) Γ env w v' tj osj := by
        rcases hd with hd | ⟨rfl, rfl, rfl⟩
        · exact hd.valW hreal (thenTy_noMut hwf.frag hth (List.mem_of_getElem? h1))
        · exact hv
      cases hr : isRefTy tj
      · exact extR_of_noRef hr
      exact extS_of_valW hreal (real_cells_lt hreal.real) hw
        (fun e he => (frag_enum hwf.frag e he).2)
        (thenTy_paramRefTo hwf.frag hth (List.mem_of_getElem? h1))
        (thenTy_payRefTy hwf.frag hth (List.mem_of_getElem? h1)) hvw
        (Ctx.alive_sub (hs hr) halive)
    · -- and rooted in the caller under live origins the pending ones hold
      intro j v' tj h h1 hr
      obtain ⟨tj', osj, h1', -, hd, hs⟩ := hD' j v' h
      rw [h1] at h1'; cases h1'
      have hvw : ValW p (s.store g) Γ env w v' tj osj := by
        rcases hd with hd | ⟨rfl, rfl, rfl⟩
        · exact hd.valW hreal (thenTy_noMut hwf.frag hth (List.mem_of_getElem? h1))
        · exact hv
      exact ⟨osj, hvw.ext, Ctx.alive_sub (hs hr) halive,
        fun x hx => List.mem_append_left _ (hs hr hx)⟩
    simp only [heldObjs, hm, hk, modeObjs, frameObjs, List.flatMap_cons, List.flatMap_append,
      List.flatMap_nil, List.append_nil, List.count_append]
    omega
  | cons e rest =>
    obtain ⟨hrb, hrs, hra⟩ := hrest
    simp only [W4.exprsInW4m, Bool.and_eq_true] at hrb
    simp only [W4.argsIns, Bool.and_eq_true] at hra
    obtain ⟨t', ts', hdts, o, hchk, hoab, hcase⟩ := chkArgs_consA hwf.frag hok hra.1 hcc hargs
    obtain ⟨hn1, htake, hdrop, hlt'⟩ := drop_cons hdts
    rw [hdts] at hatoms
    -- the arriving operand, pending: a borrow of a cell (no handler field is of a type it
    -- borrows; decision 797: not the last operand, so of no type that may hold a payload borrow)
    have hlen1 : done.length + 1 < ts.length := by
      have := congrArg List.length hdts
      simp only [List.length_drop, List.length_cons] at this
      omega
    have hvD : DoneW p (s.store g) Γ env w v T os := by
      cases hr : isRefTy T
      · exact .inl ⟨hr, hv⟩
      · exact DoneW.of_valW (thenTy_paramRefTo hwf.frag hth (List.mem_of_getElem? hT))
          (fun e he => (frag_enum hwf.frag e he).2)
          (fun hpl => thenTy_payLast hwf.frag hth hpl hT hlen1) hv
          (thenTy_noMut hwf.frag hth (List.mem_of_getElem? hT))
    -- with a borrow operand pending, the next is atomic
    have hpend' : (isRefTy T = true ∨ ∃ tj ∈ ts.take done.length, isRefTy tj = true) →
        W4.atomic e = true ∧ W4.atomsTs ts' rest = true := fun h => by
      have := hatoms h
      simpa only [W4.atomsTs, Bool.and_eq_true] using this
    -- the pending operands are typed in the context the operand leaves
    have hDo : ∀ (j : Nat) v', (done ++ [v])[j]? = some v' → ∃ tj osj, ts[j]? = some tj ∧
        dos'[j]? = some osj ∧ DoneW p (s.store g) o.ctx env w v' tj osj := by
      intro j v' h
      obtain ⟨tj, osj, h1, h2, hd, -⟩ := hD' j v' h
      replace hd : DoneW p (s.store g) Γ env w v' tj osj := by
        rcases hd with hd | ⟨rfl, rfl, rfl⟩
        · exact hd
        · exact hvD
      refine ⟨tj, osj, h1, h2, ?_⟩
      by_cases hany : isRefTy T = true ∨ ∃ tj ∈ ts.take done.length, isRefTy tj = true
      · obtain ⟨-, hctx, -⟩ := chk_atomic (hpend' hany).1 hchk hcc
        rcases hctx with hc | ⟨x, -, hc⟩
        · rw [hc]; exact hd
        · rw [hc]; exact hd.pw (Ctx.Pw.disown x Γ)
      · have hj : j < done.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp h).1; simpa using this
        have hnr : isRefTy tj = false := by
          cases hr : isRefTy tj
          · rfl
          exfalso; apply hany
          rcases Nat.lt_or_ge j done.length with hj' | hj'
          · exact .inr ⟨tj, List.mem_of_getElem? (i := j) (by rw [List.getElem?_take]; simp [hj', h1]),
              hr⟩
          · have : j = done.length := by omega
            subst this; rw [hT] at h1; cases h1; exact .inl hr
        exact .inl ⟨hnr, ValW.of_vty hd.vty hnr⟩
    have hsub : ∀ r ∈ o.arr, r ∈ arr := by
      rcases hcase with ⟨-, hr⟩ | ⟨-, -, -, -, Γ', arr', d', os', -, hr⟩ |
          ⟨-, -, -, -, Γ', d', os', -, -, hr⟩
      · simp only [Prod.mk.injEq] at hr; rw [hr.2.1]; exact fun r h => h
      · simp only [Prod.mk.injEq] at hr; rw [hr.2.1]; exact fun r h => List.mem_append_left _ h
      · simp only [Prod.mk.injEq] at hr; rw [hr.2.1]; exact fun r h => h
    have hoab2 : o.ab = true → ab2 = true := fun h => by
      obtain ⟨r, hr⟩ := out_ab_mem h
      exact harr (List.ne_nil_of_mem (hsub r hr))
    -- a borrow among the operands up to the next one: in those before it, or the arriving one
    have htk : ∀ tj ∈ ts.take (done.length + 1), isRefTy tj = true →
        isRefTy T = true ∨ ∃ tj ∈ ts.take done.length, isRefTy tj = true := fun tj htj hr => by
      rw [List.take_add_one, hT] at htj
      simp only [Option.toList_some, List.mem_append, List.mem_singleton] at htj
      rcases htj with htj | rfl
      · exact .inr ⟨tj, htj, hr⟩
      · exact .inl hr
    simp only [retFrame]
    rw [wp_bind]; refine wp_push _ ?_
    rw [wp_pure]
    -- the operands' frame holds a pending borrow only if the next operand is atomic
    have hpdA : ∀ v' ∈ done ++ [v], ∀ l ep wr, v' = .ref l ep wr →
        isRefTy T = true ∨ ∃ tj ∈ ts.take done.length, isRefTy tj = true := by
      intro v' hv' l ep wr hr
      rcases List.mem_append.mp hv' with hv' | hv'
      · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hv'
        have hjl : j < done.length := (List.getElem?_eq_some_iff.mp hj).1
        obtain ⟨tj, osj, h1, -, h3⟩ := hdone j v' hj
        have hrt : isRefTy tj = true := by
          have := h3.vty; rw [hr] at this; revert this; cases tj <;> simp [VTy, isRefTy]
        exact .inr ⟨tj, List.mem_of_getElem? (i := j) (by rw [List.getElem?_take]; simp [hjl, h1]),
          hrt⟩
      · rw [List.mem_singleton.mp hv'] at hr
        have := hv.vty; rw [hr] at this; revert this
        cases T <;> simp [VTy, isRefTy]
    refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, ?_⟩, ?_,
      inv_pop (s := s) (push := [_]) (by rfl) hm hk (by rfl) (by simp [liveFree])
        (by simp [frameInst]) (by rintro x (hx | ⟨g, hg, hx⟩) <;> simp_all [modeCaps, frameCaps])
        (Kept.of_eq rfl rfl) (fun _ _ _ h => nomatch h) (by simp) hwf.scope, hwf.frozen,
      hwf.noalias, hwf.acts,
      NaBnd.step (pop := [_]) (push := [_]) hwf.nabnd hk rfl (by simp [Frame.params?])
        (by simp [Frame.params?]) (NaFw.of_eq rfl rfl rfl) fun a h => ⟨a, h, rfl, rfl⟩,
      ⟨by have := hwf.pend.1; rw [hk] at this; exact this, hwf.pend.2.1, ?_⟩⟩
    rotate_right
    · intro e' env'' f hm' hf hp
      cases hm'
      cases hf
      obtain ⟨v', hv', l, ep, wr, hr⟩ := hp
      exact (hpend' (hpdA v' hv' l ep wr hr)).1
    · refine ⟨Γ, o.ctx, o, w, n, hreal, henv, hw, hnI, hfb.cons _, hchk,
        fun _ => Ctx.Le.refl _, ?_, ?_,
        .inl ⟨hrb.1, hrs.mono fun _ h' => by
          simp only [W4.finsInM, Bool.and_eq_true] at h'; exact h'.1, hra.1⟩,
        susOK_push (X := [_]) (freshWB_of (by simp)) hsus,
        hcc⟩
      rw [KTy]
      refine ⟨rfl, fun _ => ⟨⟨hrb.2, (hrs.gle (chk_gle e hchk)).mono fun _ h' => by
          simp only [W4.finsInM, Bool.and_eq_true] at h'; exact h'.2, hra.2⟩,
          susOK_gle (chk_gle e hchk) hsus,
          (chk_bnd hwf.frag e hchk hra.1 hcc).1⟩, hts, hte, ts, R,
        dos', Γk, T2, os2, ab2, hth, by simp; omega, fun _ => hDo, fun h => by simpa using hoab h,
        ?_, fun hn => ?_⟩
      · refine kty_ab hk2 fun h => ?_
        cases ho : o.ab
        · simp only [ho, Bool.false_or] at h; simp [h]
        · simp [hoab2 ho]
      · rcases hcase with ⟨hn', -⟩ | ⟨-, rfl, hnr', hok', Γ', arr', d', os', hr, hr'⟩ |
          ⟨-, rfl, hr', hat', Γ', d', os', hr, hal, hr''⟩
        · exact absurd hn' hn
        · -- an operand that is no borrow
          simp only [Prod.mk.injEq] at hr'
          obtain ⟨e1, e2, e3, e4⟩ := hr'
          subst e1 e3 e4
          refine ⟨by simpa using hn1, by simpa [hdrop] using hok', pos,
            fun h => absurd (hnr'.symm.trans h) Bool.false_ne_true, hdposN, fun h => ?_, Γf, arr',
            dead, aos, ?_,
            fun h => harr (by rw [e2]; intro hc; exact h (List.append_eq_nil_iff.mp hc).2),
            abOKw_gle (chk_gle e hchk) ⟨habok.1, fun r hr => habok.2 r (by
              rw [e2]; exact List.mem_append_right _ hr)⟩, hdead⟩
          · simp only [List.length_append, List.length_singleton]
            rw [hdrop]
            rcases h with h | ⟨tj, htj, hr⟩
            · rw [hnr'] at h; cases h
            · exact (hpend' (htk tj (by simpa using htj) hr)).2
          · simp only [List.length_append, List.length_singleton]
            rw [← htake, hdrop]
            exact hr
        · -- a borrow operand: pending while the atomic ones after it run, then popped alive
          simp only [Prod.mk.injEq] at hr''
          obtain ⟨e1, e2, e3, e4⟩ := hr''
          subst e1 e3 e4
          refine ⟨by simpa using hn1, by simpa [hdrop] using atomsTs_argsOkTs hat', pos ++ o.os,
            fun _ => List.subset_append_right _ _,
            fun j tj osj h1 h2 hr => List.Subset.trans (hdposN j tj osj h1 h2 hr)
              (List.subset_append_left _ _),
            fun _ => by simpa [hdrop] using hat', Γf, [], dead, os', ?_, fun h => absurd rfl h,
            abOKw_gle (chk_gle e hchk) ⟨habok.1, fun r hr => by cases hr⟩, fun hd => ?_⟩
          · simp only [List.length_append, List.length_singleton]
            rw [← htake, hdrop]
            exact hr
          · obtain ⟨hal0, hth0⟩ := hdead hd
            exact ⟨Ctx.alive_append hal0 (hal hd),
              ThenK.mono_aos (fun x hx => by simpa [List.append_assoc] using hx) hth0⟩
      · -- the operand's abort points cross the `args` frame: the operands before it, and it,
        -- need no destruction
        by_cases hA0 : o.arr = []
        · exact ⟨habok.1, fun r hr => by rw [hA0] at hr; cases hr⟩
        · have hoa : o.ab = true := by simp [Out.ab, hA0]
          refine abOK_push (fun t Γa hu => ?_) ⟨habok.1, fun r hr => habok.2 r (hsub r hr)⟩
          rw [UTy]
          refine ⟨fun v' hv' => ?_, hu⟩
          obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv'
          obtain ⟨tj, h5, h6⟩ := hvs j v' (List.getElem?_eq_some_iff.mpr ⟨hj, hjv⟩)
          exact ⟨tj, h6, anyMd_take_false (by simpa using hoab hoa) hj h5⟩
    · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
      simp only [heldObjs, hm, hk, modeObjs, frameObjs, List.flatMap_cons, List.flatMap_append,
        List.flatMap_nil, List.append_nil, List.count_append, List.nil_append]
      omega

end KW.Soundness
