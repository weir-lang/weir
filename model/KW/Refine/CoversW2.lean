/-
`check₂` with a handler pair's capabilities narrowed (decisions 341, 747): the narrowed pair's
data are the full one's, its escapes those by ops the narrowed signatures still list at aborting
kinds (`certEntry_om`); from what its clauses and `finally` consult (`Covers.lean`) and weir's
facts about what they suspend through, the omission lemma types the pair's clauses and `finally`
under the narrowed signatures (`certOk_om`), and `finally` with its own capability at `finSig`
(`finConv_of`).
-/
module

public import KW.Refine.Covers
public import KW.Refine.FinConv

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Summary Bound Cause HandlerIface)

/-! ## Capabilities by index -/

theorem find_map_nodup {α : Type} (f : α → String) (g : α → W2.Entry) :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a}, a ∈ l → W2.Ctx.find (l.map fun x => (f x, g x)) (f a) = some (g a)
  | [], _, _, h => nomatch h
  | b :: l, hn, a, ha => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.map_cons, W2.Ctx.find]
    by_cases hab : b = a
    · subst hab; simp
    · have ha' : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm hab)
      have hne : f b ≠ f a := fun e => hn.1 (e ▸ List.mem_map_of_mem ha')
      have : (f b == f a) = false := by simpa using hne
      rw [ite_eq_right (by simpa using this)]
      exact find_map_nodup f g hn.2 ha'

theorem zip_map_sublist {α β γ : Type} (f : α → γ) :
    ∀ (l : List α) (m : List β), ((l.zip m).map fun x => f x.1).Sublist (l.map f)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l, b :: m => by
    simp only [List.zip_cons_cons, List.map_cons]
    exact (zip_map_sublist f l m).cons_cons _

theorem capsCtx_nodup {cps : List CapParam} {sigs : List W2.Sig} (hnd : (cps.map (·.name)).Nodup) :
    (((cps.zip sigs).reverse).map fun x => x.1.name).Nodup := by
  rw [List.map_reverse]
  exact (List.reverse_perm _).nodup_iff.mpr ((zip_map_sublist (·.name) cps sigs).nodup hnd)

/-- The capability a name binds in `capsCtx`: the parameter of that name, at its index. -/
theorem capsCtx_find_idx {cps : List CapParam} {sigs : List W2.Sig} (hnd : (cps.map (·.name)).Nodup)
    {j : Nat} {cp : CapParam} {s : W2.Sig} (hc : cps[j]? = some cp) (hs : sigs[j]? = some s) :
    (W2.capsCtx cps sigs).find cp.name = some (.cap s) := by
  have hmem : (cp, s) ∈ (cps.zip sigs).reverse :=
    List.mem_reverse.mpr (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hc, hs⟩))
  unfold W2.capsCtx
  exact find_map_nodup (fun x : CapParam × W2.Sig => x.1.name) (fun x => W2.Entry.cap x.2)
    (capsCtx_nodup hnd) hmem

theorem capsCtx_find {cps : List CapParam} {sigs : List W2.Sig} {x : String} {e : W2.Entry}
    (h : (W2.capsCtx cps sigs).find x = some e) :
    ∃ (j : Nat) (cp : CapParam) (s : W2.Sig), cps[j]? = some cp ∧ sigs[j]? = some s ∧ cp.name = x ∧
      e = .cap s := by
  obtain ⟨⟨cp, s⟩, hm, he⟩ : ∃ z ∈ (cps.zip sigs).reverse, (z.1.name, W2.Entry.cap z.2) = (x, e) := by
    have := find_some_mem h
    unfold W2.capsCtx at this
    exact List.mem_map.mp this
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mp hm)
  rw [List.getElem?_zip_eq_some] at hj
  exact ⟨j, cp, s, hj.1, hj.2, rfl, rfl⟩

theorem BOm.append : ∀ {A' A X' X : W2.Ctx}, BOm A' A → BOm X' X → BOm (A' ++ X') (A ++ X)
  | [], [], _, _, _, h => by simpa using h
  | _ :: _, _ :: _, _, _, ⟨h1, h2, h3⟩, h => ⟨h1, h2, BOm.append h3 h⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => absurd h id

/-- A handler's capabilities at narrowed signatures are `BOm` of the full ones. -/
theorem BOm.capsCtx : ∀ (cps : List CapParam) (sigs' sigs : List W2.Sig),
    sigs'.length = sigs.length →
    (∀ (j : Nat) s s', sigs[j]? = some s → sigs'[j]? = some s' → NarrowSig s' s) →
    BOm (W2.capsCtx cps sigs') (W2.capsCtx cps sigs)
  | [], _, _, _, _ => by simp [W2.capsCtx, BOm]
  | _ :: _, [], [], _, _ => by simp [W2.capsCtx, BOm]
  | _ :: _, [], _ :: _, h, _ | _ :: _, _ :: _, [], h, _ => by simp at h
  | c :: cps, s' :: sigs', s :: sigs, hl, hd => by
    have ih := BOm.capsCtx cps sigs' sigs (by simpa using hl)
      (fun j t t' h1 h2 => hd (j + 1) t t' (by simpa using h1) (by simpa using h2))
    obtain ⟨⟨keep, fin, hk, hkey⟩, ha⟩ := hd 0 s s' rfl rfl
    have : W2.capsCtx (c :: cps) (s' :: sigs') = W2.capsCtx cps sigs' ++ [(c.name, .cap s')] := by
      simp [W2.capsCtx]
    have h2 : W2.capsCtx (c :: cps) (s :: sigs) = W2.capsCtx cps sigs ++ [(c.name, .cap s)] := by
      simp [W2.capsCtx]
    rw [this, h2]
    subst hk
    exact BOm.append ih ⟨rfl, .inl ⟨s, keep, fin, rfl, rfl, ha, hkey⟩, trivial⟩

/-- A handler's capability instances from index `k` on at narrowed signatures are `BOm` of the full
ones: each the same instance but for its signature (decision 2483). -/
theorem BOm.instsFrom (L : List (Nat × Nat)) (M : List Bool) : ∀ (cps : List CapParam)
    (sigs' sigs : List W2.Sig) (k : Nat), sigs'.length = sigs.length →
    (∀ (j : Nat) s s', sigs[j]? = some s → sigs'[j]? = some s' → NarrowSig s' s) →
    BOm (((cps.zip sigs').zipIdx k).map fun ((c, s), a) =>
        (c.name, W2.Entry.inst ⟨s, M.getD a false, none, none, (L.filter (·.2 == a)).map (·.1)⟩)).reverse
      (((cps.zip sigs).zipIdx k).map fun ((c, s), a) =>
        (c.name, W2.Entry.inst ⟨s, M.getD a false, none, none, (L.filter (·.2 == a)).map (·.1)⟩)).reverse
  | [], _, _, _, _, _ => by simp [BOm]
  | _ :: _, [], [], _, _, _ => by simp [BOm]
  | _ :: _, [], _ :: _, _, h, _ | _ :: _, _ :: _, [], _, h, _ => by simp at h
  | c :: cps, s' :: sigs', s :: sigs, k, hl, hd => by
    have ih := BOm.instsFrom L M cps sigs' sigs (k + 1) (by simpa using hl)
      (fun j t t' h1 h2 => hd (j + 1) t t' (by simpa using h1) (by simpa using h2))
    obtain ⟨⟨keep, fin, hk, hkey⟩, ha⟩ := hd 0 s s' rfl rfl
    subst hk
    simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons, List.reverse_cons]
    exact BOm.append ih ⟨rfl, .inr (.inl ⟨_, keep, fin, rfl, rfl, ha, hkey⟩), trivial⟩

/-- A unit's capability parameters (`capsCtxW`) at narrowed signatures are `BOm` of the full ones,
the same loan pairs `L` and modes `M` (decision 2483). -/
theorem BOm.capsCtxW (p : Program) (L : List (Nat × Nat)) (M : List Bool) (cps : List CapParam)
    (sigs' sigs : List W2.Sig) (hl : sigs'.length = sigs.length)
    (hd : ∀ (j : Nat) s s', sigs[j]? = some s → sigs'[j]? = some s' → NarrowSig s' s) :
    BOm (W2.capsCtxW p L M cps sigs') (W2.capsCtxW p L M cps sigs) := by
  unfold W2.capsCtxW
  split
  · exact BOm.instsFrom L M cps sigs' sigs 0 hl hd
  · exact BOm.capsCtx cps sigs' sigs hl hd

/-- A handler's capabilities as the refinement relates them (`capsCtxE`) at narrowed signatures
are `BOm` of the full ones (decision 2483). -/
theorem BOm.capsCtxE (p : Program) (cps : List CapParam) (sigs' sigs : List W2.Sig)
    (hl : sigs'.length = sigs.length)
    (hd : ∀ (j : Nat) s s', sigs[j]? = some s → sigs'[j]? = some s' → NarrowSig s' s) :
    BOm (capsCtxE p cps sigs') (capsCtxE p cps sigs) := by
  rw [← capsCtxW_nil, ← capsCtxW_nil]; exact BOm.capsCtxW p [] [] cps sigs' sigs hl hd

/-- The entry a name binds in `capsCtxE`: the parameter of that name's `capE`, at its index
(decision 2483). -/
theorem capsCtxE_find {p : Program} {cps : List CapParam} {sigs : List W2.Sig} {x : String}
    {e : W2.Entry} (h : (capsCtxE p cps sigs).find x = some e) :
    ∃ (j : Nat) (cp : CapParam) (s : W2.Sig), cps[j]? = some cp ∧ sigs[j]? = some s ∧ cp.name = x ∧
      e = capE p s := by
  obtain ⟨cp, s, hm, he⟩ := capsCtxE_mem (find_some_mem h)
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
  rw [List.getElem?_zip_eq_some] at hj
  exact ⟨j, cp, s, hj.1, hj.2, rfl, rfl⟩

/-- `finally`'s own capability is at its signature (decision 2483). -/
theorem capSig_finOwnE (p : Program) (h : HandlerDecl) (res : Option (List (String × W2.OpRes)))
    (s : W2.Sig) : capSig (some (finOwnE p h res s)) = some s := by
  unfold finOwnE; split <;> rfl

/-- No capability in the prefix: what `chk` finds as a capability is in `B'`. -/
theorem hu_noCaps {U : W2.Sig → Prop} {B' : W2.Ctx} {c : W2.Ctx} (hc : ∀ e ∈ c, capSig (some e.2) = none)
    (hB : ∀ x s', capSig (B'.find x) = some s' → U s') :
    ∀ x s', capSig ((c ++ B').find x) = some s' → U s' := by
  intro x s' hf
  rw [find_append] at hf
  cases hcx : c.find x with
  | none => rw [hcx] at hf; exact hB x s' hf
  | some e =>
    rw [hcx] at hf
    obtain ⟨y, hy⟩ := unit_find_mem_ctx hcx
    simp only [hc _ hy] at hf
    cases hf

theorem params_noCaps (ps : List Param) (o : W2.Node) :
    ∀ e ∈ W2.paramsCtx ps o, capSig (some e.2) = none := by
  intro e he
  obtain ⟨q, -, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := paramsCtx_mem he <;> rw [he] <;> rfl

/-! ## A pair at narrowed signatures: its data -/

/-- A cause by an op of a narrowed signature holds there exactly when it holds at the full one
and the narrowed signature still lists the op at an aborting kind. -/
theorem lookup_any_om {s : W2.Sig} {keep : String → Bool} {fin : Bool}
    (hkey : fin = true → KeyOK (sigOm s keep false)) (hao : AbOf (sigOm s keep fin) s)
    {Q : Kind → Bool} (hQ : ∀ k, Q k = true → W2.kindAb k = true) (op : String) :
    ((sigOm s keep fin).kinds.lookup op).any Q =
      (((s.kinds.lookup op).any Q) && abIn (sigOm s keep fin) op) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hl
    cases hl' : (sigOm s keep fin).kinds.lookup op with
    | none => rw [hl'] at hl; cases hl
    | some ks' =>
      rw [hl'] at hl
      simp only [Option.any_some] at hl
      have hab := hQ ks' hl
      rw [hao op ks' hl' hab]
      simp only [Option.any_some, hl, Bool.true_and]
      exact List.any_eq_true.mpr ⟨(op, ks'), W2.lookup_mem hl', by simp [hab]⟩
  · intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hq, hin⟩ := h
    cases hl : s.kinds.lookup op with
    | none => rw [hl] at hq; cases hq
    | some ks =>
      rw [hl] at hq
      simp only [Option.any_some] at hq
      have hks := hQ ks hq
      obtain ⟨y, hy, hyo⟩ := List.any_eq_true.mp hin
      simp only [Bool.and_eq_true, beq_iff_eq] at hyo
      simp only [sigOm, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
        at hy
      have hkp : keep op = true := by
        rcases hy.2.1 with h | h
        · rw [hyo.2] at h; cases h
        · rw [← hyo.1]; exact h
      have hP : ((!W2.kindAb ks || keep op) && (!fin || !W2.kindS ks)) = true := by
        cases hf : fin
        · simp [hkp]
        · have hk1 := hkey hf
          have hm1 : (op, ks) ∈ (sigOm s keep false).kinds := by
            simp only [sigOm, List.mem_filter]
            exact ⟨W2.lookup_mem hl, by simp [hkp]⟩
          have hm2 : y ∈ (sigOm s keep false).kinds := by
            simp only [sigOm, List.mem_filter]
            refine ⟨hy.1, ?_⟩
            rcases hy.2.1 with h | h <;> simp [h]
          have heq := hk1 _ hm1 _ hm2 hyo.1.symm
          simp only at heq
          rcases hy.2.2 with h | h
          · rw [hf] at h; cases h
          · simp [hkp, heq, h]
      have e2 : (sigOm s keep fin).kinds.lookup op = some ks :=
        lookup_filter_of (P := fun x => (!W2.kindAb x.2 || keep x.1) && (!fin || !W2.kindS x.2))
          hl hP
      rw [e2]
      simpa using hq

theorem find_none_not_mem {c : W2.Ctx} {x : String} (h : c.find x = none) : ∀ y ∈ c, y.1 ≠ x := by
  intro y hy
  induction c with
  | nil => cases hy
  | cons a c ih =>
    obtain ⟨z, e⟩ := a
    simp only [W2.Ctx.find] at h
    split at h
    · cases h
    · rename_i hz
      rcases List.mem_cons.mp hy with rfl | hy
      · simpa using hz
      · exact ih h hy

/-- An entry whose op a narrowed signature lists at an aborting kind is one the narrowing keeps. -/
theorem abIn_keeps {s : W2.Sig} {keep : String → Bool} {fin : Bool}
    (hkey : fin = true → KeyOK (sigOm s keep false)) {x : String × Kind} (hx : x ∈ s.kinds)
    (hin : abIn (sigOm s keep fin) x.1 = true) :
    ((!W2.kindAb x.2 || keep x.1) && (!fin || !W2.kindS x.2)) = true := by
  obtain ⟨y, hy, hyo⟩ := List.any_eq_true.mp hin
  simp only [Bool.and_eq_true, beq_iff_eq] at hyo
  simp only [sigOm, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hy
  have hkp : keep x.1 = true := by
    rcases hy.2.1 with h | h
    · rw [hyo.2] at h; cases h
    · rw [← hyo.1]; exact h
  cases hf : fin
  · simp [hkp]
  · have hk1 := hkey hf
    have hm1 : x ∈ (sigOm s keep false).kinds := by
      simp only [sigOm, List.mem_filter]
      exact ⟨hx, by simp [hkp]⟩
    have hm2 : y ∈ (sigOm s keep false).kinds := by
      simp only [sigOm, List.mem_filter]
      refine ⟨hy.1, ?_⟩
      rcases hy.2.1 with h | h <;> simp [h]
    have heq := hk1 _ hm1 _ hm2 hyo.1.symm
    rcases hy.2.2 with h | h
    · rw [hf] at h; cases h
    · simp [hkp, heq, h]

/-- The ops a narrowed signature lists at aborting kinds: the full one's it still lists so. -/
theorem fixed_om {s : W2.Sig} {keep : String → Bool} {fin : Bool}
    (hkey : fin = true → KeyOK (sigOm s keep false)) (hao : AbOf (sigOm s keep fin) s) :
    ((sigOm s keep fin).kinds.map (·.1)).filter
        (fun o => ((sigOm s keep fin).kinds.lookup o).any W2.kindAb) =
      (((s.kinds.map (·.1)).filter fun o => (s.kinds.lookup o).any W2.kindAb).filter
        (abIn (sigOm s keep fin))) := by
  have hl := lookup_any_om hkey hao (Q := W2.kindAb) (fun _ h => h)
  have hk : (sigOm s keep fin).kinds =
      s.kinds.filter (fun x => (!W2.kindAb x.2 || keep x.1) && (!fin || !W2.kindS x.2)) := rfl
  simp only [hl]
  rw [List.filter_filter, List.filter_map, List.filter_map, hk, List.filter_filter]
  congr 1
  refine List.filter_congr fun x hx => ?_
  simp only [Function.comp]
  cases hin : abIn (sigOm s keep fin) x.1
  · simp
  · simp [abIn_keeps hkey hx hin]

/-- What leaving ops out keeps of a pair's escapes through capability `j`: those by ops the
narrowed signature still lists at aborting kinds. -/
theorem escOpsOf_om {e : Check.Eff} {sigs sigs' : List W2.Sig} {j : Nat}
    (hl : sigs'.length = sigs.length)
    (hn : ∀ s s', sigs[j]? = some s → sigs'[j]? = some s' → NarrowSig s' s) :
    escOpsOf e sigs' j = (escOpsOf e sigs j).filter (abAt sigs' j) := by
  unfold escOpsOf
  rw [List.filter_flatMap]
  refine flatMap_congr_mem fun c _ => ?_
  by_cases hj : j < sigs.length
  · have hj' : j < sigs'.length := by omega
    have hs := List.getElem?_eq_getElem hj
    have hs' := List.getElem?_eq_getElem hj'
    obtain ⟨⟨keep, fin, hk, hkey⟩, hao⟩ := hn _ _ hs hs'
    have hab : ∀ o, abAt sigs' j o = abIn sigs'[j] o := by intro o; simp [abAt, hs']
    cases c with
    | fixed =>
      simp only [HoldsIdx, hs, hs', Option.any_some, Option.map_some, Option.getD_some]
      have hfx := fixed_om (s := sigs[j]) hkey (by rw [← hk]; exact hao)
      rw [← hk] at hfx
      cases hab' : sigs'[j].ab
      · have hnil : (sigs'[j].kinds.map (·.1)).filter
            (fun o => (sigs'[j].kinds.lookup o).any W2.kindAb) = [] := by
          rw [List.filter_eq_nil_iff]
          intro o _ ho
          cases hlo : sigs'[j].kinds.lookup o with
          | none => rw [hlo] at ho; cases ho
          | some k =>
            rw [hlo] at ho
            have : sigs'[j].ab = true :=
              List.any_eq_true.mpr ⟨(o, k), W2.lookup_mem hlo, by simpa using ho⟩
            rw [hab'] at this; cases this
        cases hs0 : sigs[j].ab
        · simp
        · simp only [ite_true, Bool.false_eq_true, ite_false]
          rw [show (List.filter (abAt sigs' j) _) = List.filter (abIn sigs'[j]) _ from
            List.filter_congr fun o _ => hab o, ← hfx, hnil]
      · have hs0 : sigs[j].ab = true := by
          obtain ⟨x, hx, hxa⟩ := List.any_eq_true.mp hab'
          refine List.any_eq_true.mpr ⟨x, ?_, hxa⟩
          rw [hk] at hx
          simp only [sigOm, List.mem_filter] at hx
          exact hx.1
        simp only [hs0, ite_true]
        rw [show (List.filter (abAt sigs' j) _) = List.filter (abIn sigs'[j]) _ from
          List.filter_congr fun o _ => hab o, ← hfx]
    | cap i n =>
      cases n with
      | kind op k =>
        simp only [HoldsIdx, hs, hs', Option.any_some]
        by_cases hij : i = j
        · subst hij
          simp only [beq_self_eq_true, Bool.true_and]
          have := lookup_any_om (s := sigs[i]) (op := op) hkey (by rw [← hk]; exact hao)
            (Q := fun ks => W2.kindAb ks && Check.kindWithout ks Check.ONLY_A == some k)
            (fun ks h => by simp only [Bool.and_eq_true] at h; exact h.1)
          rw [← hk] at this
          rw [this]
          cases (sigs[i].kinds.lookup op).any
              (fun ks => W2.kindAb ks && Check.kindWithout ks Check.ONLY_A == some k) <;>
            cases hb : abIn sigs'[i] op <;> simp [List.filter, hab, hb]
        · have hb : (i == j) = false := by simpa using hij
          simp [hb]
      | _ => simp [HoldsIdx]
    | _ => simp [HoldsIdx]
  · have hj' : ¬ j < sigs'.length := by omega
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hj), List.getElem?_eq_none (Nat.le_of_not_lt hj')]
    cases c with
    | fixed => simp [HoldsIdx, List.getElem?_eq_none (Nat.le_of_not_lt hj),
        List.getElem?_eq_none (Nat.le_of_not_lt hj')]
    | cap i n =>
      cases n <;> simp [HoldsIdx, List.getElem?_eq_none (Nat.le_of_not_lt hj),
        List.getElem?_eq_none (Nat.le_of_not_lt hj')]
    | _ => simp [HoldsIdx]

theorem escsOf_om {e : Check.Eff} {n : Nat} {sigs sigs' : List W2.Sig}
    (hl : sigs'.length = sigs.length)
    (hn : ∀ (j : Nat) s s', sigs[j]? = some s → sigs'[j]? = some s' → NarrowSig s' s) :
    escsOf e n sigs' = (escsOf e n sigs).filter (fun x => abAt sigs' x.1 x.2) := by
  unfold escsOf
  rw [List.filter_flatMap]
  refine flatMap_congr_mem fun j _ => ?_
  rw [escOpsOf_om hl (hn j), List.filter_map]
  rfl

/-- **The data of a pair at narrowed signatures**: the full pair's `with` type, its escapes and
`finally`'s by ops the narrowed signatures still list at aborting kinds, `finally` aborting if
one of those is left. -/
theorem certEntry_om {h : HandlerDecl} {hi : HandlerIface} {sigs sigs' : List W2.Sig}
    (hl : sigs'.length = sigs.length)
    (hn : ∀ (j : Nat) s s', sigs[j]? = some s → sigs'[j]? = some s' → NarrowSig s' s) :
    (certEntry h sigs' hi).wty = (certEntry h sigs hi).wty ∧
    (certEntry h sigs' hi).escs =
      (certEntry h sigs hi).escs.filter (fun x => abAt sigs' x.2.1 x.2.2) ∧
    (certEntry h sigs' hi).finEscs =
      (certEntry h sigs hi).finEscs.filter (fun x => abAt sigs' x.1 x.2) ∧
    (certEntry h sigs' hi).finAb =
      ((certEntry h sigs hi).finAb && !(certEntry h sigs' hi).finEscs.isEmpty) := by
  have hE : ∀ e : Check.Eff, escsOf e h.caps.length sigs' =
      (escsOf e h.caps.length sigs).filter (fun x => abAt sigs' x.1 x.2) :=
    fun e => escsOf_om hl hn
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [certEntry]
    rw [List.filter_flatMap]
    refine flatMap_congr_mem fun x _ => ?_
    rw [hE, List.filter_map]
    rfl
  · simp only [certEntry, hE]
  · simp only [certEntry, hE]
    generalize escsOf (hi.facts.fin.getD {}) h.caps.length sigs = L
    cases L with
    | nil => rfl
    | cons a L => simp

/-! ## What clauses and `finally` consult, served at the narrowed signatures -/

/-- A kind a suspending kind conforms to suspends. -/
theorem kindLe_s {a b : Kind} (h : W2.kindLe a b = true) (hb : W2.kindS b = true) : W2.kindS a = true := by
  cases a <;> cases b <;> revert h hb <;> decide

/-- What a clause or `finally` consults of the handler's capabilities, narrowed signatures serve
at the aborting kinds the full ones do. -/
theorem h_useOK {p : Program} {C : W2.Cert} {h : HandlerDecl} {hi : HandlerIface}
    {full sigs : List W2.Sig} (hh : h ∈ p.handlers) (hnd : (h.caps.map (·.name)).Nodup)
    (hnar : NarrowOK (consultN p C) h.name hi sigs full)
    {bound : List String} {e : Expr} (hb : (bound, e) ∈ handlerBodies h) :
    ∀ u ∈ uses p C (consultN p C) e, u.1 ∉ bound →
      UseOK (W2.capsCtx h.caps sigs) (W2.capsCtx h.caps full) u := by
  intro u hu hbu s s' hB hB' ks hl hab
  obtain ⟨e, hBe, hse⟩ := capSig_some hB
  obtain ⟨j, cp, s1, hcp, hs, hname, he⟩ := capsCtx_find hBe
  subst he; cases hse
  have hjs : j < full.length := (List.getElem?_eq_some_iff.mp hs).1
  have hj2 : j < sigs.length := by rw [hnar.1]; exact hjs
  have hB2 := capsCtx_find_idx hnd hcp (List.getElem?_eq_getElem hj2)
  rw [hname] at hB2
  simp only [hB2, capSig, Option.some.injEq] at hB'; subst hB'
  exact (hnar.2 j s _ hs (List.getElem?_eq_getElem hj2)).2.2 u.2
    (body_consulted hh hb u hu hbu j cp hcp hname) ks hl hab

/-- What a clause or `finally` S-uses of the handler's capabilities, narrowed signatures serve as
the full ones where the facts suspend through them. -/
theorem h_suseOK {h : HandlerDecl} {sm : Summary} {hi : HandlerIface} {K : List (Check.Inst × Summary)}
    {N : String → Nat → List String} {full sigs : List W2.Sig}
    (hnd : (h.caps.map (·.name)).Nodup) (hnar : NarrowOK N h.name hi sigs full)
    (hle : SigsLe full sm.bounds)
    {bound : List String} {e : Expr} (hscov : SBodyCov K h sm hi bound e) :
    ∀ u ∈ suses e, u.1 ∉ bound →
      SUseOK (suspK K) (W2.capsCtx h.caps sigs) (W2.capsCtx h.caps full) u := by
  intro u hu hb s s' hB hB'
  obtain ⟨e, hBe, hse⟩ := capSig_some hB
  obtain ⟨j, cp, s1, hcp, hs, hname, he⟩ := capsCtx_find hBe
  subst he; cases hse
  have hjs : j < full.length := (List.getElem?_eq_some_iff.mp hs).1
  have hj2 : j < sigs.length := by rw [hnar.1]; exact hjs
  have hB2 := capsCtx_find_idx hnd hcp (List.getElem?_eq_getElem hj2)
  rw [hname] at hB2
  simp only [hB2, capSig, Option.some.injEq] at hB'; subst hB'
  obtain ⟨-, hkl, -⟩ := hnar.2 j s sigs[j] hs (List.getElem?_eq_getElem hj2)
  have hjb : j < sm.bounds.length := by rw [← hle.1]; exact hjs
  have hle' := hle.2 j s sm.bounds[j] hs (List.getElem?_eq_getElem hjb)
  have hc := hscov u hu hb j cp sm.bounds[j] hcp hname (List.getElem?_eq_getElem hjb)
  obtain ⟨x, sk⟩ := u
  rcases hkl with hkl | hsa
  · cases sk with
    | op o => exact fun k hl hS hA => hkl o k hl hS hA
    | call => exact hkl
    | with_ hn i => exact fun _ => hkl
  · cases sk with
    | op o =>
      intro k hl hS _
      obtain ⟨kw, hkw, hlk⟩ := hle'.2.1 o k hl
      have := hc (by simp [hkw, kindLe_s hlk hS])
      rw [hsa] at this; cases this
    | call =>
      show KeepsLin sigs[j] s
      intro op k hl hks _
      obtain ⟨kw, hkw, hlk⟩ := hle'.2.1 op k hl
      have := hc op (by simp [hkw, kindLe_s hlk hks])
      rw [hsa] at this; cases this
    | with_ hn i =>
      intro hns
      have := hc.1 hns
      rw [hsa] at this; cases this

/-! ## A pair at narrowed signatures checks -/

theorem opsIn_abIn {Γ : W2.Ctx} {x : String} {s : W2.Sig}
    (h : KW.Soundness.Ctx.capSig Γ x = some s) {ops : List String} {o : String}
    (ho : o ∈ opsIn Γ x ops) : abIn s o = true := by
  unfold opsIn at ho
  rw [h] at ho
  exact (List.mem_filter.mp ho).2

/-- An op an abort point through the handler's capability `j` keeps after the move is one the
narrowed signature there lists at an aborting kind (decision 2483: over `capsCtxE`). -/
theorem swR_abAt {cps : List CapParam} {sigs sigs0 : List W2.Sig} {pre : W2.Ctx} {r r' : W2.Arr}
    (hnd : (cps.map (·.name)).Nodup)
    (hsh : Sh p (capsCtxE p cps sigs0) pre r.ctx) (hpre : pre.find r.cap = none)
    (hs : swR (capsCtxE p cps sigs) (capsCtxE p cps sigs0) r = some r')
    {j : Nat} {cp : CapParam} (hcp : cps[j]? = some cp) (hn : cp.name = r.cap) (hj : j < sigs.length)
    {o : String} (ho : o ∈ r'.ops) : abAt sigs j o = true := by
  obtain ⟨rfl, -, -, -, -⟩ := swR_some hs
  have hcs : KW.Soundness.Ctx.capSig (sw (capsCtxE p cps sigs) (capsCtxE p cps sigs0) r.ctx) r.cap =
      some sigs[j] := by
    rw [sw_capSig hsh, capSig_pre_none hpre, ctx_capSig_eq, capSig_capsCtxE, ← hn,
      capsCtx_find_idx hnd hcp (List.getElem?_eq_getElem hj)]
    rfl
  have := opsIn_abIn hcs ho
  simp [abAt, List.getElem?_eq_getElem hj, this]

/-- An abort point of a clause after the move: acceptable under the narrowed pair's escapes if
it was under the full pair's. -/
theorem clauseArrOk_sw {B' B : W2.Ctx} {h : HandlerDecl} {wty : Ty} {E E' : Nat → List String}
    {fal : Bool} {r r' : W2.Arr} (hs : swR B' B r = some r')
    (hE : r.cap ≠ "self" → ∀ (j : Nat) cp, h.caps[j]? = some cp → cp.name = r.cap →
      ∀ o ∈ r'.ops, o ∈ E j → o ∈ E' j)
    (hok : W2.clauseArrOk h wty E fal r = true) : W2.clauseArrOk h wty E' fal r' = true := by
  obtain ⟨-, hc, hv, -, hsub⟩ := swR_some hs
  unfold W2.clauseArrOk W2.capEsc at hok ⊢
  rw [hc, hv]
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok ⊢
  rcases hok with h1 | ⟨h1, h2, h3⟩
  · exact .inl h1
  · refine .inr ⟨h1, h2, fun j hj => ?_⟩
    have := h3 j hj
    simp only [bne_iff_ne, ne_eq, List.contains_iff_mem] at this ⊢
    rcases this with h4 | h4
    · exact .inl h4
    · by_cases hcj : h.caps[j]?.map (·.name) = some r.cap
      · right
        intro o ho
        obtain ⟨cp, hcp, hcpn⟩ := Option.map_eq_some_iff.mp hcj
        exact hE (by simpa using h2) j cp hcp hcpn o ho (h4 o (hsub o ho))
      · exact .inl hcj

/-- A clause's outcome after the move: acceptable under the narrowed pair's escapes if it was
under the full pair's. -/
theorem clauseOutOk_sw {p : Program} {B' B : W2.Ctx} (hB : BOm B' B) {h : HandlerDecl} {wty : Ty}
    {E E' : Nat → List String} {od : OpDecl} {k : Kind} {o : W2.Out} {d : W2.Ctx} (hd : o.ctx = d ++ B)
    (harr : ∀ r ∈ o.arr, ∀ r', swR B' B r = some r' → ∀ fal,
      W2.clauseArrOk h wty E fal r = true → W2.clauseArrOk h wty E' fal r' = true)
    (hok : W2.clauseOutOk p h wty E od k o = true) :
    W2.clauseOutOk p h wty E' od k (swO B' B o) = true := by
  have hm : (sw B' B o.ctx).mdFree p = o.ctx.mdFree p := by rw [hd, sw_app, mdFree_append hB]
  have hall : ∀ fal, o.arr.all (W2.clauseArrOk h wty E fal) = true →
      (o.arr.filterMap (swR B' B)).all (W2.clauseArrOk h wty E' fal) = true := by
    intro fal ha
    refine List.all_eq_true.mpr fun r' hr' => ?_
    obtain ⟨r, hr, hs⟩ := List.mem_filterMap.mp hr'
    exact harr r hr r' hs fal (List.all_eq_true.mp ha r hr)
  cases k <;> simp only [W2.clauseOutOk, swO_ty, swO_ctx, swO_arr, hm, Bool.and_eq_true] at hok ⊢
  · exact ⟨isEmpty_swR hok.1, hok.2⟩
  · exact ⟨hall true hok.1, hok.2⟩
  · exact ⟨hall false hok.1, hok.2⟩
  · exact ⟨isEmpty_swR hok.1, hok.2⟩
  · exact ⟨hall false hok.1, hok.2⟩
  · exact ⟨hall false hok.1, hok.2⟩

/-- A suspending clause's `cont k` binder, innermost in its context. -/
def contPre (cl : Clause) (od : OpDecl) : W2.Ctx :=
  match cl.cont with
  | some k => if W2.kindS cl.kind then [(k, W2.Entry.loc (.cont od.ret cl.kind) true)] else []
  | none => []

/-- A clause's context: its locals (`cont k`, parameters), `self`, then the handler's
capabilities at `sigs` (decision 2483: `capsCtxE`). -/
theorem clauseCtx_pre {p : Program} {h : HandlerDecl} {cl : Clause} {od : OpDecl}
    (hod : W2.findOp p h.effect cl.op = some od) (sigs : List W2.Sig) :
    clauseCtxR p h sigs cl = (contPre cl od ++ (W2.paramsCtx cl.params (clauseNode cl) ++
      [("self", W2.selfE p h false)])) ++ capsCtxE p h.caps sigs := by
  unfold clauseCtxR contPre
  rw [hod]
  cases cl.cont with
  | none => simp
  | some k => cases W2.kindS cl.kind <;> simp

/-- The op results the certificate's pair at `sigs` states, when every pair of handler `hn` states
`R` (`certResults`, decision 1512) and one is at `sigs` (decision 2483: as `finCtxW`'s own
instance reads them). -/
theorem certResults_find {C : W2.Cert} {hn : String} {sigs : List W2.Sig}
    {R : List (String × W2.OpRes)} (hR : ∀ c ∈ C.handlers, c.handler = hn → c.results = R)
    (hm : ∃ c ∈ C.handlers, c.handler = hn ∧ c.sigs = sigs) :
    (W2.findCert C hn sigs).map (·.results) = some R := by
  obtain ⟨c, hc, hcn, hcs⟩ := hm
  cases hf : W2.findCert C hn sigs with
  | none =>
    unfold W2.findCert at hf
    have := List.find?_eq_none.mp hf c hc
    simp [hcn, hcs] at this
  | some c' =>
    unfold W2.findCert at hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    exact congrArg some (hR c' (List.mem_of_find?_eq_some hf) hp.1)

theorem any_caps {X : W2.Ctx} (hX : CapsOnly X) (f : String × W2.Entry → Bool)
    (hf : ∀ y s, f (y, .cap s) = false) (hi : ∀ y i, f (y, .inst i) = false)
    (ho : ∀ y, f (y, .other) = false) : X.any f = false := by
  rw [List.any_eq_false]
  intro x hx
  obtain ⟨y, e⟩ := x
  rcases hX (y, e) hx with ⟨s, hs⟩ | ⟨s, hs⟩ | hs <;> simp only at hs <;> subst hs <;> simp [hf, hi, ho]

/-- `finally`'s context of a handler without fields under a pair with no loan pairs or modes: its
own capability (at `finSig`) and `self`, then the handler's capabilities at `sigs` (decision
2483). -/
theorem finCtxW_split {p : Program} {C : W2.Cert} {h : HandlerDecl} {sigs : List W2.Sig}
    (hf : h.fields = [])
    (hLM : ((W2.findCert C h.name sigs).map (·.loans)).getD [] = [] ∧
      ((W2.findCert C h.name sigs).map (·.modes)).getD [] = []) :
    W2.finCtxW p C h sigs = ((h.finallyCap.map fun c =>
      (c, finOwnE p h ((W2.findCert C h.name sigs).map (·.results)) (W2.finSig p h))).toList ++
      [("self", W2.Entry.other)]) ++ capsCtxE p h.caps sigs := by
  simp only [W2.finCtxW, W2.selfE, hf, List.isEmpty_nil, ite_true, hLM.1, hLM.2, capsCtxW_nil]
  simp [finOwnE]

/-- `finally`'s context under a pair without loan pairs and modes: its own capability, `self`
(owning the fields, slice B), then Δ_inst's `capsCtxE` entries. -/
theorem finCtxW_splitE {p : Program} {C : W2.Cert} {h : HandlerDecl} {sigs : List W2.Sig}
    (hLM : ((W2.findCert C h.name sigs).map (·.loans)).getD [] = [] ∧
      ((W2.findCert C h.name sigs).map (·.modes)).getD [] = []) :
    W2.finCtxW p C h sigs = ((h.finallyCap.map fun c =>
      (c, finOwnE p h ((W2.findCert C h.name sigs).map (·.results)) (W2.finSig p h))).toList ++
      [("self", W2.selfE p h true)]) ++ capsCtxE p h.caps sigs := by
  simp only [W2.finCtxW, hLM.1, hLM.2, capsCtxW_nil]
  simp [finOwnE]

/-- The prefix of a clause's context binds no capability. -/
theorem clausePre_noCaps (p : Program) (h : HandlerDecl) (cl : Clause) (od : OpDecl) :
    ∀ e ∈ contPre cl od ++ (W2.paramsCtx cl.params (clauseNode cl) ++
      [("self", W2.selfE p h false)]), capSig (some e.2) = none := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · unfold contPre at he
    split at he
    · split at he
      · simp only [List.mem_singleton] at he; subst he; rfl
      · cases he
    · cases he
  · rcases List.mem_append.mp he with he | he
    · exact params_noCaps cl.params _ e he
    · simp at he; subst he
      rcases selfE_false_cases p h with e | e <;> simp only [e] <;> rfl

section
variable {p : Program} {C : W2.Cert} {N : String → Nat → List String} {U : W2.Sig → Prop}
  {NS : String → Nat → Bool}

/-- **A certificate pair at narrowed signatures** checks, from the pair at the full ones with the
same data but for its escapes by ops the narrowed signatures no longer list, when what its
clauses and `finally` consult and S-use of the handler's capabilities is served alike (decision
2483: both pairs without loan pairs or modes, the same op results, so their contexts are
`capsCtxE`'s, instances where there is handler state). -/
theorem certOk_om (_hfr : DeclW3 p)
    (hesc : ∀ hn sigs, EscAb C hn sigs) (hP : PairOm C N NS U)
    (hH : ∀ h ∈ p.handlers, U (W2.handlerSig p h)) (hHF : ∀ h ∈ p.handlers, U (W2.finSig p h))
    {ce0 ce : W2.HCert} {h : HandlerDecl} (hf : findHandler p ce0.handler = some h)
    (hnd : (h.caps.map (·.name)).Nodup) (hh : ce.handler = ce0.handler) (hw : ce.wty = ce0.wty)
    (he : ce.escs = ce0.escs.filter (fun x => abAt ce.sigs x.2.1 x.2.2))
    (hfe : ce.finEscs = ce0.finEscs.filter (fun x => abAt ce.sigs x.1 x.2))
    (ha : ce.finAb = (ce0.finAb && !ce.finEscs.isEmpty)) (hl : ce.sigs.length = ce0.sigs.length)
    (hdrop : ∀ (j : Nat) s s', ce0.sigs[j]? = some s → ce.sigs[j]? = some s' → NarrowSig s' s)
    (hU' : ∀ sg ∈ ce.sigs, U sg)
    (hR : (W2.findCert C h.name ce.sigs).map (·.results) =
      (W2.findCert C h.name ce0.sigs).map (·.results))
    (hLM : ((W2.findCert C h.name ce.sigs).map (·.loans)).getD [] = [] ∧
      ((W2.findCert C h.name ce.sigs).map (·.modes)).getD [] = [])
    (hLM0 : ((W2.findCert C h.name ce0.sigs).map (·.loans)).getD [] = [] ∧
      ((W2.findCert C h.name ce0.sigs).map (·.modes)).getD [] = [])
    (hcn : ∀ cl ∈ h.clauses, W2.kindS cl.kind = false → cl.cont = none)
    (hcl : ∀ cl ∈ h.clauses, ∀ u ∈ uses p C N cl.body,
      u.1 ∉ ("self" :: cl.params.map (·.name)) ++ cl.cont.toList →
      UseOK (W2.capsCtx h.caps ce.sigs) (W2.capsCtx h.caps ce0.sigs) u)
    (hscl : ∀ cl ∈ h.clauses, ∀ u ∈ suses cl.body,
      u.1 ∉ ("self" :: cl.params.map (·.name)) ++ cl.cont.toList →
      SUseOK NS (W2.capsCtx h.caps ce.sigs) (W2.capsCtx h.caps ce0.sigs) u)
    (hfin : ∀ fb, h.finBody = some fb → ∀ u ∈ uses p C N fb, u.1 ∉ "self" :: h.finallyCap.toList →
      UseOK (W2.capsCtx h.caps ce.sigs) (W2.capsCtx h.caps ce0.sigs) u)
    (hsfin : ∀ fb, h.finBody = some fb → ∀ u ∈ suses fb, u.1 ∉ "self" :: h.finallyCap.toList →
      SUseOK NS (W2.capsCtx h.caps ce.sigs) (W2.capsCtx h.caps ce0.sigs) u)
    (h0 : W2.certOk p C ce0 = true) : W2.certOk p C ce = true := by
  have hhm : h ∈ p.handlers := List.mem_of_find?_eq_some hf
  have hB := BOm.capsCtxE p h.caps ce.sigs ce0.sigs hl hdrop
  have hUB : ∀ x s', capSig ((capsCtxE p h.caps ce.sigs).find x) = some s' → U s' := fun x s' hx => by
    rw [capSig_capsCtxE] at hx
    obtain ⟨e, he0, hse⟩ := capSig_some hx
    obtain ⟨j, cp, s, -, hs, -, he'⟩ := capsCtx_find he0
    subst he'; cases hse; exact hU' _ (List.mem_of_getElem? hs)
  -- what is served alike of `W2.capsCtx` is of `capsCtxE`: both are read by signature
  have hUE : ∀ u, UseOK (W2.capsCtx h.caps ce.sigs) (W2.capsCtx h.caps ce0.sigs) u →
      UseOK (capsCtxE p h.caps ce.sigs) (capsCtxE p h.caps ce0.sigs) u := fun u hu s s' h1 h2 =>
    hu s s' (by rwa [capSig_capsCtxE] at h1) (by rwa [capSig_capsCtxE] at h2)
  have hSE : ∀ u, SUseOK NS (W2.capsCtx h.caps ce.sigs) (W2.capsCtx h.caps ce0.sigs) u →
      SUseOK NS (capsCtxE p h.caps ce.sigs) (capsCtxE p h.caps ce0.sigs) u := fun u hu s s' h1 h2 =>
    hu s s' (by rwa [capSig_capsCtxE] at h1) (by rwa [capSig_capsCtxE] at h2)
  unfold W2.certOk at h0 ⊢
  rw [hh, hf] at *
  simp only [Bool.and_eq_true] at h0 ⊢
  obtain ⟨hok, hfb⟩ := h0
  unfold W2.handlerOk at hok ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok ⊢
  obtain ⟨hok1, h5⟩ := hok
  have hlen : ce.sigs.length = h.caps.length := by rw [hl]; exact hok1.1.2
  refine ⟨⟨by simpa [hl] using hok1, fun cl hclm => ?_⟩, ?_⟩
  · have hc := h5 cl hclm
    unfold W2.clauseOk at hc ⊢
    simp only [clauseCtxW_eq (cl := cl) hLM0.1 hLM0.2, W2.clauseOsOk] at hc
    simp only [clauseCtxW_eq (cl := cl) hLM.1 hLM.2, W2.clauseOsOk]
    rw [hR]
    split at hc
    · cases hc
    rename_i od hod
    simp only [Bool.and_eq_true] at hc ⊢
    obtain ⟨hk, hc⟩ := hc
    refine ⟨by rw [hw]; exact hk, ?_⟩
    rw [clauseCtx_pre hod] at hc
    rw [clauseCtx_pre hod]
    generalize hpre : contPre cl od ++ (W2.paramsCtx cl.params (clauseNode cl) ++
        [("self", W2.selfE p h false)]) = pre at hc ⊢
    have hpreNC : ∀ e ∈ pre, capSig (some e.2) = none := by
      rw [← hpre]; exact clausePre_noCaps p h cl od
    cases hch : W2.chk p C (pre ++ capsCtxE p h.caps ce0.sigs) cl.body with
    | none => rw [hch] at hc; cases hc
    | some o =>
      rw [hch] at hc
      have hnb : ∀ x, W2.Ctx.find pre x = none →
          x ∉ ("self" :: cl.params.map (·.name)) ++ cl.cont.toList := fun x hn hm => by
        rw [← hpre] at hn
        have hnm := find_none_not_mem hn
        rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_cons.mp hm with hm | hm
          · exact hnm ("self", W2.selfE p h false) (by simp) hm.symm
          · obtain ⟨q, hq, hq'⟩ := List.mem_map.mp hm
            exact hnm (q.name, W2.paramE q.ty (clauseNode cl)) (List.mem_append_right _
              (List.mem_append_left _ (List.mem_map.mpr ⟨q, List.mem_reverse.mpr hq, rfl⟩))) hq'
        · cases hkS : W2.kindS cl.kind with
          | false => rw [hcn cl hclm hkS] at hm; cases hm
          | true =>
            cases hk : cl.cont with
            | none => rw [hk] at hm; cases hm
            | some k =>
              rw [hk] at hm
              simp only [Option.toList_some, List.mem_singleton] at hm
              exact hnm (k, .loc (.cont od.ret cl.kind) true)
                (List.mem_append_left _ (by simp [contPre, hk, hkS])) hm.symm
      have hom := chk_om hesc hB hP hH cl.body _ o hch
        (fun u hu hn => hUE u (hcl cl hclm u hu (hnb u.1 hn)))
        (fun u hu hn => hSE u (hscl cl hclm u hu (hnb u.1 hn)))
        (hu_noCaps hpreNC hUB)
      rw [hom]
      obtain ⟨⟨d, hd, -⟩, harrsh⟩ := chk_sh hB.caps.1 hch
      have harrc := unit_arr_chk hesc cl.body hch
      simp only [Bool.and_eq_true] at hc ⊢
      obtain ⟨hc1, hc2⟩ := hc
      rw [hw]
      refine ⟨clauseOutOk_sw hB hd (fun r hr r' hs fal hok => clauseArrOk_sw hs (fun hns j cp hcp hcpn o ho hoE => ?_) hok) hc1, ?_⟩
      · rw [he, escOps_filter]
        refine List.mem_filter.mpr ⟨hoE, ?_⟩
        rcases arrCap_pre (harrc r hr) hpreNC with h0 | h0
        · obtain ⟨-, -, -, -, hsub⟩ := swR_some hs
          rw [h0] at hsub; exact absurd (hsub o ho) (by simp)
        · exact swR_abAt hnd (harrsh r hr) h0 hs hcp hcpn
            (by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hcp).1) ho
      · simp only [swO_ctx, swO_ty, swO_os, hd, sw_app, reach_om hB d]
        simp only [hd] at hc2
        exact hc2
  · cases hfb' : h.finBody with
    | none => rw [hfb'] at hfb; exact hfb
    | some fb =>
      rw [hfb'] at hfb
      simp only at hfb ⊢
      rw [finCtxW_splitE hLM0] at hfb
      rw [finCtxW_splitE hLM, hR]
      generalize hpre : (h.finallyCap.map fun c => (c, finOwnE p h
          ((W2.findCert C h.name ce0.sigs).map (·.results)) (W2.finSig p h))).toList ++
          [("self", W2.selfE p h true)] = pre at hfb ⊢
      cases hch : W2.chk p C (pre ++ capsCtxE p h.caps ce0.sigs) fb with
      | none => rw [hch] at hfb; cases hfb
      | some o =>
        rw [hch] at hfb
        have hnb : ∀ x, W2.Ctx.find pre x = none → x ∉ "self" :: h.finallyCap.toList :=
          fun x hn hm => by
            rw [← hpre] at hn
            have hnm := find_none_not_mem hn
            rcases List.mem_cons.mp hm with hm | hm
            · exact hnm ("self", W2.selfE p h true) (by simp) hm.symm
            · cases hfc : h.finallyCap with
              | none => rw [hfc] at hm; cases hm
              | some c =>
                rw [hfc] at hm
                simp at hm
                exact hnm (c, finOwnE p h ((W2.findCert C h.name ce0.sigs).map (·.results))
                  (W2.finSig p h)) (by simp [hfc]) hm.symm
        have hom := chk_om hesc hB hP hH fb _ o hch
          (fun u hu hn => hUE u (hfin fb hfb' u hu (hnb u.1 hn)))
          (fun u hu hn => hSE u (hsfin fb hfb' u hu (hnb u.1 hn)))
          (fun x s' hx => by
            rw [find_append] at hx
            split at hx
            · rename_i e he'
              obtain ⟨y, hy⟩ := unit_find_mem_ctx he'
              have hpre' : ∀ z ∈ pre, capSig (some z.2) = none ∨
                  capSig (some z.2) = some (W2.finSig p h) := by
                intro z hz
                rw [← hpre] at hz
                rcases List.mem_append.mp hz with hz | hz
                · cases hfc : h.finallyCap with
                  | none => rw [hfc] at hz; cases hz
                  | some c =>
                    rw [hfc] at hz
                    simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hz
                    subst hz; exact .inr (capSig_finOwnE p h _ _)
                · simp only [List.mem_singleton] at hz; subst hz
                  left; unfold W2.selfE; split <;> rfl
              rcases hpre' _ hy with h' | h'
              · rw [show capSig (some e) = none from h'] at hx; cases hx
              · rw [show capSig (some e) = some (W2.finSig p h) from h'] at hx; cases hx
                exact hHF h hhm
            · exact hUB x s' hx)
        rw [hom]
        obtain ⟨⟨d, hd, -⟩, harrsh⟩ := chk_sh hB.caps.1 hch
        have harrc := unit_arr_chk hesc fb hch
        simp only [Bool.and_eq_true] at hfb ⊢
        obtain ⟨⟨⟨hab, hmd⟩, hall⟩, hself⟩ := hfb
        have hall' := List.all_eq_true.mp hall
        -- an abort point through a capability of the handler other than `finally`'s own: by ops
        -- of its signature at the index
        have hpreF : ∀ r ∈ o.arr, r.cap ≠ "self" → W2.Ctx.find pre r.cap = none := by
          intro r hr hns
          have hfc := (Bool.and_eq_true _ _).mp (hall' r hr)
          have hfc' : h.finallyCap ≠ some r.cap := by simpa using hfc.2
          rw [← hpre]
          cases hc : h.finallyCap with
          | none => simp [W2.Ctx.find, Ne.symm hns]
          | some c =>
            have hcr : c ≠ r.cap := fun e => hfc' (by rw [hc, e])
            simp [W2.Ctx.find, hcr, Ne.symm hns]
        have hE : ∀ r ∈ o.arr, ∀ r', swR (capsCtxE p h.caps ce.sigs) (capsCtxE p h.caps ce0.sigs) r =
            some r' → r.cap ≠ "self" → ∀ (j : Nat) cp, h.caps[j]? = some cp → cp.name = r.cap →
            ∀ o' ∈ r'.ops, o' ∈ W2.finOps ce0.finEscs j → o' ∈ W2.finOps ce.finEscs j := by
          intro r hr r' hs hns j cp hcp hcpn o' ho hoE
          rw [hfe, finOps_filter]
          exact List.mem_filter.mpr ⟨hoE, swR_abAt hnd (harrsh r hr) (hpreF r hr hns) hs hcp hcpn
            (by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hcp).1) ho⟩
        refine ⟨⟨⟨?_, hmd⟩, ?_⟩, ?_⟩
        · -- `finally` aborts after the move only through one of the handler's capabilities, by an
          -- op of the narrowed pair's `finally` escapes
          cases hab' : (swO (capsCtxE p h.caps ce.sigs) (capsCtxE p h.caps ce0.sigs) o).ab
          · rfl
          · simp only [W2.Out.ab, swO_arr, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hab'
            obtain ⟨r', hr'⟩ := List.exists_mem_of_ne_nil _ hab'
            obtain ⟨r, hr, hs⟩ := List.mem_filterMap.mp hr'
            obtain ⟨-, hc, -, -, -⟩ := swR_some hs
            have hrok := (Bool.and_eq_true _ _).mp (hall' r hr)
            have hcar := hrok.1
            unfold W2.clauseArrOk W2.capEsc at hcar
            simp only [Bool.false_and, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
              List.mem_range, bne_iff_ne, ne_eq] at hcar
            obtain ⟨-, hns, hj⟩ := hcar
            rcases harrc r hr with ⟨h1, -⟩ | ⟨-, sg, hfind, hne, -⟩
            · exact absurd h1 hns
            · -- the capability is the handler's, at some index
              rw [find_append_none (hpreF r hr hns)] at hfind
              obtain ⟨e, hfe', -⟩ : ∃ e, (capsCtxE p h.caps ce0.sigs).find r.cap = some e ∧ True := by
                rcases hfind with hfind | ⟨i, hfind, -⟩ <;> exact ⟨_, hfind, trivial⟩
              obtain ⟨j, cp, s, hcp, -, hcpn, -⟩ := capsCtxE_find hfe'
              have hjc : j < h.caps.length := (List.getElem?_eq_some_iff.mp hcp).1
              have hro' : r'.ops ≠ [] := by
                unfold swR at hs
                split at hs
                · rename_i hk
                  cases hs
                  simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hk
                  rcases hk with hk | hk
                  · exact absurd (List.isEmpty_iff.mp hk) hne
                  · exact hk
                · cases hs
              obtain ⟨o', ho'⟩ := List.exists_mem_of_ne_nil _ hro'
              have hsub := (swR_some hs).2.2.2.2 o' ho'
              have h4 := hj j hjc
              simp only [Bool.or_eq_true, List.all_eq_true, List.contains_iff_mem] at h4
              have hcj : h.caps[j]?.map (·.name) = some r.cap := by rw [hcp, ← hcpn]; rfl
              rcases h4 with h4 | h4
              · simp [hcj] at h4
              · have hin := hE r hr r' hs hns j cp hcp hcpn o' ho' (h4 o' hsub)
                have hne' : ce.finEscs ≠ [] := by
                  intro hn; rw [hn] at hin; simp [W2.finOps] at hin
                have hab0 : ce0.finAb = true := by
                  have : o.ab = true := by
                    simp only [W2.Out.ab, Bool.not_eq_true', List.isEmpty_eq_false_iff]
                    exact List.ne_nil_of_mem hr
                  simpa [this] using hab
                simp [ha, hab0, hne']
        · refine List.all_eq_true.mpr fun r' hr' => ?_
          obtain ⟨r, hr, hs⟩ := List.mem_filterMap.mp hr'
          obtain ⟨-, hc, -, -, -⟩ := swR_some hs
          have hrok := (Bool.and_eq_true _ _).mp (hall' r hr)
          refine (Bool.and_eq_true _ _).mpr ⟨?_, by rw [hc]; exact hrok.2⟩
          rw [hw]
          exact clauseArrOk_sw hs (fun hns j cp hcp hcpn o' ho hoE =>
            hE r hr r' hs hns j cp hcp hcpn o' ho hoE) hrok.1
        · rw [swO_ctx, hd, sw_app, List.any_append,
            any_caps hB.caps.2 _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)]
          rw [hd, List.any_append, any_caps hB.caps.1 _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)]
            at hself
          exact hself


end

/-! ## `finally`'s own capability: from the handler's signature to `finSig` -/

/-- A lookup in a filtered list whose entries under the key agree. -/
theorem lookup_filter_same {l : List (String × Kind)} {o : String} {k : Kind}
    (hk : ∀ x ∈ l, x.1 = o → x.2 = k) (P : String × Kind → Bool) :
    (l.filter P).lookup o = if P (o, k) then l.lookup o else none := by
  induction l with
  | nil => split <;> rfl
  | cons a l ih =>
    obtain ⟨a1, a2⟩ := a
    have ih' := ih (fun x hx => hk x (List.mem_cons_of_mem _ hx))
    by_cases ha : a1 = o
    · subst ha
      have e := hk (a1, a2) List.mem_cons_self rfl
      simp only at e; subst e
      cases hP : P (a1, a2)
      · simp only [List.filter, hP, ih']; simp
      · simp [List.filter, hP, List.lookup]
    · have hne : (o == a1) = false := by simpa using Ne.symm ha
      cases hP : P (a1, a2) <;> simp only [List.filter, hP, List.lookup, hne, ih'] <;> rfl

/-- Every op has a clause: the handler's signature lists one kind per op name. -/
theorem handlerSig_same {p : Program} {h : HandlerDecl}
    (hops : ∀ od ∈ W2.effOps p h.effect, (h.clauses.find? (·.op == od.name)).isSome = true)
    {x y : String × Kind} (hx : x ∈ (W2.handlerSig p h).kinds) (hy : y ∈ (W2.handlerSig p h).kinds)
    (hxy : x.1 = y.1) : x.2 = y.2 := by
  simp only [W2.handlerSig, List.mem_map] at hx hy
  obtain ⟨od1, hod1, rfl⟩ := hx
  obtain ⟨od2, hod2, rfl⟩ := hy
  simp only at hxy ⊢
  obtain ⟨c1, hc1⟩ := Option.isSome_iff_exists.mp (hops od1 hod1)
  obtain ⟨c2, hc2⟩ := Option.isSome_iff_exists.mp (hops od2 hod2)
  rw [hc1, hc2]
  rw [hxy, hc2] at hc1
  cases hc1; rfl

/-- `finSig`'s lookups are the handler signature's non-suspending ones. -/
theorem finSig_lookup {p : Program} {h : HandlerDecl}
    (hops : ∀ od ∈ W2.effOps p h.effect, (h.clauses.find? (·.op == od.name)).isSome = true)
    (o : String) : (W2.finSig p h).kinds.lookup o =
      ((W2.handlerSig p h).kinds.lookup o).filter fun k => !W2.kindS k := by
  cases hl : (W2.handlerSig p h).kinds.lookup o with
  | none => exact lookup_filter_none hl
  | some ks =>
    have hm := W2.lookup_mem hl
    unfold W2.finSig
    rw [lookup_filter_same (k := ks) (fun x hx hxo => handlerSig_same hops hx hm hxo), hl]
    cases hS : W2.kindS ks <;> simp [hS, Option.filter]

theorem finSig_abOf {p : Program} {h : HandlerDecl}
    (hops : ∀ od ∈ W2.effOps p h.effect, (h.clauses.find? (·.op == od.name)).isSome = true) :
    AbOf (W2.finSig p h) (W2.handlerSig p h) := by
  intro o ks hl _
  rw [finSig_lookup hops] at hl
  cases hh : (W2.handlerSig p h).kinds.lookup o with
  | none => rw [hh] at hl; cases hl
  | some k =>
    rw [hh] at hl
    simp only [Option.filter_some] at hl
    split at hl
    · exact hl
    · cases hl

/-- **`finally` at `finSig`** (`FinConv`): what it S-uses of its own capability (`FinOwn`) gives no
S edge to it: it performs no suspending op of it, calls nothing with it while it has one, and
supplies it to `with`s that do not suspend through it, so consult no suspending op of it
(`consulted_susp`); leaving out the suspending ops changes nothing but the escapes by them
(decision 2483: a handler without fields, its pair without loan pairs or modes; the own
capability an instance where there is handler state). -/
theorem finConv_of {p : Program} {C : W2.Cert} {U : W2.Sig → Prop} {K : List (Check.Inst × Summary)}
    {h : HandlerDecl} {fb : Expr} {sigs : List W2.Sig}
    (hesc : ∀ hn sigs, EscAb C hn sigs) (hP : PairOm C (consultN p C) (suspK K) U)
    (hH : ∀ h ∈ p.handlers, U (W2.handlerSig p h))
    (hHF : U (W2.finSig p h)) (hU : ∀ sg ∈ sigs, U sg)
    (hops : ∀ od ∈ W2.effOps p h.effect, (h.clauses.find? (·.op == od.name)).isSome = true)
    (hcov : HandlerCovers p K)
    (hkn : ∀ h ∈ p.handlers, ∃ sm hi, K.lookup (.handler h.name) = some sm ∧ sm.handler = some hi ∧
      sm.bounds.length = h.caps.length)
    (hown : FinOwn p K h fb) (hfl : h.fields = [])
    (hLM : ((W2.findCert C h.name sigs).map (·.loans)).getD [] = [] ∧
      ((W2.findCert C h.name sigs).map (·.modes)).getD [] = []) : FinConv p C h fb sigs := by
  intro o ho
  have hab := finSig_abOf hops
  have hkey : KeyOK (sigOm (W2.handlerSig p h) (fun _ => true) false) := by
    rw [sigOm_true]; exact fun x hx y hy hxy => handlerSig_same hops hx hy hxy
  have hpre : BOm ((h.finallyCap.map fun c => (c, finOwnE p h
        ((W2.findCert C h.name sigs).map (·.results)) (W2.finSig p h))).toList ++
      [("self", W2.Entry.other)])
      ((h.finallyCap.map fun c => (c, finOwnE p h
        ((W2.findCert C h.name sigs).map (·.results)) (W2.handlerSig p h))).toList ++
      [("self", W2.Entry.other)]) := by
    cases hfc : h.finallyCap with
    | none => exact ⟨rfl, .inr (.inr ⟨rfl, rfl⟩), trivial⟩
    | some c =>
      simp only [Option.map_some, Option.toList_some, List.singleton_append]
      unfold finOwnE
      split
      · refine ⟨rfl, .inr (.inl ⟨_, fun _ => true, true, rfl, ?_, ?_, fun _ => hkey⟩), rfl,
          .inr (.inr ⟨rfl, rfl⟩), trivial⟩
        · rw [finSig_eq_sigOm]
        · show AbOf (sigOm (W2.handlerSig p h) (fun _ => true) true) (W2.handlerSig p h)
          rw [← finSig_eq_sigOm]; exact hab
      · refine ⟨rfl, .inl ⟨W2.handlerSig p h, fun _ => true, true, rfl, ?_, ?_, fun _ => hkey⟩, rfl,
          .inr (.inr ⟨rfl, rfl⟩), trivial⟩
        · rw [finSig_eq_sigOm]
        · rw [← finSig_eq_sigOm]; exact hab
  have hB : BOm (W2.finCtxW p C h sigs) (finCtxH p C h sigs) := by
    rw [finCtxW_split hfl hLM]; unfold finCtxH; rw [W2.selfE_eq hfl]
    exact BOm.append hpre (BOm.capsCtxE p h.caps sigs sigs rfl fun j s s' h1 h2 => by
      rw [h1] at h2; cases h2; exact NarrowSig.refl s)
  -- a name other than the own capability finds the same entry in both contexts
  have hsame : ∀ x, h.finallyCap ≠ some x →
      (W2.finCtxW p C h sigs).find x = (finCtxH p C h sigs).find x := by
    intro x hx
    rw [finCtxW_split hfl hLM]; unfold finCtxH; rw [W2.selfE_eq hfl]
    cases hfc : h.finallyCap with
    | none => rfl
    | some c =>
      have hne : c ≠ x := fun e => hx (by rw [hfc, e])
      simp [W2.Ctx.find, hne]
  have hfindH : ∀ c, h.finallyCap = some c → capSig ((finCtxH p C h sigs).find c) =
      some (W2.handlerSig p h) := by
    intro c hfc; unfold finCtxH; rw [hfc, W2.selfE_eq hfl]; simp [W2.Ctx.find, capSig_finOwnE]
  have hfindF : ∀ c, h.finallyCap = some c → capSig ((W2.finCtxW p C h sigs).find c) =
      some (W2.finSig p h) := by
    intro c hfc; rw [finCtxW_split hfl hLM, hfc]; simp [W2.Ctx.find, capSig_finOwnE]
  have hom := chk_om hesc hB hP hH fb [] o (by rw [List.nil_append]; exact ho)
    (fun u hu _ s s' h1 h2 ks hl hka => by
      by_cases hc : h.finallyCap = some u.1
      · rw [hfindH _ hc] at h1; cases h1
        rw [hfindF _ hc] at h2; cases h2
        have hos := hown u.1 hc
        rw [finSig_lookup hops, hl]
        cases hS : W2.kindS ks
        · simp [hS]
        · exfalso
          obtain ⟨x, oo⟩ := u
          rcases uses_split fb hu with hd | ⟨hn', j', hs, hc'⟩
          · rcases uses_suses_op fb hd with hm | hm
            · have := hos _ hm rfl
              simp only [OwnSUse, hl, Option.any_some, hS] at this
              cases this
            · exact absurd (hos _ hm rfl oo ks hl) (by simp [hS])
          · obtain ⟨hsk, hconf⟩ := hos _ hs rfl
            have hcons := mem_consultN.mp hc'
            obtain ⟨h', hh', hn'e, hj'⟩ := consulted_handler hcons
            obtain ⟨sm', hi', hsm', hhi', hl'⟩ := hkn h' hh'
            rw [hn'e] at hsm'
            have hj'' : j' < sm'.bounds.length := by rw [hl']; exact hj'
            have hbd := List.getElem?_eq_getElem hj''
            have hsus := hconf sm' hsm' _ hbd oo (by simp [hl, hS])
            have := consulted_susp hcov hkn hcons sm' hi' hsm' hhi' _ hbd hsus
            simp [suspK, hsm', hhi', this] at hsk
      · have e := hsame u.1 hc
        rw [e, h1] at h2; cases h2; exact hl)
    (fun u hu _ s s' h1 h2 => by
      by_cases hc : h.finallyCap = some u.1
      · rw [hfindH _ hc] at h1; cases h1
        rw [hfindF _ hc] at h2; cases h2
        have hos := hown u.1 hc u hu rfl
        obtain ⟨x, sk⟩ := u
        cases sk with
        | op o =>
          intro k hl hS _
          simp only [OwnSUse, hl, Option.any_some, hS] at hos
          cases hos
        | call =>
          intro op k hl hS _
          exact absurd (hos op k hl) (by simp [hS])
        | with_ hn j =>
          intro hns
          rw [hos.1] at hns; cases hns
      · have e := hsame u.1 hc
        rw [e, h1] at h2; cases h2
        obtain ⟨x, sk⟩ := u
        cases sk with
        | op o => exact fun _ hl _ _ => hl
        | call => exact KeepsLin.refl s
        | with_ hn j => exact fun _ => KeepsLin.refl s)
    (fun x s' hx => by
      rw [List.nil_append, finCtxW_split hfl hLM, find_append] at hx
      split at hx
      · rename_i e he'
        obtain ⟨y, hy⟩ := unit_find_mem_ctx he'
        rcases List.mem_append.mp hy with hy | hy
        · cases hfc : h.finallyCap with
          | none => rw [hfc] at hy; cases hy
          | some c =>
            rw [hfc] at hy
            simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hy
            cases hy; rw [capSig_finOwnE] at hx; cases hx; exact hHF
        · simp only [List.mem_singleton] at hy; cases hy; cases hx
      · obtain ⟨e, he0, hse⟩ := capSig_some hx
        obtain ⟨j, cp, s, -, hs, -, he'⟩ := capsCtxE_find he0
        subst he'; rw [capSig_capE] at hse; cases hse; exact hU _ (List.mem_of_getElem? hs))
  refine ⟨swO (W2.finCtxW p C h sigs) (finCtxH p C h sigs) o, by rw [List.nil_append] at hom; exact hom,
    rfl, fun a' ha' => ?_⟩
  obtain ⟨a, ha, hs⟩ := List.mem_filterMap.mp ha'
  obtain ⟨-, hc, hv, -, hsub⟩ := swR_some hs
  exact ⟨a, ha, hc, hv, hsub⟩

end KW.Refine
