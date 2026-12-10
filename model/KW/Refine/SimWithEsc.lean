/-
Per-op escapes at a `with` (decision 747): what the certificate pair's per-op escapes (`certEntry`,
read off each clause's effect) say of where weir records each one. An escape of a clause that runs
on its perform site is in the instance's `CapInfo.escapes` (`instEscapes` over `preSiteEff`), so
every perform or call that runs the clause takes it; one of another clause is in the site's effect
(`siteEff` of `at_with`). Both renamings keep a cause that holds at the signature W₂ supplies
(decision 334), and both add the escapes Δ_inst's own inline clauses take from there
(`siteEscapes`).
-/
module

public import KW.Refine.SimDefs
public import KW.Refine.EscWhy

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Cause)

/-- A capability with an aborting op `op` is wider than that op's non-aborting partner. -/
theorem wider_kind {c : CapSig} {op : String} {ks k : Kind} (hl : c.kinds.lookup op = some ks)
    (hab : W2.kindAb ks = true) (hk : Check.kindWithout ks Check.ONLY_A = some k) :
    c.wider (.kind op k) = true := by
  have hconf : Check.kindConforms ks k = true ∧ Check.kindConforms k ks = false := by
    cases ks <;> simp [W2.kindAb] at hab <;>
      simp [Check.kindWithout, Check.kindWithout.go, Check.kindEdges, Check.ONLY_A] at hk <;>
      subst hk <;> decide
  have hm := W2.lookup_mem hl
  unfold Check.CapSig.wider Check.Bound.violations
  simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq]
  intro hnil
  have hmem : Check.Narrowing.kind op k ∈ ((Check.Bound.exact c).narrow (.kind op k)).sig.kinds.filterMap
      fun (x : String × Kind) => match c.kinds.lookup x.1 with
        | some sk => if !Check.kindConforms x.2 sk then some (Check.Narrowing.kind x.1 x.2) else none
        | none => none := by
    refine List.mem_filterMap.mpr ⟨(op, k), ?_, ?_⟩
    · simp only [Check.Bound.narrow, Check.Bound.exact, List.mem_map]
      exact ⟨(op, ks), hm, by simp [hconf.1]⟩
    · simp [hl, hconf.2]
  simp only [Bool.not_eq_true'] at hmem
  simp only [List.append_eq_nil_iff] at hnil
  exact absurd hnil.1.1.1.1.1 (List.ne_nil_of_mem hmem)

theorem mem_siteFact {w : Check.WithSite} {f : Check.Fact} {c0 c : Cause} (h0 : c0 ∈ f)
    (h : c ∈ (match c0 with
      | .cap i n => match w.cap i with
        | some g => if g.sig.wider n then g.cause n else []
        | none => [.fixed]
      | .iface s => Check.ifaceFact s w.body w.answer
      | .fixed => [.fixed])) : c ∈ Check.siteFact w f := by
  unfold Check.siteFact
  exact uniq_mem.mpr (List.mem_flatMap.mpr ⟨c0, h0, h⟩)

/-- An op of a per-op escape of the pair at index `j`: a cause of the facts' edge to `j` that holds
by it at `sigs[j]` (`HoldsOp` with the index as uid). -/
theorem mem_escOpsOf {e : Check.Eff} {sigs : List W2.Sig} {j : Nat} {o : String}
    (h : o ∈ escOpsOf e sigs j) :
    ∃ c0 ∈ e.abortsWhy (· == (j : Int)), ∃ sg, sigs[j]? = some sg ∧ HoldsOp sg j o c0 := by
  unfold escOpsOf at h
  obtain ⟨c0, hc0, hm⟩ := List.mem_flatMap.mp h
  refine ⟨c0, hc0, ?_⟩
  split at hm
  · rename_i hh
    cases c0 with
    | fixed =>
      simp only at hm
      cases hs : sigs[j]? with
      | none => rw [hs] at hm; cases hm
      | some sg =>
        rw [hs] at hm
        simp only [Option.map_some, Option.getD_some, List.mem_filter] at hm
        obtain ⟨-, hl⟩ := hm
        cases hk : sg.kinds.lookup o with
        | none => rw [hk] at hl; cases hl
        | some ks =>
          rw [hk] at hl
          exact ⟨sg, rfl, ks, hk, by simpa using hl, .inl rfl⟩
    | cap i n =>
      cases n with
      | kind op k =>
        simp only [List.mem_singleton] at hm
        subst hm
        simp only [HoldsIdx, Bool.and_eq_true, beq_iff_eq] at hh
        obtain ⟨rfl, hh⟩ := hh
        cases hs : sigs[i]? with
        | none => rw [hs] at hh; cases hh
        | some sg =>
          rw [hs] at hh
          simp only [Option.any_some] at hh
          cases hk : sg.kinds.lookup o with
          | none => rw [hk] at hh; cases hh
          | some ks =>
            rw [hk] at hh
            simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at hh
            exact ⟨sg, rfl, ks, hk, hh.1, .inr ⟨k, rfl, hh.2⟩⟩
      | _ => simp [HoldsIdx] at hh
    | _ => simp [HoldsIdx] at hh
  · cases hm

/-- A per-op escape of `certEntry`: the clause of `o`, its effect, and the op of capability `j`. -/
theorem mem_certEscs {h : HandlerDecl} {sigs : List W2.Sig} {hi : Check.HandlerIface}
    {o : String} {j : Nat} {o' : String} (hm : (o, j, o') ∈ (certEntry h sigs hi).escs) :
    ∃ (k : Nat) (cl : Clause) (e : Check.Eff), h.clauses[k]? = some cl ∧ cl.op = o ∧
      hi.facts.clauses[k]? = some (some e) ∧ j < h.caps.length ∧ o' ∈ escOpsOf e sigs j := by
  simp only [certEntry, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨⟨cl, k⟩, hk, ⟨j', o''⟩, hjo, he⟩ := hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hcl : h.clauses[k]? = some cl := by
    have := List.mem_zipIdx hk
    obtain ⟨-, hlt, heq⟩ := this
    rw [heq]; exact List.getElem?_eq_getElem (by omega)
  simp only [escsOf, List.mem_flatMap, List.mem_map, List.mem_range] at hjo
  obtain ⟨j2, hj2, o2, ho2, he2⟩ := hjo
  simp only [Prod.mk.injEq] at he2
  obtain ⟨rfl, rfl⟩ := he2
  cases hc : (hi.facts.clauses[k]?).join with
  | none =>
    rw [hc] at ho2
    simp [escOpsOf, Check.Eff.abortsWhy, Check.uniq] at ho2
  | some e =>
    rw [hc] at ho2
    have he : hi.facts.clauses[k]? = some (some e) := by
      cases hk' : hi.facts.clauses[k]? with
      | none => rw [hk'] at hc; cases hc
      | some x => rw [hk'] at hc; simp at hc; rw [hc]
    exact ⟨k, cl, e, hcl, rfl, he, hj2, ho2⟩

/-- A cause of the facts' edge to Δ_inst index `j` that holds by op `o` at `sg` (narrower than the
capability `ci` supplied there) gives a cause of the renamed edge to `ci`'s level that holds by
`o` (`siteRen`, decision 334). -/
theorem siteRen_holdsOp {w : Check.WithSite} {e : Check.Eff} {j : Nat} {ci : CapInfo}
    {sg : W2.Sig} {c0 : Cause} {o : String}
    (hci : w.inst[j]? = some ci) (hle : SigLe sg ci.sig)
    (hc0 : c0 ∈ e.abortsWhy (· == (j : Int))) (hh : HoldsOp sg j o c0) :
    ∃ c ∈ (Check.siteRen w e).abortsWhy (· == ci.level), HoldsOp sg ci.uid o c := by
  have hjn : j < w.inst.length := (List.getElem?_eq_some_iff.mp hci).1
  have hlev : (if (0 ≤ (j : Int) && (j : Int) < (w.inst.length : Int)) = true then
      (w.inst[(j : Int).toNat]?).map (·.level)
      else if ((j : Int) == (w.inst.length : Int)) = true then some w.level
      else if ((j : Int) == Check.OUTER) = true then some Check.OUTER else none) = some ci.level := by
    have : (0 ≤ (j : Int) && (j : Int) < (w.inst.length : Int)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [if_pos this, Int.toNat_natCast, hci]; rfl
  have hout : ((j : Int) == Check.OUTER) = false := by
    simp only [Check.OUTER, beq_eq_false_iff_ne, ne_eq]; omega
  obtain ⟨ks, hks, hab, hc⟩ := hh
  rcases hc with rfl | ⟨k, rfl, hkw⟩
  · refine ⟨.fixed, ?_, ⟨ks, hks, hab, .inl rfl⟩⟩
    unfold Check.siteRen
    exact rename_why (level_of_abortsWhy hc0) (.inl hout) hlev (mem_siteFact hc0 (by simp))
  · obtain ⟨kw, hkw', hle'⟩ := hle.2.1 o ks hks
    obtain rfl := W2.kindLe_ab_eq hle' hab
    have hwide := wider_kind hkw' hab hkw
    refine ⟨.cap ci.uid (.kind o k), ?_, ⟨kw, hks, hab, .inr ⟨k, rfl, hkw⟩⟩⟩
    unfold Check.siteRen
    refine rename_why (level_of_abortsWhy hc0) (.inl hout) hlev (mem_siteFact hc0 ?_)
    have hcap : w.cap j = some ci := by simp [Check.WithSite.cap, hci]
    simp only [hcap, hwide]
    simp [Check.CapInfo.cause]

/-- The same of the site's effect (`siteEff`). -/
theorem siteEff_holdsOp {w : Check.WithSite} {e : Check.Eff} {j : Nat} {ci : CapInfo}
    {sg : W2.Sig} {c0 : Cause} {o : String}
    (hci : w.inst[j]? = some ci) (hle : SigLe sg ci.sig)
    (hc0 : c0 ∈ e.abortsWhy (· == (j : Int))) (hh : HoldsOp sg j o c0) :
    ∃ c ∈ (Check.siteEff w e).abortsWhy (· == ci.level), HoldsOp sg ci.uid o c :=
  let ⟨c, hc, hh'⟩ := siteRen_holdsOp hci hle hc0 hh
  ⟨c, siteRen_le_siteEff w e hc, hh'⟩

/-- A cause that holds by `o` names `o` of index `j`, or is `fixed`: the edge runs `o`'s clause of
Δ_inst capability `j` (`siteEscapes`). -/
theorem holdsOp_hop {e : Check.Eff} {sg : W2.Sig} {j : Nat} {o : String} {c0 : Cause}
    (hc0 : c0 ∈ e.abortsWhy (· == (j : Int))) (hh : HoldsOp sg j o c0) :
    (∃ k, Cause.cap j (.kind o k) ∈ e.abortsWhy (· == (j : Int))) ∨
      Cause.fixed ∈ e.abortsWhy (· == (j : Int)) := by
  obtain ⟨_ks, _, _, hc⟩ := hh
  rcases hc with rfl | ⟨k, rfl, -⟩
  · exact .inr hc0
  · exact .inl ⟨k, hc0⟩

/-- The same at weir's `before` site (`preSiteEff`), which an instance's escapes read. -/
theorem preSiteEff_holdsOp {inst : List CapInfo} {level : Int} {e : Check.Eff} {j : Nat}
    {ci : CapInfo} {sg : W2.Sig} {c0 : Cause} {o : String}
    (hci : inst[j]? = some ci) (hle : SigLe sg ci.sig)
    (hc0 : c0 ∈ e.abortsWhy (· == (j : Int))) (hh : HoldsOp sg j o c0) :
    ∃ c ∈ (Check.preSiteEff inst level e).abortsWhy (· == ci.level), HoldsOp sg ci.uid o c := by
  have hjn : j < inst.length := (List.getElem?_eq_some_iff.mp hci).1
  have hlev : (if (0 ≤ (j : Int) && (j : Int) < (inst.length : Int)) = true then
      (inst[(j : Int).toNat]?).map (·.level)
      else if ((j : Int) == (inst.length : Int)) = true then some level
      else if ((j : Int) == Check.OUTER) = true then some Check.OUTER else none) = some ci.level := by
    have : (0 ≤ (j : Int) && (j : Int) < (inst.length : Int)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [if_pos this, Int.toNat_natCast, hci]; rfl
  obtain ⟨ks, hks, hab, hc⟩ := hh
  have key : ∀ (r : Check.Renaming) c, c ∈ (e.rename r).abortsWhy (· == ci.level) →
      c ∈ (Check.siteEscapes inst e (e.rename r)).abortsWhy (· == ci.level) := fun r c hc =>
    siteEscapes_keep (wf_factAt (rename_wf _ _) hc) hc
  unfold Check.preSiteEff
  dsimp only
  rcases hc with rfl | ⟨k, rfl, hkw⟩
  · refine ⟨.fixed, key _ _ (rename_why (level_of_abortsWhy hc0) (.inr rfl) hlev ?_),
      ⟨ks, hks, hab, .inl rfl⟩⟩
    exact uniq_mem.mpr (List.mem_flatMap.mpr ⟨.fixed, hc0, by simp⟩)
  · obtain ⟨kw, hkw', hle'⟩ := hle.2.1 o ks hks
    obtain rfl := W2.kindLe_ab_eq hle' hab
    have hwide := wider_kind hkw' hab hkw
    refine ⟨.cap ci.uid (.kind o k), key _ _ (rename_why (level_of_abortsWhy hc0) (.inr rfl) hlev ?_),
      ⟨kw, hks, hab, .inr ⟨k, rfl, hkw⟩⟩⟩
    refine uniq_mem.mpr (List.mem_flatMap.mpr ⟨.cap j (.kind o k), hc0, ?_⟩)
    simp only [hci, hwide]
    simp [Check.CapInfo.cause]

/-- An instance's escapes list a clause that runs on its perform site, with each level of its
effect at the `before` site below the `with`, and that level's causes. -/
theorem mem_instEscapes {h : HandlerDecl} {facts : Check.WithFacts} {inst : List CapInfo}
    {level : Int} {k : Nat} {cl : Clause} {e : Check.Eff} (hcl : h.clauses[k]? = some cl)
    (htl : Check.isTailLike cl.kind = true) (hwr : Check.writesResume cl.body = false)
    (he : facts.clauses[k]? = some (some e)) {l : Int}
    (hl : l ∈ (Check.preSiteEff inst level e).aborts.map (·.1)) (hlt : l < level) :
    ∃ ls, (cl.op, ls) ∈ Check.instEscapes h facts inst level ∧
      (l, (Check.preSiteEff inst level e).abortsWhy (· == l)) ∈ ls := by
  have hlk : k < h.clauses.length := (List.getElem?_eq_some_iff.mp hcl).1
  have hz : (cl, k) ∈ h.clauses.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]; simpa using hcl
  let v := ((Check.preSiteEff inst level e).aborts.filter (·.1 < level)).map fun (x : Int × Option Nat) =>
    (x.1, (Check.preSiteEff inst level e).abortsWhy (· == x.1))
  have hv : (l, (Check.preSiteEff inst level e).abortsWhy (· == l)) ∈ v := by
    obtain ⟨⟨l', s'⟩, hm, rfl⟩ := List.mem_map.mp hl
    exact List.mem_map.mpr ⟨(l', s'), List.mem_filter.mpr ⟨hm, by simpa using hlt⟩, rfl⟩
  refine ⟨v, ?_, hv⟩
  unfold Check.instEscapes
  refine List.mem_filterMap.mpr ⟨(cl, k), hz, ?_⟩
  simp only [htl, hwr, Bool.not_true, Bool.false_eq_true, if_false, he, Option.join_some]
  have hne : v.isEmpty = false := by
    cases hv' : v with
    | nil => rw [hv'] at hv; cases hv
    | cons _ _ => rfl
  simp only [v] at hne ⊢
  rw [hne]; rfl

/-! ## The escapes Δ_inst's inline clauses take at a site -/

/-- The fold of `siteEscapes` over a prefix keeps an edge's level. -/
theorem foldl_seStep_lv {e : Check.Eff} (xs : List (CapInfo × Nat)) (out : Check.Eff) {u : Int}
    (h : u ∈ out.aborts.map (·.1)) : u ∈ (xs.foldl (seStep e) out).aborts.map (·.1) :=
  foldl_seStep_levels xs out u h

/-- `siteEscapes` adds the escapes of Δ_inst capability `j`'s inline clause of op `o` when the
facts `e` abort through `j` by `o` (or for a cause naming no op of `j`) and the renamed effect
keeps the edge to `j`'s level. -/
theorem siteEscapes_chain {inst : List CapInfo} {e out : Check.Eff} {j : Nat} {ci : CapInfo}
    {o : String} {ls : List (Int × Check.Fact)} {t : Int} {fs : Check.Fact}
    (hci : inst[j]? = some ci) (hout : ci.level ∈ out.aborts.map (·.1))
    (hop : (∃ k, Cause.cap j (.kind o k) ∈ e.abortsWhy (· == (j : Int))) ∨
      Cause.fixed ∈ e.abortsWhy (· == (j : Int)))
    (hesc : (o, ls) ∈ ci.escapes) (ht : (t, fs) ∈ ls) :
    t ∈ (Check.siteEscapes inst e out).aborts.map (·.1) ∧
      ∀ c ∈ fs, c ∈ (Check.siteEscapes inst e out).abortsWhy (· == t) := by
  have hjn : j < inst.length := (List.getElem?_eq_some_iff.mp hci).1
  have hsplit : inst.zipIdx = inst.zipIdx.take j ++ (ci, j) :: inst.zipIdx.drop (j + 1) := by
    have hlen : j < inst.zipIdx.length := by simpa using hjn
    have hget : inst.zipIdx[j] = (ci, j) := by
      simp only [List.getElem_zipIdx]
      have := (List.getElem?_eq_some_iff.mp hci).2
      simp [this]
    have := List.take_append_drop j inst.zipIdx
    rw [List.drop_eq_getElem_cons hlen, hget] at this
    exact this.symm
  rw [siteEscapes_eq, hsplit, List.foldl_append, List.foldl_cons]
  -- the accumulated effect before step `j` keeps the edge to `j`'s level
  have hmidl : ci.level ∈ ((inst.zipIdx.take j).foldl (seStep e) out).aborts.map (·.1) :=
    foldl_seStep_lv _ out hout
  generalize (inst.zipIdx.take j).foldl (seStep e) out = mid at hmidl ⊢
  have hej : e.aborts.any (·.1 == (j : Int)) = true := by
    rcases hop with ⟨k, hk⟩ | hk <;> exact any_level (level_of_abortsWhy hk)
  have key : t ∈ (seStep e mid (ci, j)).aborts.map (·.1) ∧
      ∀ c ∈ fs, c ∈ (seStep e mid (ci, j)).abortsWhy (· == t) ∧
        Check.factAt (seStep e mid (ci, j)).whyA t ≠ [] := by
    unfold seStep
    simp only [hej, any_level hmidl, Bool.not_true, Bool.or_self, Bool.false_eq_true, if_false]
    split
    · exact ⟨escapeInto_level hesc rfl ht, fun c hc =>
        ⟨escapeInto_add hesc rfl ht hc, escapeInto_addF hesc rfl ht hc⟩⟩
    · rename_i hany
      have hpass : (some ((e.abortsWhy (· == (j : Int))).filterMap fun cause => match cause with
          | .cap j' (.kind op _) => if j' == j then some op else none
          | _ => none)).all (·.contains o) = true := by
        rcases hop with ⟨k, hk⟩ | hk
        · simp only [Option.all_some, List.contains_iff_mem]
          exact List.mem_filterMap.mpr ⟨_, hk, by simp⟩
        · exact absurd (List.any_eq_true.mpr ⟨.fixed, hk, rfl⟩) hany
      exact ⟨escapeInto_level hesc hpass ht, fun c hc =>
        ⟨escapeInto_add hesc hpass ht hc, escapeInto_addF hesc hpass ht hc⟩⟩
  refine ⟨foldl_seStep_lv _ _ key.1, fun c hc => ?_⟩
  obtain ⟨h1, h2⟩ := key.2 c hc
  exact (foldl_seStep_keep _ _ _ _ h2 h1).1

/-- An escape of Δ_inst capability `ci`'s clause of `o`, where the facts abort through it by `o`,
is an edge of the site's effect with its causes. -/
theorem siteEff_chain {w : Check.WithSite} {e : Check.Eff} {j : Nat} {ci : CapInfo}
    {sg : W2.Sig} {c0 : Cause} {o : String} {ls : List (Int × Check.Fact)} {t : Int}
    {fs : Check.Fact} (hci : w.inst[j]? = some ci) (hle : SigLe sg ci.sig)
    (hc0 : c0 ∈ e.abortsWhy (· == (j : Int))) (hh : HoldsOp sg j o c0)
    (hesc : (o, ls) ∈ ci.escapes) (ht : (t, fs) ∈ ls) :
    t ∈ (Check.siteEff w e).aborts.map (·.1) ∧
      ∀ c ∈ fs, c ∈ (Check.siteEff w e).abortsWhy (· == t) := by
  obtain ⟨c, hc, -⟩ := siteRen_holdsOp hci hle hc0 hh
  exact siteEscapes_chain hci (level_of_abortsWhy hc) (holdsOp_hop hc0 hh) hesc ht

/-- The same at weir's `before` site (`preSiteEff`): an escape of an instance's inline clause. -/
theorem preSiteEff_chain {inst : List CapInfo} {level : Int} {e : Check.Eff} {j : Nat}
    {ci : CapInfo} {sg : W2.Sig} {c0 : Cause} {o : String} {ls : List (Int × Check.Fact)}
    {t : Int} {fs : Check.Fact} (hci : inst[j]? = some ci) (hle : SigLe sg ci.sig)
    (hc0 : c0 ∈ e.abortsWhy (· == (j : Int))) (hh : HoldsOp sg j o c0)
    (hesc : (o, ls) ∈ ci.escapes) (ht : (t, fs) ∈ ls) :
    t ∈ (Check.preSiteEff inst level e).aborts.map (·.1) ∧
      ∀ c ∈ fs, c ∈ (Check.preSiteEff inst level e).abortsWhy (· == t) := by
  have hjn : j < inst.length := (List.getElem?_eq_some_iff.mp hci).1
  have hlev : (if (0 ≤ (j : Int) && (j : Int) < (inst.length : Int)) = true then
      (inst[(j : Int).toNat]?).map (·.level)
      else if ((j : Int) == (inst.length : Int)) = true then some level
      else if ((j : Int) == Check.OUTER) = true then some Check.OUTER else none) = some ci.level := by
    have : (0 ≤ (j : Int) && (j : Int) < (inst.length : Int)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [if_pos this, Int.toNat_natCast, hci]; rfl
  have hop := holdsOp_hop hc0 hh
  obtain ⟨ks, hks, hab, hc⟩ := hh
  unfold Check.preSiteEff
  dsimp only
  rcases hc with rfl | ⟨k, rfl, hkw⟩
  · exact siteEscapes_chain hci (level_of_abortsWhy (c := .fixed) (rename_why (level_of_abortsWhy hc0) (.inr rfl) hlev
      (uniq_mem.mpr (List.mem_flatMap.mpr ⟨.fixed, hc0, by simp⟩)))) hop hesc ht
  · obtain ⟨kw, hkw', hle'⟩ := hle.2.1 o ks hks
    obtain rfl := W2.kindLe_ab_eq hle' hab
    have hwide := wider_kind hkw' hab hkw
    refine siteEscapes_chain hci (level_of_abortsWhy (c := .cap ci.uid (.kind o k))
      (rename_why (level_of_abortsWhy hc0) (.inr rfl) hlev ?_)) hop hesc ht
    refine uniq_mem.mpr (List.mem_flatMap.mpr ⟨.cap j (.kind o k), hc0, ?_⟩)
    simp only [hci, hwide]
    simp [Check.CapInfo.cause]

/-! ## The levels an instance's escapes run to -/

/-- A renaming that replaces no edge to `OUTER` gives levels only by its level map. -/
theorem rename_levels {e : Check.Eff} {r : Check.Renaming} (hout : r.outer = none) {t : Int}
    (ht : t ∈ (e.rename r).aborts.map (·.1)) : ∃ l, r.level l = some t := by
  rw [(rename_aborts e r).1] at ht
  have key : ∀ (xs : List (Int × Option Nat)) (b : Check.Eff),
      (∀ u ∈ b.aborts.map (·.1), ∃ l, r.level l = some u) →
      ∀ u ∈ (xs.foldl (renStepA e r) b).aborts.map (·.1), ∃ l, r.level l = some u := by
    intro xs
    induction xs with
    | nil => intro b hb; exact hb
    | cons a xs ih =>
      intro b hb
      refine ih _ fun u hu => ?_
      unfold renStepA at hu
      split at hu
      · exact hb u hu
      · rcases (foldl_addAbort_levels _ _ _).mp hu with hu | hu
        · exact hb u hu
        · unfold renTargets at hu
          rw [hout] at hu
          split at hu
          · rename_i heq; cases heq
          · simp only [List.map_map, List.mem_map, Option.mem_toList, Function.comp_def] at hu
            obtain ⟨x, hx, rfl⟩ := hu
            exact ⟨_, hx⟩
  exact key _ _ (fun u hu => by simp at hu) t ht

/-- A level of `siteEscapes` is one of the effect it extends or an escape level of a Δ_inst
capability. -/
theorem foldl_seStep_levels_rev {e : Check.Eff} : ∀ (xs : List (CapInfo × Nat)) (out : Check.Eff) (u : Int),
    u ∈ (xs.foldl (seStep e) out).aborts.map (·.1) → u ∈ out.aborts.map (·.1) ∨
      ∃ x ∈ xs, ∃ o ls fs, (o, ls) ∈ x.1.escapes ∧ (u, fs) ∈ ls
  | [], _, _, h => .inl h
  | x :: xs, out, u, h => by
    simp only [List.foldl_cons] at h
    rcases foldl_seStep_levels_rev xs _ u h with h | ⟨y, hy, rest⟩
    · unfold seStep at h
      split at h
      · exact .inl h
      · dsimp only at h
        rcases escapeInto_levels.mp h with h | h
        · exact .inl h
        · obtain ⟨⟨t', fs⟩, hm, rfl⟩ := List.mem_map.mp h
          obtain ⟨op, ls, hm', -, ht⟩ := mem_escOf.mp hm
          exact .inr ⟨x, List.mem_cons_self, op, ls, fs, hm', ht⟩
    · exact .inr ⟨y, List.mem_cons_of_mem _ hy, rest⟩

/-- An escape level of a `with`'s instance is below the `with`: a Δ_inst capability's level, an
escape level of one, or `OUTER`. -/
theorem instEscapes_level {h : HandlerDecl} {facts : Check.WithFacts} {inst : List CapInfo}
    {level : Int} {o : String} {ls : List (Int × Check.Fact)} {t : Int} {fs : Check.Fact}
    (hm : (o, ls) ∈ Check.instEscapes h facts inst level) (ht : (t, fs) ∈ ls) :
    t < level ∧ ((∃ (j : Nat) (ci : CapInfo), inst[j]? = some ci ∧ t = ci.level) ∨ t = Check.OUTER ∨
      ∃ ci ∈ inst, ∃ o' ls' fs', (o', ls') ∈ ci.escapes ∧ (t, fs') ∈ ls') := by
  unfold Check.instEscapes at hm
  obtain ⟨⟨cl, k⟩, -, hx⟩ := List.mem_filterMap.mp hm
  dsimp only at hx
  split at hx
  · cases hx
  · split at hx
    · cases hx
    · rename_i e _
      split at hx
      · cases hx
      · simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨-, rfl⟩ := hx
        obtain ⟨⟨l, s⟩, hl, he⟩ := List.mem_map.mp ht
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he
        obtain ⟨hl, hlt⟩ := List.mem_filter.mp hl
        have hlt : l < level := by simpa using hlt
        refine ⟨hlt, ?_⟩
        have hlv : l ∈ (Check.preSiteEff inst level e).aborts.map (·.1) := List.mem_map.mpr ⟨_, hl, rfl⟩
        unfold Check.preSiteEff at hlv
        rw [siteEscapes_eq] at hlv
        rcases foldl_seStep_levels_rev _ _ _ hlv with h1 | ⟨x, hx, o', ls', fs', h2, h3⟩
        · obtain ⟨l0, hl0⟩ := rename_levels rfl h1
          dsimp only at hl0
          split at hl0
          · obtain ⟨ci, hci, rfl⟩ := Option.map_eq_some_iff.mp hl0
            exact .inl ⟨l0.toNat, ci, hci, rfl⟩
          · split at hl0
            · cases hl0; omega
            · split at hl0
              · cases hl0; exact .inr (.inl rfl)
              · cases hl0
        · have hx' := List.mem_zipIdx_iff_getElem?.mp hx
          exact .inr (.inr ⟨x.1, List.mem_of_getElem? hx', o', ls', fs', h2, h3⟩)

end KW.Refine
