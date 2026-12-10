/-
A certificate pair checks (`W2.certOk` of `certEntry`), from what the handler's body instance
establishes of its clauses and `finally` (`ClauseAt`, `fin_site`), its handler-signature check and
the facts it publishes (`exportFacts`): pure W₂ reasoning, decision 334.
-/
module

public import KW.Refine.SimWithSiteBase
public import KW.Refine.W2Tys
public import KW.Refine.EscWhy

@[expose] public section

namespace KW.Refine
open KW.Check (St CTy)

theorem with_kind_beq {l k : Kind} (h : (l == k) = true) : l = k := by
  cases l <;> cases k <;> first | rfl | (exact absurd h (by intro h'; cases h'))

/-- A checker type `same` as a W₄ type is that type (an unbranded owner admits a branded one,
so not of every W₂ type). -/
theorem with_same_of : ∀ (a : Ty) (w : CTy), W4.tyW4 a = true → w.same (CTy.of a) = true →
    w = CTy.of a
  | .unit, w, _, h | .int, w, _, h | .bool, w, _, h | .str, w, _, h => by
    cases w <;> first | rfl | (exact absurd h (by intro h'; cases h'))
  | .struct n, w, _, h => by
    cases w <;> first | (exact absurd h (by intro h'; cases h')) | skip
    rename_i m
    change (m == n) = true at h
    simp at h; rw [h]; rfl
  | .ref a, w, ha, h => by
    cases w <;> first | (exact absurd h (by intro h'; cases h')) | skip
    rename_i u
    change u.same (CTy.of a) = true at h
    rw [with_same_of a u ha h]; rfl
  | .enum n, w, _, h => by
    cases w <;> first | (exact absurd h (by intro h'; cases h')) | skip
    rename_i m
    change (m == n) = true at h
    simp at h; rw [h]; rfl
  | .never, _, ha, _ | .refMut _, _, ha, _ | .cont _ _, _, ha, _ | .queue _ _, _, ha, _
  | .param _, _, ha, _ | .box _, _, ha, _ | .owner _, _, ha, _ | .rref _ _, _, ha, _
  | .rbox _ _, _, ha, _ => by simp [W4.tyW4, W2.tyW2] at ha

/-- The renaming by which a handler's body instance publishes its facts (`exportFacts`). -/
def exportRen (uids : List Nat) (own : Nat) : Check.Renaming :=
  let n := uids.length
  let idx (u : Nat) : Option Nat := if u == own then some n else uids.idxOf? u
  let fact (g : Check.Fact) : Check.Fact := Check.uniq (g.map fun c => match c with
    | .cap u x => match idx u with
      | some i => .cap i x
      | none => .fixed
    | c => c)
  { level := some, uid := idx, reach := none, fact, loans := true, outer := none }

theorem exportFacts_esc (f : Check.WithFacts) (uids : List Nat) (own : Nat) :
    (Check.exportFacts f uids own).esc = (f.esc.rename (exportRen uids own)).canon := rfl

theorem exportFacts_fin (f : Check.WithFacts) (uids : List Nat) (own : Nat) :
    (Check.exportFacts f uids own).fin = f.fin.map (·.rename (exportRen uids own) |>.canon) := rfl

theorem exportFacts_clauses (f : Check.WithFacts) (uids : List Nat) (own : Nat) :
    (Check.exportFacts f uids own).clauses =
      f.clauses.map (·.map (·.rename (exportRen uids own) |>.canon)) := rfl

/-- The causes `addAbort` records at a level: those there before, or the ones it adds there. -/
theorem foldl_addAbort_fact {s : Option Nat} : ∀ (ts : List (Int × Check.Fact)) (o : Check.Eff)
    (u : Int) (c : Check.Cause),
    c ∈ Check.factAt (ts.foldl (fun b x => b.addAbort x.1 x.2 s) o).whyA u →
      c ∈ Check.factAt o.whyA u ∨ ∃ g, (u, g) ∈ ts ∧ c ∈ g
  | [], _, _, _, h => .inl h
  | (t', g') :: ts, o, u, c, h => by
    simp only [List.foldl_cons] at h
    rcases foldl_addAbort_fact ts _ u c h with h | ⟨g, hg, hc⟩
    · rw [addAbort_factAt] at h
      split at h
      · rename_i hu
        subst hu
        rw [uniq_mem, List.mem_append] at h
        rcases h with h | h
        · split at h
          · exact .inl h
          · cases h
        · exact .inr ⟨g', List.mem_cons_self, h⟩
      · exact .inl h
    · exact .inr ⟨g, List.mem_cons_of_mem _ hg, hc⟩

/-- A cause of a renamed edge (no edge to `OUTER` replaced) is the renaming of a cause of an edge
the renaming maps there. -/
theorem rename_why_rev {e : Check.Eff} {r : Check.Renaming} (hout : r.outer = none) {t : Int}
    {c : Check.Cause} (hc : c ∈ (e.rename r).abortsWhy (· == t)) :
    ∃ l, l ∈ e.aborts.map (·.1) ∧ r.level l = some t ∧ c ∈ r.fact (e.abortsWhy (· == l)) := by
  have hw := rename_wf e r
  rw [mem_abortsWhy'] at hc
  obtain ⟨hl, hc⟩ := hc
  rw [held_of_ne (hw t hl), (rename_aborts e r).2] at hc
  have key : ∀ (xs : List (Int × Option Nat)) (b : Check.Eff), (∀ x ∈ xs, x ∈ e.aborts) →
      c ∈ Check.factAt (xs.foldl (renStepA e r) b).whyA t → c ∈ Check.factAt b.whyA t ∨
        ∃ l, l ∈ e.aborts.map (·.1) ∧ r.level l = some t ∧ c ∈ r.fact (e.abortsWhy (· == l)) := by
    intro xs
    induction xs with
    | nil => intro b _ h; exact .inl h
    | cons a xs ih =>
      intro b hsub h
      rcases ih _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) h with h | h
      · unfold renStepA at h
        split at h
        · exact .inl h
        · rcases foldl_addAbort_fact _ _ _ _ h with h | ⟨g, hg, hcg⟩
          · exact .inl h
          · right
            unfold renTargets at hg
            rw [hout] at hg
            split at hg
            · rename_i heq; cases heq
            · simp only [List.mem_map, Option.mem_toList, Prod.mk.injEq] at hg
              obtain ⟨x, hx, rfl, rfl⟩ := hg
              exact ⟨a.1, List.mem_map.mpr ⟨a, hsub a List.mem_cons_self, rfl⟩, hx, hcg⟩
      · exact .inr h
  rcases key _ _ (fun x hx => hx) hc with h | h
  · simp [Check.factAt] at h
  · exact h

theorem exportRen_fact_mono {uids : List Nat} {own : Nat} {f g : Check.Fact} {c : Check.Cause}
    (hfg : ∀ x ∈ f, x ∈ g) (hc : c ∈ (exportRen uids own).fact f) : c ∈ (exportRen uids own).fact g := by
  simp only [exportRen] at hc ⊢
  rw [uniq_mem] at hc ⊢
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  exact List.mem_map.mpr ⟨x, hfg x hx, rfl⟩

/-- Publishing keeps the order of effects (`EffLe`). -/
theorem export_effLe {e a : Check.Eff} {uids : List Nat} {own : Nat} (h : EffLe e a) :
    ∀ t c, c ∈ (e.rename (exportRen uids own)).abortsWhy (· == t) →
      c ∈ (a.rename (exportRen uids own)).abortsWhy (· == t) := by
  intro t c hc
  obtain ⟨l, hl, hlt, hcf⟩ := rename_why_rev rfl hc
  exact rename_why (h.level hl) (.inr rfl) hlt (exportRen_fact_mono (fun x hx => h l x hx) hcf)

/-- Sorting the facts (`Eff.canon`) keeps each level's fact the same set. -/
theorem factAt_canon (w : List (Int × Check.Fact)) (l : Int) :
    Check.factAt (w.map fun (l, f) => (l, Check.canonFact f)) l = Check.canonFact (Check.factAt w l) := by
  induction w with
  | nil => simp [Check.factAt, Check.canonFact]
  | cons a w ih =>
    obtain ⟨k, f⟩ := a
    simp only [Check.factAt, List.map_cons, List.lookup_cons] at ih ⊢
    split
    · rfl
    · exact ih

theorem mem_held_canon {f : Check.Fact} {c : Check.Cause} :
    c ∈ Check.held (Check.canonFact f) ↔ c ∈ Check.held f := by
  unfold Check.held Check.canonFact
  cases f with
  | nil => simp
  | cons x xs =>
    have hne : (List.mergeSort (x :: xs) fun a b => decide (a.rank ≤ b.rank)).isEmpty = false := by
      cases e : List.mergeSort (x :: xs) fun a b => decide (a.rank ≤ b.rank) with
      | nil =>
        have : x ∈ List.mergeSort (x :: xs) fun a b => decide (a.rank ≤ b.rank) :=
          (List.mem_mergeSort).mpr List.mem_cons_self
        rw [e] at this; cases this
      | cons _ _ => rfl
    simp only [hne, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.mem_mergeSort]

/-- Sorting the facts (`Eff.canon`) keeps the causes of each edge. -/
theorem mem_abortsWhy_canon {e : Check.Eff} {p : Int → Bool} {c : Check.Cause} :
    c ∈ e.canon.abortsWhy p ↔ c ∈ e.abortsWhy p := by
  unfold Check.Eff.abortsWhy
  rw [uniq_mem, uniq_mem]
  simp only [List.mem_flatMap]
  show (∃ a ∈ e.aborts.filter (p ·.1),
      c ∈ Check.held (Check.factAt (e.whyA.map fun (l, f) => (l, Check.canonFact f)) a.1)) ↔ _
  simp only [factAt_canon, mem_held_canon]

/-- Sorting the facts (`Eff.canon`) keeps the causes of each S edge. -/
theorem mem_suspWhy_canon {e : Check.Eff} {p : Int → Bool} {c : Check.Cause} :
    c ∈ e.canon.suspWhy p ↔ c ∈ e.suspWhy p := by
  unfold Check.Eff.suspWhy
  rw [uniq_mem, uniq_mem]
  simp only [List.mem_flatMap]
  show (∃ a ∈ e.susp.filter (p ·.1),
      c ∈ Check.held (Check.factAt (e.whyS.map fun (l, f) => (l, Check.canonFact f)) a.1)) ↔ _
  simp only [factAt_canon, mem_held_canon]

theorem cert_idxOf {uids : List Nat} (hnd : uids.Nodup) {j u : Nat} (hj : uids[j]? = some u) :
    uids.idxOf? u = some j := by
  induction uids generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj; simp [List.idxOf?, List.findIdx?_cons]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      have hne : a ≠ u := fun e => hnd.1 (e ▸ List.mem_of_getElem? hj)
      have := ih hnd.2 hj
      simp only [List.idxOf?, List.findIdx?_cons, beq_iff_eq, hne, ite_false] at this ⊢
      rw [this]; rfl

/-- A cause of a Δ_inst edge of the body instance that holds at `sigs[j]` is, once published, a
cause of the facts' edge to level `j` that holds at index `j` (`HoldsIdx`). -/
theorem export_holds {e : Check.Eff} {uids : List Nat} {own : Nat} (hnd : uids.Nodup)
    (hown : own ∉ uids) {j u : Nat} (hj : uids[j]? = some u) {sigs : List W2.Sig} {sg : W2.Sig}
    (hsg : sigs[j]? = some sg) {c : Check.Cause} (hc : c ∈ e.abortsWhy (· == (j : Int)))
    (hh : Holds sg u c) :
    ∃ c' ∈ (e.rename (exportRen uids own)).abortsWhy (· == (j : Int)), HoldsIdx sigs j c' = true := by
  have hidx : (if u == own then some uids.length else uids.idxOf? u) = some j := by
    have hne : (u == own) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun e => hown (e ▸ List.mem_of_getElem? hj)
    rw [hne]; exact cert_idxOf hnd hj
  rcases hh with ⟨rfl, hab⟩ | ⟨op, k, ks, rfl, hks, hab, hkw⟩
  · refine ⟨.fixed, rename_why (level_of_abortsWhy hc) (.inr rfl) rfl ?_, by simp [HoldsIdx, hsg, hab]⟩
    exact uniq_mem.mpr (List.mem_map.mpr ⟨_, hc, rfl⟩)
  · refine ⟨.cap j (.kind op k), rename_why (level_of_abortsWhy hc) (.inr rfl) rfl ?_, ?_⟩
    · show _ ∈ Check.uniq _
      refine uniq_mem.mpr (List.mem_map.mpr ⟨_, hc, ?_⟩)
      simp only []
      rw [hidx]
    · simp [HoldsIdx, hsg, hks, hab, hkw]

/-- Sorting the facts (`Eff.canon`) keeps the per-op escapes. -/
theorem mem_escOpsOf_canon {e : Check.Eff} {sigs : List W2.Sig} {j : Nat} {o : String} :
    o ∈ escOpsOf e.canon sigs j ↔ o ∈ escOpsOf e sigs j := by
  simp only [escOpsOf, List.mem_flatMap, mem_abortsWhy_canon]

/-- A cause of a Δ_inst edge of the body instance that holds by op `o` at `sigs[j]` makes `o`,
once published, an op by which the facts abort through index `j` (`escOpsOf`). -/
theorem export_holdsOp {e : Check.Eff} {uids : List Nat} {own : Nat} (hnd : uids.Nodup)
    (hown : own ∉ uids) {j u : Nat} (hj : uids[j]? = some u) {sigs : List W2.Sig} {sg : W2.Sig}
    (hsg : sigs[j]? = some sg) {c : Check.Cause} (hc : c ∈ e.abortsWhy (· == (j : Int)))
    {o : String} (hh : HoldsOp sg u o c) :
    o ∈ escOpsOf (e.rename (exportRen uids own)) sigs j := by
  have hidx : (if u == own then some uids.length else uids.idxOf? u) = some j := by
    have hne : (u == own) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun e => hown (e ▸ List.mem_of_getElem? hj)
    rw [hne]; exact cert_idxOf hnd hj
  obtain ⟨ks, hks, hab, hc'⟩ := hh
  unfold escOpsOf
  rcases hc' with rfl | ⟨k, rfl, hkw⟩
  · refine List.mem_flatMap.mpr ⟨.fixed, rename_why (level_of_abortsWhy hc) (.inr rfl) rfl ?_, ?_⟩
    · exact uniq_mem.mpr (List.mem_map.mpr ⟨_, hc, rfl⟩)
    · have hsab : sg.ab = true := List.any_eq_true.mpr ⟨(o, ks), W2.lookup_mem hks, hab⟩
      simp only [HoldsIdx, hsg, Option.any_some, hsab, ite_true, Option.map_some, Option.getD_some,
        List.mem_filter, List.mem_map, hks, Option.any_some]
      exact ⟨⟨(o, ks), W2.lookup_mem hks, rfl⟩, hab⟩
  · refine List.mem_flatMap.mpr ⟨.cap j (.kind o k), rename_why (level_of_abortsWhy hc) (.inr rfl) rfl ?_, ?_⟩
    · show _ ∈ Check.uniq _
      refine uniq_mem.mpr (List.mem_map.mpr ⟨_, hc, ?_⟩)
      simp only []
      rw [hidx]
    · simp [HoldsIdx, hsg, hks, hab, hkw]

/-- An op by which clause `k`'s published effect aborts through index `j` is one the pair lets
that clause's op abort by through `j`. -/
theorem mem_escOps_certEntry {h : HandlerDecl} {sigs : List W2.Sig} {hi : Check.HandlerIface}
    {k : Nat} {cl : Clause} {E : Check.Eff} {j : Nat} {o : String}
    (hcl : h.clauses[k]? = some cl) (hE : hi.facts.clauses[k]? = some (some E))
    (hj : j < h.caps.length) (ho : o ∈ escOpsOf E sigs j) :
    o ∈ W2.escOps (certEntry h sigs hi).escs [cl.op] j := by
  unfold W2.escOps
  refine List.mem_filterMap.mpr ⟨(cl.op, j, o), ?_, by simp⟩
  simp only [certEntry, List.mem_flatMap, List.mem_map]
  refine ⟨(cl, k), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hcl), (j, o), ?_, rfl⟩
  simp only [hE, Option.join_some, Option.getD_some, escsOf, List.mem_flatMap, List.mem_map,
    List.mem_range]
  exact ⟨j, hj, o, ho, rfl⟩

/-- An op by which `finally`'s published effect aborts through index `j` is one `finOps` lists. -/
theorem mem_finOps_escsOf {E : Check.Eff} {n : Nat} {sigs : List W2.Sig} {j : Nat} {o : String}
    (hj : j < n) (ho : o ∈ escOpsOf E sigs j) : o ∈ W2.finOps (escsOf E n sigs) j := by
  unfold W2.finOps
  refine List.mem_filterMap.mpr ⟨(j, o), ?_, by simp⟩
  simp only [escsOf, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨j, hj, o, ho, rfl⟩

theorem cert_gle_noSelfS : ∀ {Γ Δ : W2.Ctx}, Soundness.Ctx.GLe p Γ Δ →
    (∀ y ∈ Δ, ∀ hn fs, y.2 ≠ .selfS hn fs) → ∀ x ∈ Γ, ∀ hn fs, x.2 ≠ .selfS hn fs
  | [], [], _, _ => fun _ h => nomatch h
  | (x, a) :: Γ, (y, b) :: Δ, ⟨_, hab, hg⟩, hd => by
    intro z hz hn fs hzs
    rcases List.mem_cons.mp hz with rfl | hz
    · simp only at hzs; subst hzs
      cases b <;> simp only [Soundness.Entry.GLe] at hab
      rename_i g b'
      exact hd _ List.mem_cons_self g b' rfl
    · exact cert_gle_noSelfS hg (fun y' hy' => hd y' (List.mem_cons_of_mem _ hy')) z hz hn fs hzs
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

/-- `finally`'s context of a handler without fields has no `self` with fields (decision 2483: its
own capability and Δ_inst's may be instances). -/
theorem cert_finCtx_noSelfS (p : Program) (C : W2.Cert) (h : HandlerDecl) (sigs : List W2.Sig)
    (hf : h.fields = []) : ∀ y ∈ W2.finCtxW p C h sigs, ∀ hn fs, y.2 ≠ .selfS hn fs := by
  intro y hy hn fs hys
  simp only [W2.finCtxW, W2.selfE, hf, List.isEmpty_nil, ite_true, List.mem_append, List.mem_cons,
    Option.mem_toList, Option.map_eq_some_iff] at hy
  rcases hy with ⟨c, -, rfl⟩ | rfl | hy
  · revert hys; dsimp only; split <;> intro hys <;> cases hys
  · cases hys
  · unfold W2.capsCtxW at hy
    split at hy
    · simp only [List.mem_reverse, List.mem_map] at hy
      obtain ⟨_, -, rfl⟩ := hy; cases hys
    · simp only [W2.capsCtx, List.mem_map, List.mem_reverse] at hy
      obtain ⟨_, -, rfl⟩ := hy; cases hys

/-- A pair the certificate finds has no loan pairs and no modes: every pair is `certEntry`'s
(decision 2483). -/
theorem CertOK.pairLM {p : Program} {C : W2.Cert} {K : List (Check.Inst × Check.Summary)}
    (hc : CertOK p C K) (hn : String) (sigs : List W2.Sig) :
    ((W2.findCert C hn sigs).map (·.loans)).getD [] = [] ∧
      ((W2.findCert C hn sigs).map (·.modes)).getD [] = [] := by
  cases hf : W2.findCert C hn sigs with
  | none => exact ⟨rfl, rfl⟩
  | some ce =>
    obtain ⟨-, h, -, sm, hi, -, -, he⟩ := hc.pairs ce (List.mem_of_find?_eq_some hf)
    rw [he]; exact ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000 in
mutual
/-- S1a code never cancels. -/
theorem cancels_of_codeS1 : ∀ e : Expr, codeS1 e = true → W2.cancels e = false
  | .let_ _ _ _ _ b, h => by
    simp only [codeS1, Bool.and_eq_true] at h; simp only [W2.cancels]; exact cancels_of_codeS1 b h.1.2
  | .seq _ _ b, h => by
    simp only [codeS1, Bool.and_eq_true] at h; simp only [W2.cancels]; exact cancels_of_codeS1 b h.1.2
  | .if_ _ _ t e, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    simp only [W2.cancels, cancels_of_codeS1 t h.1.1.2, cancels_of_codeS1 e h.1.2, Bool.or_self]
  | .match_ _ none _ _ bodies, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    simp only [W2.cancels]; exact cancelsAny_of_codesS1 bodies h.1.2
  | .match_ _ (some _) _ _ bodies, h => by
    obtain ⟨-, -, -, -, -, -, hbs, -⟩ := codeS1_matchSome h
    simp only [W2.cancels]; exact cancelsAny_of_codesS1 bodies hbs
  | .cancel .., h => by simp [codeS1] at h
  | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .read .., _ | .bin .., _
  | .structLit .., _ | .destroy .., _ | .destroyCaps .., _ | .discard .., _ | .forget .., _
  | .borrow .., _ | .assign .., _ | .call .., _ | .perform .., _ | .with_ .., _ | .variant .., _
  | .onAbort .., _ | .abort .., _ | .resume .., _ | .coin _, _ | .event .., _ | .queue _, _
  | .push .., _ | .pop .., _ | .dropEmpty .., _ => rfl
theorem cancelsAny_of_codesS1 : ∀ es : List Expr, codesS1 es = true → W2.cancelsAny es = false
  | [], _ => rfl
  | e :: es, h => by
    simp only [codesS1, Bool.and_eq_true] at h
    simp only [W2.cancelsAny, cancels_of_codeS1 e h.1, cancelsAny_of_codesS1 es h.2, Bool.or_self]
end

/-- A certificate pair checks: the handler's body instance checked its clauses and `finally` under
Δ_inst's bounds, which `sigs` narrow (`ClauseAt` of each clause's own effect, `fin_site`), and
published their effects (`exportFacts`); the pair's per-op escapes are those whose causes hold at
`sigs` (decision 2483: the pair has no loan pairs or modes, `hLM`). -/
theorem cert_ok {p : Program} {C : W2.Cert} {h : HandlerDecl} {sigs : List W2.Sig}
    {inst : List Check.CapInfo} {withTy : CTy} {hi : Check.HandlerIface}
    {own : Nat} {F : Check.WithFacts}
    (hw : DeclW3 p) (hC : CertTys C) (hfR : FragW4R p) (hB : C.borrows = [])
    (hh : findHandler p h.name = some h)
    (hres : ((W2.findCert C h.name sigs).map (·.results)).getD [] = certResults h)
    (hLM : ((W2.findCert C h.name sigs).map (·.loans)).getD [] = [] ∧
      ((W2.findCert C h.name sigs).map (·.modes)).getD [] = [])
    (hlen : sigs.length = h.caps.length) (hilen : inst.length = h.caps.length)
    (hops : ∀ od ∈ W2.effOps p h.effect, (h.clauses.find? (·.op == od.name)).isSome = true)
    (hkind : ∀ cl ∈ h.clauses, ∀ od, W2.findOp p h.effect cl.op = some od → W2.kindLe od.kind cl.kind = true)
    (hcl : ∀ (k : Nat) cl, h.clauses[k]? = some cl →
      ∃ e, F.clauses[k]? = some (some e) ∧ ClauseAt p C h sigs inst withTy e cl)
    (hfin : ∀ fb, h.finBody = some fb → ∃ fe, F.fin = some fe ∧ ∃ o,
      W2.chk p C (W2.finCtxW p C h sigs) fb = some o ∧ (o.ty = .never ∨ W2.md p o.ty = false) ∧
      ∀ a ∈ o.arr, a.cap ≠ "self" ∧ a.val = .never ∧ h.finallyCap ≠ some a.cap ∧
        (∃ (j : Nat) (x : CapParam), h.caps[j]? = some x ∧ x.name = a.cap) ∧
        ∀ (j : Nat) (x : CapParam), h.caps[j]? = some x → x.name = a.cap →
          ∃ ci sg, inst[j]? = some ci ∧ sigs[j]? = some sg ∧
            ∃ O, (∀ op ∈ a.ops, op ∈ O) ∧ CauseOps fe ci sg O)
    (hlev : ∀ (j : Nat) ci, inst[j]? = some ci → ci.level = j)
    (huid : (inst.map (·.uid)).Nodup) (hown : own ∉ inst.map (·.uid))
    (hfacts : hi.facts = Check.exportFacts F (inst.map (·.uid)) own)
    (hfix : ∀ t, hi.answer = .fixed t → withTy = t)
    (hopen : ∀ k, hi.answer = .open_ k → ∃ k', withTy = .answer k') :
    W2.certOk p C (certEntry h sigs hi) = true := by
  have hhm : h ∈ p.handlers := List.mem_of_find?_eq_some hh
  -- a `raise` clause's context finds no borrow at a name its body names free (`ClauseAt`, read
  -- off weir's quiet run, decision 1722): its values are W₄ types and borrow nothing
  have htys : ∀ cl ∈ h.clauses, cl.kind = .raise → ∀ o,
      W2.chk p C (clauseCtxR p h sigs cl) cl.body = some o → TyOut o := fun cl hcl' hkr o ho => by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hcl'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hrn⟩ := hcl k cl hk
    exact chk_tys hw hC hfR hB cl.body ((hw.clauseBody h hhm cl hcl').1 (by rw [hkr]; rfl))
      (clauseB_bfree (hw.clauseFree h hhm cl hcl' (by rw [hkr]; rfl)) (.inr hkr))
      (hw.raiseBody h hhm cl hcl' hkr)
      clauseCtxR_instIn
      (NoRefs.of_ctx (ctxTyOk_clauseCtxR (hw.clauseSig h hhm cl hcl') (by rw [hkr]; rfl) sigs)
        (hrn hkr)) ho
  -- a value that reaches the `with` has the pair's `with` type
  have hwty : ∀ v : Ty, W4.retW4 v = true → v ≠ .never → withTy.same (CTy.of v) = true →
      v = (certEntry h sigs hi).wty := by
    intro v hv hn hs
    have hv' := tyW4_of_retW4 hv hn
    have hw := with_same_of v withTy hv' hs
    cases hans : hi.answer with
    | fixed t =>
      rw [hfix t hans] at hw
      simp only [certEntry, hans]
      rw [hw, tyOfCTy_eq hv']
    | open_ k =>
      obtain ⟨k', hk'⟩ := hopen k hans
      rw [hk'] at hw
      cases v <;> simp [CTy.of] at hw
  -- an edge of an effect through Δ_inst capability `j` by op `o` makes `o`, once published, an
  -- op the effect aborts by through `j`
  have hescJ : ∀ (j : Nat) (ci : Check.CapInfo) (sg : W2.Sig) (e : Check.Eff) (O : List String),
      inst[j]? = some ci → sigs[j]? = some sg → CauseOps e ci sg O →
      j < h.caps.length ∧ ∀ o ∈ O, o ∈ escOpsOf ((e.rename (exportRen (inst.map (·.uid)) own)).canon) sigs j := by
    intro j ci sg e O hci hsg hc
    refine ⟨by rw [← hilen]; exact (List.getElem?_eq_some_iff.mp hci).1, fun o ho => ?_⟩
    obtain ⟨c, hc', hh⟩ := hc.2 o ho
    rw [hlev j ci hci] at hc'
    have hj : (inst.map (·.uid))[j]? = some ci.uid := by simp [hci]
    rw [mem_escOpsOf_canon]
    exact export_holdsOp huid hown hj hsg hc' hh
  have hE : ∀ (k : Nat) cl, h.clauses[k]? = some cl → ∀ o,
      W2.chk p C (clauseCtxR p h sigs cl) cl.body = some o →
      ∀ r ∈ o.arr, r.cap ≠ "self" →
        W2.capEsc h (W2.escOps (certEntry h sigs hi).escs [cl.op]) r.cap r.ops = true := by
    intro k cl hk o ho r hr hs
    obtain ⟨e, hek, od, o', -, -, hchk, -, hnself, -⟩ := hcl k cl hk
    rw [ho] at hchk; cases hchk
    obtain ⟨-, hj⟩ := hnself r hr hs
    have hE' : hi.facts.clauses[k]? =
        some (some ((e.rename (exportRen (inst.map (·.uid)) own)).canon)) := by
      rw [hfacts, exportFacts_clauses, List.getElem?_map, hek]; rfl
    unfold W2.capEsc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true]
    refine ⟨hs, fun j hjn => ?_⟩
    cases hx : h.caps[j]? with
    | none => simp
    | some x =>
      by_cases hxn : x.name = r.cap
      · right
        obtain ⟨ci, sg, hci, hsg, hc⟩ := hj j x hx hxn
        obtain ⟨hjl, hops'⟩ := hescJ j ci sg e r.ops hci hsg hc
        intro o ho
        simp only [List.contains_iff_mem]
        exact mem_escOps_certEntry hk hE' hjl (hops' o ho)
      · left; simp [hxn]
  unfold W2.certOk
  rw [show (certEntry h sigs hi).handler = h.name from rfl, hh,
    show (certEntry h sigs hi).sigs = sigs from rfl]
  simp only [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · -- `handlerOk`
    unfold W2.handlerOk
    have hfirst : (W2.stateful p && decide ((h.fields.map (·.name)).Nodup) ||
        !h.shared && h.fields.isEmpty) = true := by
      by_cases hfe : h.fields = []
      · rw [hfe]
        cases hsh : h.shared
        · simp
        · have : W2.stateful p = true := by
            unfold W2.stateful; rw [List.any_eq_true]; exact ⟨h, hhm, by simp [hsh]⟩
          simp [this]
      · have hst : W2.stateful p = true := by
          unfold W2.stateful; rw [List.any_eq_true]; exact ⟨h, hhm, by simp [hfe]⟩
        simp [hst, hw.fieldsNd h hhm]
    rw [hfirst]
    simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    refine ⟨⟨hlen, hops⟩, fun cl hcl' => ?_⟩
    obtain ⟨k, hki⟩ := List.mem_iff_getElem?.mp hcl'
    obtain ⟨_e, -, od, o, hod, hpar, hchk, hself, hnself, htt, hterm, htf, hraise, hsusp, -⟩ :=
      hcl k cl hki
    unfold W2.clauseOk
    rw [clauseCtxW_eq hLM.1 hLM.2, hod, hchk]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    -- a clause that does not suspend has a W₂ body, which cannot `cancel`
    have hnc : W2.kindS cl.kind = false → W2.cancels cl.body = false := fun hkS =>
      cancels_of_codeS1 _ ((hw.clauseBody h hhm cl hcl').1 hkS)
    have hcan : (!W2.cancels cl.body || decide ((certEntry h sigs hi).wty = .unit)) = true := by
      cases hc : W2.cancels cl.body
      · rfl
      · cases hkS : W2.kindS cl.kind
        · rw [hnc hkS] at hc; cases hc
        · have := hwty .unit rfl (fun e => by cases e) ((hsusp hkS).2 hc)
          simp [← this]
    refine ⟨⟨⟨hkind cl hcl' od hod, hpar⟩, hcan⟩, ?_, ?_⟩
    rotate_left
    · -- a value borrows only the perform site's frame (`ClauseAt`, weir's quiet `handedValue`),
      -- and only a `tail`/`fallible` clause's, whose op's results the pair says `frame`
      have hos : ∀ n ∈ W2.tyOs o.ty o.os, n = .frame ∧ cl.kind ≠ .raise := by
        intro n hn
        have hr : W2.isRefTy o.ty = true := by
          unfold W2.tyOs at hn; split at hn
          · assumption
          · cases hn
        cases hk : cl.kind with
        | raise => rw [(htys cl hcl' hk o hchk).2.1] at hn; cases hn
        | terminal => rw [hterm hk] at hr; cases hr
        | linear | once => rw [(hsusp (by rw [hk]; rfl)).1] at hr; cases hr
        | tail | fallible =>
          refine ⟨?_, by decide⟩
          rcases htf (by simp [hk]) with h | ⟨-, -, -, hf⟩
          · rw [h] at hr; cases hr
          · exact hf n hn
      simp only [W2.clauseOsOk, hres, certResults_lookup hcl', Option.getD_some, List.all_eq_true]
      intro n hn
      obtain ⟨rfl, hk⟩ := hos n (reachF_imm _ _ (fun n hn => by rw [(hos n hn).1]; trivial) n hn)
      simp [hk]
    cases hk : cl.kind with
    | tail =>
      simp only [W2.clauseOutOk, Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨htt (.inl hk), (htf (.inl hk)).imp id fun h => ⟨h.1, h.2.1⟩⟩
    | terminal =>
      simp only [W2.clauseOutOk, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq]
      exact ⟨htt (.inr hk), hterm hk⟩
    | fallible =>
      simp only [W2.clauseOutOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨fun r hr => ?_, (htf (.inr hk)).imp id fun h => ⟨h.1, h.2.1⟩⟩
      unfold W2.clauseArrOk
      by_cases hs : r.cap = "self"
      · rcases (hself r hr hs).2 with hv | hv
        · simp [hs, hv]
        · by_cases hn : r.val = .never
          · simp [hs, hn]
          · simp [hs, hwty r.val (by simp [W4.retW4, hv.2]) hn hv.1]
      · simp [(hnself r hr hs).1, hE k cl hki o hchk r hr hs]
    | raise =>
      obtain ⟨hoty, -, -⟩ := htys cl hcl' hk o hchk
      simp only [W2.clauseOutOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨fun r hr => ?_, ?_⟩
      · unfold W2.clauseArrOk
        by_cases hs : r.cap = "self"
        · exact absurd ((hself r hr hs).1) (by rw [hk]; decide)
        · simp [(hnself r hr hs).1, hE k cl hki o hchk r hr hs]
      · rcases hraise hk with e | ⟨hs, hmd⟩
        · exact .inl e
        · by_cases hn : o.ty = .never
          · exact .inl hn
          · exact .inr ⟨hwty o.ty hoty hn hs, hmd⟩
    | linear | once =>
      obtain ⟨hty, -⟩ := hsusp (by rw [hk]; rfl)
      simp only [W2.clauseOutOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun r hr => ?_, hty⟩
      unfold W2.clauseArrOk
      by_cases hs : r.cap = "self"
      · exact absurd ((hself r hr hs).1) (by rw [hk]; decide)
      · simp [(hnself r hr hs).1, hE k cl hki o hchk r hr hs]
  · -- `finally`
    split
    · simp only [List.all_eq_true, Bool.not_eq_true']
      exact fun q hq => hw.fieldsMd h hhm q hq
    · rename_i fb hfb
      obtain ⟨fe, hfe, o, hchk, hty, harr⟩ := hfin fb hfb
      have hfinE : (certEntry h sigs hi).finEscs =
          escsOf (fe.rename (exportRen (inst.map (·.uid)) own)).canon h.caps.length sigs := by
        simp [certEntry, hfacts, exportFacts_fin, hfe]
      have hfinA : (certEntry h sigs hi).finAb =
          !(escsOf (fe.rename (exportRen (inst.map (·.uid)) own)).canon h.caps.length sigs).isEmpty := by
        simp [certEntry, hfacts, exportFacts_fin, hfe]
      have hj : ∀ a ∈ o.arr, ∀ (j : Nat) (x : CapParam), h.caps[j]? = some x → x.name = a.cap →
          j < h.caps.length ∧ (∃ op, op ∈ escOpsOf (fe.rename (exportRen (inst.map (·.uid)) own)).canon sigs j) ∧
            ∀ op ∈ a.ops, op ∈ escOpsOf (fe.rename (exportRen (inst.map (·.uid)) own)).canon sigs j := by
        intro a ha j x hx hxn
        obtain ⟨ci, sg, hci, hsg, O, hO, hc⟩ := (harr a ha).2.2.2.2 j x hx hxn
        obtain ⟨hjl, hops''⟩ := hescJ j ci sg fe O hci hsg hc
        obtain ⟨op, hop⟩ := List.exists_mem_of_ne_nil _ hc.1
        exact ⟨hjl, ⟨op, hops'' op hop⟩, fun op hop => hops'' op (hO op hop)⟩
      rw [hchk]
      simp only [Bool.and_eq_true, List.all_eq_true]
      refine ⟨⟨⟨?_, ?_⟩, fun r hr => ?_⟩, ?_⟩
      rotate_right
      · simp
        right
        intro a b hab
        cases b <;> try rfl
        rename_i hn own
        cases own
        · rfl
        · exact selfOwes_false hw.fieldsMd _ _
      · cases e : o.arr with
        | nil => simp [W2.Out.ab, e]
        | cons a rest =>
          have ha : a ∈ o.arr := by rw [e]; exact List.mem_cons_self
          obtain ⟨j, x, hx, hxn⟩ := (harr a ha).2.2.2.1
          obtain ⟨hjl, ⟨op, hop⟩, -⟩ := hj a ha j x hx hxn
          have : (j, op) ∈ escsOf (fe.rename (exportRen (inst.map (·.uid)) own)).canon h.caps.length sigs := by
            simp only [escsOf, List.mem_flatMap, List.mem_map, List.mem_range]
            exact ⟨j, hjl, op, hop, rfl⟩
          rw [hfinA]
          cases e' : escsOf (fe.rename (exportRen (inst.map (·.uid)) own)).canon h.caps.length sigs with
          | nil => rw [e'] at this; cases this
          | cons _ _ => simp
      · rcases hty with e | e
        · simp [e]
        · simp [e]
      · obtain ⟨hs, hv, hfc, -, -⟩ := harr r hr
        unfold W2.clauseArrOk W2.capEsc
        simp only [hs, hv, hfc, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range,
          Bool.or_eq_true, decide_true, Bool.true_and, Bool.false_and, Bool.false_or, not_false_eq_true]
        refine ⟨⟨trivial, fun j hjn => ?_⟩, trivial⟩
        cases hx : h.caps[j]? with
        | none => simp
        | some x =>
          by_cases hxn : x.name = r.cap
          · right
            obtain ⟨hjl, -, hops'⟩ := hj r hr j x hx hxn
            intro op hop
            simp only [List.contains_iff_mem]
            rw [hfinE]; exact mem_finOps_escsOf hjl (hops' op hop)
          · left; simp [hxn]


end KW.Refine
