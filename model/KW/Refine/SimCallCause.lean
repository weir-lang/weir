/-
The causes of a call's or a perform's A edge that hold at the W₂ signature of the capability:
`kindCause` names the op's non-aborting partner, which a W₂ signature serving the op at an
aborting kind is wider in (decision 334); and the kind order `check₂` reads off a
narrower signature (`SigLe`).
-/
module

public import KW.Refine.SimCallSpecs
public import KW.Refine.EscWhy

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy Eff Cause Summary)

theorem kindLe_opTy {a b : Kind} (od : OpDecl) (h : W2.kindLe a b = true) :
    W2.opTy b od = W2.opTy a od := by
  cases a <;> cases b <;> revert h <;> simp [W2.kindLe, W2.opTy]

/-- A signature narrower than weir's satisfies every bound weir's does. -/
theorem sat_narrow {sg : W2.Sig} {c : CapSig} {b : W2.Sig} (hle : SigLe sg c)
    (h : (toSig c).sat b = true) : sg.sat b = true := by
  simp only [W2.Sig.sat, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h ⊢
  refine ⟨hle.1.trans h.1, fun x hx => ?_⟩
  have h2 := h.2 x hx
  obtain ⟨op, kb⟩ := x
  simp only [toSig] at h2 ⊢
  cases hc : c.kinds.lookup op with
  | none => simp [hc] at h2
  | some kw =>
    simp only [hc, Option.any_some] at h2
    obtain ⟨ks, hks⟩ := hle.2.2 op kw hc
    obtain ⟨kw', hkw', hle'⟩ := hle.2.1 op ks hks
    rw [hc] at hkw'; cases hkw'
    simp only [hks, Option.any_some]
    exact W2.kindLe_trans h2 hle'

/-- The cause `kindCause` gives an op served at an aborting kind holds by that op at a W₂ signature
that serves it at the same kind. -/
theorem kindCause_holdsOp {ci : CapInfo} {sg : W2.Sig} {op : String} {k : Kind}
    (hk : ci.sig.kinds.lookup op = some k) (hks : sg.kinds.lookup op = some k)
    (hab : W2.kindAb k = true) : ∃ c ∈ ci.kindCause op Check.ONLY_A, HoldsOp sg ci.uid op c := by
  cases k <;> simp only [W2.kindAb] at hab <;> cases hab
  all_goals
    unfold Check.CapInfo.kindCause
    rw [hk]
    simp only [Option.bind_some, Check.kindWithout, Check.kindWithout.go, Check.kindEdges,
      Check.ONLY_A]
    cases hw : ci.why <;> simp only [Check.CapInfo.cause, hw]
    all_goals
      refine ⟨_, List.mem_singleton_self _, _, hks, rfl, .inr ⟨_, rfl, ?_⟩⟩
      simp [Check.kindWithout, Check.kindWithout.go, Check.kindEdges, Check.ONLY_A]

/-- The cause `kindCause` gives an op served at an aborting kind holds at a W₂ signature that serves
it at the same kind. -/
theorem kindCause_holds {ci : CapInfo} {sg : W2.Sig} {op : String} {k : Kind}
    (hk : ci.sig.kinds.lookup op = some k) (hks : sg.kinds.lookup op = some k)
    (hab : W2.kindAb k = true) : ∃ c ∈ ci.kindCause op Check.ONLY_A, Holds sg ci.uid c :=
  let ⟨c, hc, hh⟩ := kindCause_holdsOp hk hks hab
  ⟨c, hc, hh.holds⟩

/-- A cause in a fact is in the fact `held`. -/
theorem mem_held_of {f : Check.Fact} {c : Cause} (h : c ∈ f) : c ∈ Check.held f := by
  unfold Check.held; split
  · rename_i he; rw [List.isEmpty_iff] at he; subst he; cases h
  · exact h

/-- An effect with one A edge, to `t`, caused by `f`, has `f`'s causes there. -/
theorem why_single {e : Eff} {t : Int} {f : Check.Fact} {c : Cause} (ha : e.aborts = [(t, none)])
    (hw : e.whyA = [(t, f)]) (hc : c ∈ f) : c ∈ e.abortsWhy (· == t) := by
  refine mem_abortsWhy.mpr ⟨⟨none, by rw [ha]; simp⟩, ?_⟩
  rw [hw]; unfold Check.factAt; simp only [List.lookup, beq_self_eq_true, Option.getD_some]
  exact mem_held_of hc

/-- A fold of joins keeps every joined effect's causes. -/
theorem effLe_foldl_join {α : Type} (f : Eff → α → Eff) (g : α → Eff)
    (hf : ∀ e x, f e x = e.join (g x)) :
    ∀ (l : List α) (init : Eff), EffLe init (l.foldl f init) ∧ ∀ x ∈ l, EffLe (g x) (l.foldl f init)
  | [], init => ⟨EffLe.refl _, fun _ h => nomatch h⟩
  | x :: l, init => by
    obtain ⟨h1, h2⟩ := effLe_foldl_join f g hf l (f init x)
    rw [List.foldl_cons]
    refine ⟨EffLe.trans (by rw [hf]; exact effLe_join_left _ _) h1, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact EffLe.trans (by rw [hf]; exact effLe_join_right _ _) h1
    · exact h2 y hy

/-! ## Recorded causes

`escapeInto` keeps a cause of an edge whose fact is recorded (`factAt` non-empty); a join records
the fact of every edge of its right side, and keeps the record of the left side's. -/

/-- Cause `c` of the A edge of `e` to `u`, with the edge's fact recorded. -/
def RecA (e : Eff) (u : Int) (c : Cause) : Prop :=
  c ∈ e.abortsWhy (· == u) ∧ Check.factAt e.whyA u ≠ []

theorem joinWhy_ne (xs : List (Int × Option Nat)) (wy : List (Int × Check.Fact)) :
    ∀ (rest : List (Int × Option Nat)) (acc : List (Int × Check.Fact)) (u : Int),
      (u ∈ rest.map (·.1) ∨ Check.factAt acc u ≠ []) →
      Check.factAt (rest.foldl (jwStep xs wy) acc) u ≠ []
  | [], _, _, h => by
    rcases h with h | h
    · simp at h
    · exact h
  | (l, s) :: rest, acc, u, h => by
    rw [List.foldl_cons]
    apply joinWhy_ne xs wy rest
    by_cases hr : u ∈ rest.map (·.1)
    · exact .inl hr
    · right
      simp only [jwStep]
      rw [factAt_step]
      by_cases hul : u = l
      · subst hul; simp only [↓reduceIte]; exact held_joinFact
      · simp only [hul, ↓reduceIte]
        rcases h with h | h
        · simp only [List.map_cons, List.mem_cons] at h
          rcases h with h | h
          · exact absurd h hul
          · exact absurd h hr
        · exact h

theorem join_factAt {e o : Eff} {u : Int} (h : u ∈ o.aborts.map (·.1) ∨ Check.factAt e.whyA u ≠ []) :
    Check.factAt (e.join o).whyA u ≠ [] := by
  unfold Eff.join; dsimp only; rw [joinWhy_eq]; exact joinWhy_ne _ _ _ _ _ h

theorem RecA.join_left {e o : Eff} {u : Int} {c : Cause} (h : RecA e u c) : RecA (e.join o) u c :=
  ⟨effLe_join_left e o u c h.1, join_factAt (.inr h.2)⟩

theorem RecA.join_right {e o : Eff} {u : Int} {c : Cause} (h : c ∈ o.abortsWhy (· == u)) :
    RecA (e.join o) u c :=
  ⟨effLe_join_right e o u c h, join_factAt (.inl (level_of_abortsWhy h))⟩

theorem RecA.escapeInto {e : Eff} {u : Int} {c : Cause} (ci : CapInfo) (O : Option (List String))
    (h : RecA e u c) : RecA (ci.escapeInto O e) u c :=
  ⟨escapeInto_keep h.2 h.1, escapeInto_keepF h.2 h.1⟩

theorem foldl_addAbort_addR {s : Option Nat} : ∀ (ts : List (Int × Check.Fact)) (o : Eff) (t : Int)
    (g : Check.Fact) (c : Cause), (t, g) ∈ ts → c ∈ g →
    RecA (ts.foldl (fun b x => b.addAbort x.1 x.2 s) o) t c
  | [], _, _, _, _, h, _ => nomatch h
  | x :: ts, o, t, g, c, hm, hc => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨h1, h2⟩ := addAbort_add (o := o) (s := s) hc
      exact foldl_addAbort_keep ts _ _ c h2 h1
    · exact foldl_addAbort_addR ts _ t g c hm hc

/-- An escape `escapeInto` adds, recorded. -/
theorem escapeInto_addR {ci : CapInfo} {O : Option (List String)} {e : Eff} {op : String}
    {ls : List (Int × Check.Fact)} {t : Int} {fs : Check.Fact} {c : Cause} (hm : (op, ls) ∈ ci.escapes)
    (ho : O.all (·.contains op) = true) (ht : (t, fs) ∈ ls) (hc : c ∈ fs) :
    RecA (ci.escapeInto O e) t c := by
  rw [escapeInto_eq]
  exact foldl_addAbort_addR _ _ _ _ _ (mem_escOf.mpr ⟨op, ls, hm, ho, ht⟩) hc

/-! ## A call's effect -/

/-- The edge `callEff` gives capability argument `c`, `j`-th, as one effect. -/
def callEffOne (sm : Option Summary) (x : CapInfo × Nat) : Eff :=
  let c := x.1
  let aWhy := c.kindsCause Check.ONLY_A (sm.bind (·.abortOps x.2))
  let a := !aWhy.isEmpty
  let ps := Check.callPauses c sm x.2
  let s := !ps.isEmpty
  let dv := c.sig.diverge
  { aborts := if a then [(c.level, none)] else []
    whyA := if a then [(c.level, aWhy)] else []
    susp := if s then [(c.level, none)] else []
    whyS := if s then [(c.level, [.fixed])] else []
    diverge := dv
    whyDiv := if dv then c.cause (.attr .terminates) else []
    sched := s || c.sig.sched
    whySched := Check.uniq (c.entrySched s ++ c.entrySched false)
    enters := c.entered
    suspOn := if s then c.entered else []
    pauses := ps.map (c.uid, ·)
    cleanupOn := if (sm.map (·.cleanupOn.contains x.2)).getD false then c.entered else [] }

/-- One step of `callEff`: capability argument `x`'s edge, and where it has an A edge, the escapes
of the clauses of the ops the callee may abort through. -/
def callStep (sm : Option Summary) (e : Eff) (x : CapInfo × Nat) : Eff :=
  if !(x.1.kindsCause Check.ONLY_A (sm.bind (·.abortOps x.2))).isEmpty then
    x.1.escapeInto (sm.bind (·.abortOps x.2)) (e.join (callEffOne sm x))
  else e.join (callEffOne sm x)

/-- `callEff`'s start. -/
def callInit (dv : Bool) : Eff := { diverge := dv, whyDiv := if dv then [.fixed] else [] }

theorem callEff_eq (got : List CapInfo) (sm : Option Summary) (dv : Bool) :
    Check.callEff got sm dv = got.zipIdx.foldl (callStep sm) (callInit dv) := by
  unfold Check.callEff
  congr 1

theorem callStep_susp (sm : Option Summary) (e : Eff) (x : CapInfo × Nat) :
    (callStep sm e x).susp = (e.join (callEffOne sm x)).susp ∧
      (callStep sm e x).whyS = (e.join (callEffOne sm x)).whyS := by
  unfold callStep
  split
  · exact escapeInto_susp _ _ _
  · exact ⟨rfl, rfl⟩

/-- `callEff`'s S edges are those of the plain join of its arguments' edges (escapes are A edges). -/
theorem callEff_suspWhy (got : List CapInfo) (sm : Option Summary) (dv : Bool) (pick : Int → Bool) :
    (Check.callEff got sm dv).suspWhy pick =
      (got.zipIdx.foldl (fun e x => e.join (callEffOne sm x)) (callInit dv)).suspWhy pick := by
  have key : ∀ (l : List (CapInfo × Nat)) (e1 e2 : Eff), e1.susp = e2.susp → e1.whyS = e2.whyS →
      (l.foldl (callStep sm) e1).susp = (l.foldl (fun e x => e.join (callEffOne sm x)) e2).susp ∧
      (l.foldl (callStep sm) e1).whyS = (l.foldl (fun e x => e.join (callEffOne sm x)) e2).whyS := by
    intro l
    induction l with
    | nil => intro e1 e2 h1 h2; exact ⟨h1, h2⟩
    | cons x l ih =>
      intro e1 e2 h1 h2
      simp only [List.foldl_cons]
      obtain ⟨s1, s2⟩ := callStep_susp sm e1 x
      refine ih _ _ (s1.trans ?_) (s2.trans ?_)
      · simp only [Eff.join, h1]
      · simp only [Eff.join, h1, h2]
  obtain ⟨h1, h2⟩ := key got.zipIdx (callInit dv) (callInit dv) rfl rfl
  unfold Eff.suspWhy
  rw [callEff_eq, h1, h2]

theorem foldl_pres {α β : Type} (f : β → α → β) (P : β → Prop) (hP : ∀ e x, P e → P (f e x)) :
    ∀ (l : List α) (init : β), P init → P (l.foldl f init)
  | [], _, h => h
  | x :: l, init, h => foldl_pres f P hP l (f init x) (hP init x h)

theorem foldl_at {α β : Type} (f : β → α → β) (P : β → Prop) (hP : ∀ e x, P e → P (f e x)) :
    ∀ (l : List α) (init : β) (x : α), x ∈ l → (∀ e, P (f e x)) → P (l.foldl f init)
  | [], _, _, h, _ => nomatch h
  | y :: l, init, x, hm, hx => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact foldl_pres f P hP l _ (hx init)
    · exact foldl_at f P hP l _ x hm hx

theorem callStep_rec {sm : Option Summary} {e : Eff} {x : CapInfo × Nat} {u : Int} {c : Cause}
    (h : RecA e u c) : RecA (callStep sm e x) u c := by
  unfold callStep
  split
  · exact h.join_left.escapeInto _ _
  · exact h.join_left

theorem callStep_level {sm : Option Summary} {e : Eff} {x : CapInfo × Nat} {u : Int}
    (h : u ∈ e.aborts.map (·.1)) : u ∈ (callStep sm e x).aborts.map (·.1) := by
  have hj : u ∈ (e.join (callEffOne sm x)).aborts.map (·.1) := by
    unfold Eff.join; exact (foldl_addLevel_levels _ _ u).mpr (.inl h)
  unfold callStep
  split
  · exact escapeInto_old hj
  · exact hj

/-- A cause of capability argument `ci`'s (`j`-th) A edge is one of the call's. -/
theorem callEff_why {got : List CapInfo} {sm : Option Summary} {dv : Bool} {j : Nat} {ci : CapInfo}
    {c : Cause} (hmem : (ci, j) ∈ got.zipIdx)
    (hc : c ∈ ci.kindsCause Check.ONLY_A (sm.bind (·.abortOps j))) :
    c ∈ (Check.callEff got sm dv).abortsWhy (· == ci.level) := by
  have hne : (ci.kindsCause Check.ONLY_A (sm.bind (·.abortOps j))).isEmpty = false := by
    cases h : ci.kindsCause Check.ONLY_A (sm.bind (·.abortOps j)) with
    | nil => rw [h] at hc; cases hc
    | cons _ _ => rfl
  rw [callEff_eq]
  refine (foldl_at (callStep sm) (fun e => RecA e ci.level c) (fun _ _ h => callStep_rec h) _ _ _
    hmem fun e => ?_).1
  have hr : RecA (e.join (callEffOne sm (ci, j))) ci.level c :=
    RecA.join_right (why_single (by simp [callEffOne, hne]) (by simp [callEffOne, hne]) hc)
  unfold callStep
  simp only [hne, Bool.not_false, ite_true]
  exact hr.escapeInto _ _

/-- An escape of the clause of an op the callee may abort through by capability argument `ci`
(`j`-th, with an A edge) is an edge of the call's, with its causes. -/
theorem callEff_esc {got : List CapInfo} {sm : Option Summary} {dv : Bool} {j : Nat} {ci : CapInfo}
    {c0 : Cause} (hmem : (ci, j) ∈ got.zipIdx)
    (hc0 : c0 ∈ ci.kindsCause Check.ONLY_A (sm.bind (·.abortOps j))) {o : String}
    {ls : List (Int × Check.Fact)} {t : Int} {fs : Check.Fact} (hm : (o, ls) ∈ ci.escapes)
    (ho : (sm.bind (·.abortOps j)).all (·.contains o) = true) (ht : (t, fs) ∈ ls) :
    t ∈ (Check.callEff got sm dv).aborts.map (·.1) ∧
      ∀ c ∈ fs, c ∈ (Check.callEff got sm dv).abortsWhy (· == t) := by
  have hne : (ci.kindsCause Check.ONLY_A (sm.bind (·.abortOps j))).isEmpty = false := by
    cases h : ci.kindsCause Check.ONLY_A (sm.bind (·.abortOps j)) with
    | nil => rw [h] at hc0; cases hc0
    | cons _ _ => rfl
  rw [callEff_eq]
  refine ⟨foldl_at (callStep sm) (fun e => t ∈ e.aborts.map (·.1)) (fun _ _ h => callStep_level h)
    _ _ _ hmem fun e => ?_, fun c hc => (foldl_at (callStep sm) (fun e => RecA e t c)
    (fun _ _ h => callStep_rec h) _ _ _ hmem fun e => ?_).1⟩
  · unfold callStep
    simp only [hne, Bool.not_false, ite_true]
    exact escapeInto_level hm ho ht
  · unfold callStep
    simp only [hne, Bool.not_false, ite_true]
    exact escapeInto_addR hm ho ht hc

/-- A call's A edge through its `j`-th capability argument, by an op `sg` serves at an aborting
kind, weir's at the same kind, and the callee's summary names (or names no op at all): a cause
that holds at `sg` by that op. -/
theorem callEff_holdsOp {got : List CapInfo} {sm : Option Summary} {dv : Bool} {j : Nat}
    {ci : CapInfo} (hmem : (ci, j) ∈ got.zipIdx) {sg : W2.Sig} {op : String} {k : Kind}
    (hk : ci.sig.kinds.lookup op = some k) (hks : sg.kinds.lookup op = some k)
    (hab : W2.kindAb k = true) (hops : (sm.bind (·.abortOps j)).all (·.contains op) = true) :
    ∃ c ∈ ci.kindsCause Check.ONLY_A (sm.bind (·.abortOps j)),
      c ∈ (Check.callEff got sm dv).abortsWhy (· == ci.level) ∧ HoldsOp sg ci.uid op c := by
  obtain ⟨c, hc, hh⟩ := kindCause_holdsOp hk hks hab
  have hin : c ∈ ci.kindsCause Check.ONLY_A (sm.bind (·.abortOps j)) := by
    unfold Check.CapInfo.kindsCause Check.uniq
    simp only [List.mem_eraseDups, List.mem_flatMap, List.mem_filter, Bool.and_eq_true]
    refine ⟨(op, k), ⟨W2.lookup_mem hk, hops, ?_⟩, hc⟩
    cases k <;> simp_all [W2.kindAb, Check.kindEdges, Check.ONLY_A]
  exact ⟨c, hin, callEff_why hmem hin, hh⟩

/-- An abort point of a call, with the index of its capability argument (a capability or an
instance, by `capSig`, decision 2483). -/
theorem callArrs_mem_idx {caps : List String} {bs : List W2.Sig} {Γ : W2.Ctx} {r : W2.Arr}
    (h : r ∈ W2.callArrs caps bs Γ) :
    ∃ (j : Nat) (c : String) (b sg : W2.Sig), caps[j]? = some c ∧
      bs[j]? = some b ∧ capSig (Γ.find c) = some sg ∧ sg.abOn b = true ∧
      r = ⟨c, Γ, .never, sg.abOps b⟩ := by
  unfold W2.callArrs at h
  obtain ⟨⟨c, b⟩, hc, he⟩ := List.mem_filterMap.mp h
  obtain ⟨j, hj⟩ := List.getElem_of_mem hc
  have hj' := List.getElem?_eq_some_iff.mpr ⟨hj.1, hj.2⟩
  rw [List.getElem?_zip_eq_some] at hj'
  cases hf : Γ.find c with
  | none => simp [hf] at he
  | some e =>
    cases e with
    | cap sg =>
      simp only [hf] at he
      split at he
      · cases he; exact ⟨j, c, b, sg, hj'.1, hj'.2, by rw [hf]; rfl, ‹_›, rfl⟩
      · cases he
    | inst i =>
      simp only [hf] at he
      split at he
      · cases he; exact ⟨j, c, b, i.sig, hj'.1, hj'.2, by rw [hf]; rfl, ‹_›, rfl⟩
      · cases he
    | _ => simp [hf] at he

end KW.Refine
