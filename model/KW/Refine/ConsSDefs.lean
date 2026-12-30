/-
What weir's effect says of the capabilities an expression may suspend through: every quiet run of
the expression checker has, for each S-use (`suses`: a perform, a call, a `with` supplying it) of
a capability in scope, a `fixed` cause of an S edge to that capability's level, and the op among
those it pauses through, wherever weir's check of that use may pause by the op (`SCov`,
`PauseBy`) — a perform at a suspending kind of its signature; a call or a `with` given it, by an op
it serves at one, that the callee's known summary or the handler's known facts pause through at
that index (`pausesK`); a call or a `with` also checked it against the known bound there (`ConfW`,
R-Bound). The statements per fuel (`SCovE` … `SCovA`), over the code a W₃ unit
body holds (`codeT`); the effect algebra on S causes (`SLe`, read through `swapE` off the A
edges' `EffLe`); the cases are in `ConsSCases.lean`, `ConsSCall.lean` and `ConsSWith.lean`, the
induction in `ConsSAll.lean`.
-/
module

public import KW.Refine.Covers
public import KW.Refine.SimSeqBase
public import KW.Refine.SimCallCause

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Eff Cause Summary HandlerIface)

/-- Every capability the bindings bind is below level `lv`. -/
def CapsLt (bs : List (String × Binding)) (lv : Int) : Prop :=
  ∀ x ci, (bs.find? (·.1 == x)).map (·.2) = some (.cap ci) → ci.level < lv


/-- What the covering lemma reads of the program and the known summaries: a handler's facts have
a `finally` only when it has one, every handler's effect is declared, and a handler's or function's
known bounds are of its capability parameters' effects, listing exactly their ops. -/
structure CovP (p : Program) (K : List (Check.Inst × Summary)) : Prop where
  fin : ∀ h ∈ p.handlers, ∀ sm hi, K.lookup (.handler h.name) = some sm → sm.handler = some hi →
    hi.facts.fin.isSome = true → h.finBody.isSome = true
  effs : ∀ h ∈ p.handlers, (W2.findEffect p h.effect).isSome = true
  bnds : ∀ h ∈ p.handlers, ∀ sm, K.lookup (.handler h.name) = some sm →
    ∀ cb ∈ h.caps.zip sm.bounds, cb.2.sig.effect = cb.1.effect ∧
      (∀ op ∈ cb.2.sig.kinds.map (·.1), op ∈ (W2.effOps p cb.1.effect).map (·.name)) ∧
      ∀ od ∈ W2.effOps p cb.1.effect, (cb.2.sig.kinds.lookup od.name).isSome = true
  fns : ∀ fd ∈ p.fns, ∀ sm, K.lookup (.body fd.name) = some sm →
    ∀ cb ∈ fd.caps.zip sm.bounds, cb.2.sig.effect = cb.1.effect ∧
      (∀ op ∈ cb.2.sig.kinds.map (·.1), op ∈ (W2.effOps p cb.1.effect).map (·.name)) ∧
      ∀ od ∈ W2.effOps p cb.1.effect, (cb.2.sig.kinds.lookup od.name).isSome = true

/-- A name bound below a new binding of another name. -/
theorem find_cons_ne {bs : List (String × Binding)} {x y : String} {b : Binding} (h : y ≠ x) :
    ((x, b) :: bs).find? (·.1 == y) = bs.find? (·.1 == y) := by
  have : (x == y) = false := by simpa using Ne.symm h
  simp [this]

theorem CapsLt.cons_loc {bs : List (String × Binding)} {lv : Int} (h : CapsLt bs lv) (x : String)
    (id : Nat) : CapsLt ((x, .loc id) :: bs) lv := by
  intro y ci hy
  by_cases e : y = x
  · subst e; simp at hy
  · rw [find_cons_ne e] at hy; exact h y ci hy

/-- Locals declared below the bindings bind no capability. -/
theorem CapsLt.append_loc {bs : List (String × Binding)} {lv : Int} (h : CapsLt bs lv) :
    ∀ (L : List (String × Binding)), (∀ e ∈ L, ∃ id, e.2 = .loc id) → CapsLt (L ++ bs) lv
  | [], _ => h
  | (x, b) :: L, hL => by
    obtain ⟨id, hid⟩ := hL (x, b) List.mem_cons_self
    simp only at hid
    subst hid
    exact (CapsLt.append_loc h L fun e he => hL e (List.mem_cons_of_mem _ he)).cons_loc x id

section
variable {p : Program} {K : List (Check.Inst × Summary)}

/-- The premises of `SCovAt` moved along a run that restores the shape. -/
theorem cov_pre {s s' : St} (hc : Ctl p s s') (hk : s.known = K)
    (hl : CapsLt (binds s.ctx) s.ctx.level) :
    s'.known = K ∧ CapsLt (binds s'.ctx) s'.ctx.level ∧ binds s'.ctx = binds s.ctx :=
  ⟨hc.keeps.known.trans hk, by rw [seq_ctl_binds hc, hc.level]; exact hl, seq_ctl_binds hc⟩

theorem cov_seqEq {s s' : St} (h : SeqEq s s') (hk : s.known = K)
    (hl : CapsLt (binds s.ctx) s.ctx.level) :
    s'.known = K ∧ CapsLt (binds s'.ctx) s'.ctx.level :=
  ⟨h.keeps.known.trans hk, by rw [h.binds, h.level]; exact hl⟩

end

/-- A quiet run's result has what every result of the action has. -/
theorem cov_ret {α} {m : Check.M α} {s : St} {P : α → Prop} {Q : α → Prop} (hr : Ret m P)
    (h : ∀ a, P a → Q a) : QS m s fun a _ => Q a := fun _ => h _ (hr s)

/-- What a call or a `with` checked of the capability (signature `sig`) it supplies
(`matchCapParams`, R-Bound): the known bound there is of `sig`'s effect, lists all of that effect's
ops (`CovP.bnds`, `CovP.fns`), and serves suspending every op `sig` serves suspending. -/
def ConfW (p : Program) (K : List (Check.Inst × Summary)) (u : SK) (sig : CapSig) : Prop :=
  ∀ bd, boundK K u = some bd →
    bd.sig.effect = sig.effect ∧
    (∀ od ∈ W2.effOps p bd.sig.effect, (bd.sig.kinds.lookup od.name).isSome = true) ∧
    ∀ o k bk, sig.kinds.lookup o = some k → W2.kindS k = true →
      bd.sig.kinds.lookup o = some bk → W2.kindS bk = true

theorem boundK_call {K : List (Check.Inst × Summary)} {f : String} {j : Nat} {bd : Check.Bound}
    (h : boundK K (.call f j) = some bd) : ∃ sm, K.lookup (.body f) = some sm ∧ sm.bounds[j]? = some bd :=
  Option.bind_eq_some_iff.mp h

theorem boundK_with {K : List (Check.Inst × Summary)} {hn : String} {j : Nat} {bd : Check.Bound}
    (h : boundK K (.with_ hn j) = some bd) :
    ∃ sm, K.lookup (.handler hn) = some sm ∧ sm.bounds[j]? = some bd :=
  Option.bind_eq_some_iff.mp h

/-- `ConfW` of a signature listing only its effect's ops is `ConfK`. -/
theorem ConfW.confK {p : Program} {K : List (Check.Inst × Summary)} {u : SK}
    {sig : CapSig} (hc : ConfW p K u sig)
    (hops : ∀ op ∈ sig.kinds.map (·.1), op ∈ (W2.effOps p sig.effect).map (·.name)) :
    ConfK K u sig.kinds := by
  intro bd hbd o hs
  obtain ⟨he, hall, hk⟩ := hc bd hbd
  cases hl : sig.kinds.lookup o with
  | none => rw [hl] at hs; cases hs
  | some k =>
    rw [hl] at hs
    have hks : W2.kindS k = true := by simpa using hs
    obtain ⟨od, hod, rfl⟩ := List.mem_map.mp (hops o (List.mem_map.mpr ⟨_, W2.lookup_mem hl, rfl⟩))
    rw [← he] at hod
    obtain ⟨bk, hbk⟩ := Option.isSome_iff_exists.mp (hall od hod)
    rw [hbk]
    simpa using hk _ k bk hl hks hbk

/-- Effect `e` says code pauses through op `o` of capability `ci`: a `fixed` cause of an S edge to
`ci`'s level, and the op among those it takes one through (`Eff.pauses`). -/
def PauseBy (e : Eff) (ci : CapInfo) (o : String) : Prop :=
  Cause.fixed ∈ e.suspWhy (· == ci.level) ∧ (ci.uid, o) ∈ e.pauses

/-- What effect `e` says of S-use `u` of capability `ci`: it pauses through each op `ci` serves at a
suspending kind that the use may pause through; a call or `with` supplying it also checked it
there. -/
def SCovC (p : Program) (K : List (Check.Inst × Summary)) (ci : CapInfo) (u : SK) (e : Eff) : Prop :=
  (∀ o, pausesK K u o → (ci.sig.kinds.lookup o).any W2.kindS = true → PauseBy e ci o) ∧
    ConfW p K u ci.sig

/-- Every S-use of a capability the bindings `bs` bind is covered by `e`. -/
def SCov (p : Program) (K : List (Check.Inst × Summary)) (bs : List (String × Binding)) (L : List SUse)
    (e : Eff) : Prop :=
  ∀ u ∈ L, ∀ ci, (bs.find? (·.1 == u.1)).map (·.2) = some (.cap ci) → SCovC p K ci u.2 e

/-- The S covering statement for one entry point of the expression checker, on W₂ code and
clause tails (`codeT`). -/
def SCovAt (p : Program) (K : List (Check.Inst × Summary))
    (run : Expr → Check.M Check.Info) (e : Expr) : Prop :=
  ∀ s, codeT e = true → WInv p s → GSyn s e → s.known = K → CapsLt (binds s.ctx) s.ctx.level →
    QS (run e) s fun i _ => SCov p K (binds s.ctx) (suses e) i.eff

def SCovE (p : Program) (K : List (Check.Inst × Summary)) (n : Nat) : Prop :=
  ∀ e, 3 * wd e < n → SCovAt p K (Check.chkExpr n) e
def SCovK (p : Program) (K : List (Check.Inst × Summary)) (n : Nat) : Prop :=
  ∀ e, 3 * wd e < n + 1 → SCovAt p K (Check.chkKind n) e
def SCovB (p : Program) (K : List (Check.Inst × Summary)) (n : Nat) : Prop :=
  ∀ e, 3 * wd e + 1 < n → SCovAt p K (Check.chkBlock n) e
def SCovCh (p : Program) (K : List (Check.Inst × Summary)) (n : Nat) : Prop :=
  ∀ e blk, 3 * wd e + 1 < n → SCovAt p K (Check.chkChain n blk) e
def SCovA (p : Program) (K : List (Check.Inst × Summary)) (n : Nat) : Prop :=
  ∀ ts args extra line s, 3 * wdL args + 1 < n → codesS1 args = true → WInv p s → GSynL s args →
    s.known = K → CapsLt (binds s.ctx) s.ctx.level →
    QS (Check.chkArgs n ts args extra line) s fun r _ => SCov p K (binds s.ctx) (susesL args) r.1

/-! ## S causes -/

/-- An effect with its A and S edges swapped: its S causes are the A causes of the swap, and the
effect algebra (`join`, `joinHere`, `mark`, `withoutLevel`, `addSusp`) commutes with it. -/
def swapE (e : Eff) : Eff :=
  { e with aborts := e.susp, whyA := e.whyS, susp := e.aborts, whyS := e.whyA }

/-- Every cause of an S edge of `a` is a cause of `b`'s S edge to the same level, and every op `a`
pauses through one `b` does. -/
def SLe (a b : Eff) : Prop :=
  (∀ (t : Int) (c : Cause), c ∈ a.suspWhy (· == t) → c ∈ b.suspWhy (· == t)) ∧
    ∀ x ∈ a.pauses, x ∈ b.pauses

theorem SLe.refl (a : Eff) : SLe a a := ⟨fun _ _ h => h, fun _ h => h⟩

theorem SLe.trans {a b c : Eff} (h1 : SLe a b) (h2 : SLe b c) : SLe a c :=
  ⟨fun t x h => h2.1 t x (h1.1 t x h), fun x h => h2.2 x (h1.2 x h)⟩

theorem PauseBy.mono {a b : Eff} {ci : CapInfo} {o : String} (h : SLe a b) (hp : PauseBy a ci o) :
    PauseBy b ci o := ⟨h.1 _ _ hp.1, h.2 _ hp.2⟩

theorem mem_uniq {α : Type} [BEq α] [LawfulBEq α] {x : α} {xs : List α} :
    x ∈ Check.uniq xs ↔ x ∈ xs := by
  simp [Check.uniq]

theorem sle_join_left (e o : Eff) : SLe e (e.join o) :=
  ⟨effLe_join_left (swapE e) (swapE o), fun _ h => mem_uniq.mpr (List.mem_append_left _ h)⟩

theorem sle_join_right (e o : Eff) : SLe o (e.join o) :=
  ⟨effLe_join_right (swapE e) (swapE o), fun _ h => mem_uniq.mpr (List.mem_append_right _ h)⟩

theorem sle_joinHere_left (e o : Eff) : SLe e (e.joinHere o) := sle_join_left _ _

theorem sle_joinHere_right (e o : Eff) : SLe o (e.joinHere o) :=
  ⟨effLe_joinHere_right (swapE e) (swapE o), fun _ h => mem_uniq.mpr (List.mem_append_right _ h)⟩

theorem sle_mark (e : Eff) (l : Nat) : SLe e (e.mark l) := ⟨effLe_mark (swapE e) l, fun _ h => h⟩

/-- `withoutLevel` keeps the S causes of every other level. -/
theorem suspWhy_withoutLevel {e : Eff} {l t : Int} {c : Cause} (hne : t ≠ l)
    (h : c ∈ e.suspWhy (· == t)) : c ∈ (e.withoutLevel l).suspWhy (· == t) :=
  withoutLevel_why (e := swapE e) hne h

/-- `withoutLevel` keeps the pauses through a capability of every other level. -/
theorem PauseBy.without {e : Eff} {ci : CapInfo} {o : String} {l : Int} (hne : ci.level ≠ l)
    (h : PauseBy e ci o) : PauseBy (e.withoutLevel l) ci o :=
  ⟨suspWhy_withoutLevel hne h.1, h.2⟩

/-- A `fixed` S cause names a level with an S edge. -/
theorem level_of_suspWhy {e : Eff} {t : Int} {c : Cause} (h : c ∈ e.suspWhy (· == t)) :
    t ∈ e.susp.map (·.1) :=
  level_of_abortsWhy (e := swapE e) h

/-- An effect with one S edge, to `t`, caused by `f`, has `f`'s causes there. -/
theorem suspWhy_single {e : Eff} {t : Int} {f : Check.Fact} {c : Cause} (hs : e.susp = [(t, none)])
    (hw : e.whyS = [(t, f)]) (hc : c ∈ f) : c ∈ e.suspWhy (· == t) :=
  why_single (e := swapE e) hs hw hc

/-- A fold of joins keeps every joined effect's S causes. -/
theorem sle_foldl_join {α : Type} (f : Eff → α → Eff) (g : α → Eff)
    (hf : ∀ e x, f e x = e.join (g x)) :
    ∀ (l : List α) (init : Eff), SLe init (l.foldl f init) ∧ ∀ x ∈ l, SLe (g x) (l.foldl f init)
  | [], init => ⟨SLe.refl _, fun _ h => nomatch h⟩
  | x :: l, init => by
    obtain ⟨h1, h2⟩ := sle_foldl_join f g hf l (f init x)
    rw [List.foldl_cons]
    refine ⟨SLe.trans (by rw [hf]; exact sle_join_left _ _) h1, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact SLe.trans (by rw [hf]; exact sle_join_right _ _) h1
    · exact h2 y hy

/-! ## S causes of a renaming (`Eff.rename`'s loop over the S edges) -/

/-- Every S edge of `o` has a recorded cause. -/
def WFWhyS (o : Eff) : Prop := WFWhy (swapE o)

theorem foldl_addSusp {s : Option Nat} :
    ∀ (ts : List (Int × Check.Fact)) (o : Eff), WFWhyS o → (∀ tg ∈ ts, tg.2 ≠ []) →
      WFWhyS (ts.foldl (fun b a_1 => b.addSusp a_1.fst a_1.snd s) o) ∧
      (∀ u c, c ∈ o.suspWhy (· == u) →
        c ∈ (ts.foldl (fun b a_1 => b.addSusp a_1.fst a_1.snd s) o).suspWhy (· == u)) ∧
      (∀ tg ∈ ts, ∀ c ∈ tg.2,
        c ∈ (ts.foldl (fun b a_1 => b.addSusp a_1.fst a_1.snd s) o).suspWhy (· == tg.1))
  | [], o, hw, _ => ⟨hw, fun _ _ h => h, fun _ h => nomatch h⟩
  | tg :: ts, o, hw, hne => by
    simp only [List.foldl_cons]
    have hw1 : WFWhyS (o.addSusp tg.1 tg.2 s) :=
      addAbort_wf (o := swapE o) hw (hne tg List.mem_cons_self) s
    obtain ⟨h1, h2, h3⟩ := foldl_addSusp ts _ hw1 fun x hx => hne x (List.mem_cons_of_mem _ hx)
    refine ⟨h1, fun u c hc => h2 u c (addAbort_old (o := swapE o) hw hc s), fun x hx c hc => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h2 _ c (addAbort_new (o := swapE o) hc s)
    · exact h3 x hx c hc

/-- The levels and causes `Eff.rename` gives an S edge of `e` to level `l`. -/
def renTargetsS (e : Eff) (r : Check.Renaming) (l : Int) : List (Int × Check.Fact) :=
  match l == Check.OUTER, r.outer with
  | true, some o => List.map (fun (x : Int × Option Nat) => (x.fst, o.suspWhy fun x_1 => x_1 == x.fst)) o.susp
  | _, _ => List.map (fun x => (x, r.fact (e.suspWhy fun x => x == l))) (r.level l).toList

/-- One step of `Eff.rename`'s loop over the S edges. -/
def renStepS (e : Eff) (r : Check.Renaming) (b : Eff) (a : Int × Option Nat) : Eff :=
  if List.isEmpty (r.fact (e.suspWhy fun x => x == a.fst)) = true then b
  else List.foldl (fun b a_1 => b.addSusp a_1.fst a_1.snd a.snd) b (renTargetsS e r a.fst)

theorem renTargetsS_ne (e : Eff) (r : Check.Renaming) (l : Int)
    (hne : r.fact (e.suspWhy (· == l)) ≠ []) : ∀ tg ∈ renTargetsS e r l, tg.2 ≠ [] := by
  intro tg htg
  unfold renTargetsS at htg
  split at htg
  · obtain ⟨⟨t, s⟩, hm, rfl⟩ := List.mem_map.mp htg
    rename_i o _ _
    obtain ⟨c, hc⟩ := abortsWhy_of_level (e := swapE o) (List.mem_map.mpr ⟨(t, s), hm, rfl⟩)
    exact List.ne_nil_of_mem hc
  · obtain ⟨t, -, rfl⟩ := List.mem_map.mp htg
    exact hne

theorem renStepS_wf (e : Eff) (r : Check.Renaming) {b : Eff} (hw : WFWhyS b) (a : Int × Option Nat) :
    WFWhyS (renStepS e r b a) ∧
      ∀ u c, c ∈ b.suspWhy (· == u) → c ∈ (renStepS e r b a).suspWhy (· == u) := by
  unfold renStepS
  split
  · exact ⟨hw, fun _ _ h => h⟩
  · rename_i hne
    have hne' : r.fact (e.suspWhy fun x => x == a.fst) ≠ [] := by
      intro h; rw [h] at hne; exact hne rfl
    obtain ⟨h1, h2, -⟩ := foldl_addSusp _ b hw (renTargetsS_ne e r a.fst hne')
    exact ⟨h1, h2⟩

theorem foldl_addAbort_susp (s : Option Nat) :
    ∀ (ts : List (Int × Check.Fact)) (b : Eff),
      (ts.foldl (fun b a_1 => b.addAbort a_1.fst a_1.snd s) b).susp = b.susp ∧
      (ts.foldl (fun b a_1 => b.addAbort a_1.fst a_1.snd s) b).whyS = b.whyS
  | [], _ => ⟨rfl, rfl⟩
  | x :: ts, b => foldl_addAbort_susp s ts (b.addAbort x.1 x.2 s)

/-- The abort loop of `Eff.rename` leaves the S edges alone. -/
theorem foldl_renStepA_susp (e : Eff) (r : Check.Renaming) :
    ∀ (xs : List (Int × Option Nat)) (b : Eff),
      (xs.foldl (renStepA e r) b).susp = b.susp ∧ (xs.foldl (renStepA e r) b).whyS = b.whyS
  | [], _ => ⟨rfl, rfl⟩
  | a :: xs, b => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldl_renStepA_susp e r xs (renStepA e r b a)
    have hstep : (renStepA e r b a).susp = b.susp ∧ (renStepA e r b a).whyS = b.whyS := by
      unfold renStepA
      split
      · exact ⟨rfl, rfl⟩
      · exact foldl_addAbort_susp _ _ _
    exact ⟨h1.trans hstep.1, h2.trans hstep.2⟩

/-- A cause the renaming keeps for an S edge to level `l` (not `OUTER`), which it maps to `t`, is
a cause of the renamed effect's S edge to `t`. -/
theorem rename_suspWhy {e : Eff} {r : Check.Renaming} {l t : Int} {c : Cause}
    (hl : l ∈ e.susp.map (·.1)) (hout : (l == Check.OUTER) = false)
    (ht : r.level l = some t) (hc : c ∈ r.fact (e.suspWhy (· == l))) :
    c ∈ (e.rename r).suspWhy (· == t) := by
  have key : ∀ (xs : List (Int × Option Nat)) (b : Eff), WFWhyS b →
      ((∃ s, (l, s) ∈ xs) ∨ c ∈ b.suspWhy (· == t)) →
      c ∈ (xs.foldl (renStepS e r) b).suspWhy (· == t) := by
    intro xs
    induction xs with
    | nil =>
      intro b _ h
      rcases h with ⟨s, hs⟩ | h
      · cases hs
      · exact h
    | cons a xs ih =>
      intro b hw h
      simp only [List.foldl_cons]
      obtain ⟨hw1, hmono⟩ := renStepS_wf e r hw a
      refine ih _ hw1 ?_
      rcases h with ⟨s, hs⟩ | h
      · rcases List.mem_cons.mp hs with rfl | hs
        · right
          unfold renStepS
          have hne : List.isEmpty (r.fact (e.suspWhy fun x => x == l)) = false := by
            cases h' : r.fact (e.suspWhy fun x => x == l) with
            | nil => rw [h'] at hc; cases hc
            | cons _ _ => rfl
          simp only [hne, Bool.false_eq_true, ite_false]
          refine (foldl_addSusp (s := s) _ b hw (renTargetsS_ne e r l (List.ne_nil_of_mem hc))).2.2
            (t, r.fact (e.suspWhy fun x => x == l)) ?_ c hc
          unfold renTargetsS
          split
          · rename_i h1 _
            rw [hout] at h1; cases h1
          · rw [ht]; simp
        · exact .inl ⟨s, hs⟩
      · exact .inr (hmono t c h)
  obtain ⟨⟨a, s⟩, hm, rfl⟩ := List.mem_map.mp hl
  have hX := foldl_renStepA_susp e r e.aborts {}
  have hw0 : WFWhyS (e.aborts.foldl (renStepA e r) {}) := by
    intro u hu
    have : u ∈ (e.aborts.foldl (renStepA e r) {}).susp.map (·.1) := hu
    rw [hX.1] at this; cases this
  have k := key e.susp _ hw0 (.inl ⟨s, hm⟩)
  unfold Eff.rename
  simp only [Id.run, bind, pure, forIn_id_yield', forIn_id_ite_yield]
  split <;> (try split) <;> (try split) <;> (try split) <;> exact k

/-- A renaming keeps the ops an effect pauses through of an instance whose uid it maps. -/
theorem rename_pauses {e : Eff} {r : Check.Renaming} {u v : Nat} {o : String}
    (h : (u, o) ∈ e.pauses) (hu : r.uid u = some v) : (v, o) ∈ (e.rename r).pauses := by
  have k : (v, o) ∈ Check.uniq (e.pauses.filterMap fun (u, op) => (r.uid u).map (·, op)) :=
    mem_uniq.mpr (List.mem_filterMap.mpr ⟨(u, o), h, by simp [hu]⟩)
  unfold Eff.rename
  simp only [Id.run, bind, pure, forIn_id_yield', forIn_id_ite_yield]
  split <;> (try split) <;> (try split) <;> (try split) <;> exact k

/-- Escapes are A edges: they leave the ops paused through alone. -/
theorem escapeInto_pauses (c : CapInfo) (ops : Option (List String)) (e : Eff) :
    (c.escapeInto ops e).pauses = e.pauses := by
  unfold CapInfo.escapeInto
  generalize ((c.escapes.filter fun (op, _) => ops.all (·.contains op)).flatMap (·.2)) = l
  induction l generalizing e with
  | nil => rfl
  | cons x l ih => exact ih _

theorem siteEscapes_pauses (inst : List CapInfo) (e out : Eff) :
    (Check.siteEscapes inst e out).pauses = out.pauses := by
  rw [siteEscapes_eq]
  generalize inst.zipIdx = l
  induction l generalizing out with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, ih]
    unfold seStep
    split
    · rfl
    · exact escapeInto_pauses _ _ _

/-! ## The covering relation -/

theorem SCovC.mono_at {p : Program} {K : List (Check.Inst × Summary)} {ci : CapInfo} {u : SK} {e e' : Eff}
    (h : ∀ o, PauseBy e ci o → PauseBy e' ci o) (hc : SCovC p K ci u e) : SCovC p K ci u e' :=
  ⟨fun o hp hs => h o (hc.1 o hp hs), hc.2⟩

theorem SCovC.mono {p : Program} {K : List (Check.Inst × Summary)} {ci : CapInfo} {u : SK} {e e' : Eff}
    (h : SLe e e') (hc : SCovC p K ci u e) : SCovC p K ci u e' :=
  hc.mono_at fun _ => PauseBy.mono h

section
variable {p : Program} {K : List (Check.Inst × Summary)} {bs : List (String × Binding)}

theorem SCov.mono {L : List SUse} {e e' : Eff} (h : SLe e e') (hc : SCov p K bs L e) : SCov p K bs L e' :=
  fun u hu ci hci => (hc u hu ci hci).mono h

theorem SCov.nil (K : List (Check.Inst × Summary)) (bs : List (String × Binding)) (e : Eff) :
    SCov p K bs [] e := fun _ h => nomatch h

theorem SCov.append {L M : List SUse} {e : Eff} (h1 : SCov p K bs L e) (h2 : SCov p K bs M e) :
    SCov p K bs (L ++ M) e := fun u hu => by
  rcases List.mem_append.mp hu with hu | hu
  · exact h1 u hu
  · exact h2 u hu

/-- Two effects cover by parts. -/
theorem SCov.join {L M : List SUse} {a b : Eff} (h1 : SCov p K bs L a) (h2 : SCov p K bs M b) :
    SCov p K bs (L ++ M) (a.join b) :=
  (h1.mono (sle_join_left a b)).append (h2.mono (sle_join_right a b))

/-- The S-uses of a body under a new binding of `x`, `x` filtered out, are covered as the body's. -/
theorem SCov.cons_filter {x : String} {b : Binding} {L : List SUse} {e : Eff}
    (h : SCov p K ((x, b) :: bs) L e) : SCov p K bs (L.filter (·.1 != x)) e := by
  intro u hu ci hci
  obtain ⟨hu, hx⟩ := List.mem_filter.mp hu
  have hne : u.1 ≠ x := by simpa using hx
  exact h u hu ci (by rw [find_cons_ne hne]; exact hci)

/-- The S-uses of a body under new bindings `P`, those `P` binds filtered out, are covered as the
body's. -/
theorem SCov.prefix_filter {P : List (String × Binding)} {L : List SUse} {e : Eff}
    {f : SUse → Bool} (h : SCov p K (P ++ bs) L e) (hf : ∀ u ∈ L, f u = true → ∀ q ∈ P, q.1 ≠ u.1) :
    SCov p K bs (L.filter f) e := by
  intro u hu ci hci
  obtain ⟨hu, hfu⟩ := List.mem_filter.mp hu
  refine h u hu ci ?_
  have hn : P.find? (·.1 == u.1) = none :=
    List.find?_eq_none.mpr fun q hq => by simpa using hf u hu hfu q hq
  rw [List.find?_append, hn, Option.none_or]
  exact hci

end

end KW.Refine
