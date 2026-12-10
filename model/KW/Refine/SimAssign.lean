/-
The case `x = v` (assignment to a local, S1a) of the expression simulation, and its frame, site,
frame-ownership and no-stale-name lemmas: the value is checked first, then weir writes the local
(`asgTail`: `asgGen`, `retireVariants`, `asgW`) and check₂ re-types its entry (an owned local
keeps it, a borrow takes the value's origins, `setOs`).
-/
module

public import KW.Refine.AsgSpec
public import KW.Refine.SimCallCase2
public import KW.Refine.SimSeqLet

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding Local LKind Flow CTy)

section
variable {p : Program} {C : W2.Cert} {n : Nat}

theorem asg_fv {l : Nat} {x : String} {rhs : Expr} :
    W2.fv (.assign l (.var x) rhs) = x :: W2.fv rhs := rfl

/-- φ of a value reads only the frame node and bound locals (neither a loan nor a variant node),
so it holds of origins keeping those (`OsKeep`, the write's renewal; decision 10791). -/
theorem PhiVal.osKeep {s : St} {ν : Nat → Option Nat} {os os' : List Nat} {t}
    {os₂ : List W2.Node} (h : PhiVal s ν os t os₂) (hk : OsKeep s os os')
    (hfr : ∀ fr, s.ctx.frame = some fr → fr < s.ctx.locals.size ∧
      ((s.ctx.locals.getD fr default).kind ≠ .loan ∧ (s.ctx.locals.getD fr default).kind ≠ .variant))
    (hν : ∀ n j, ν n = some j → j < s.ctx.locals.size ∧
      ((s.ctx.locals.getD j default).kind ≠ .loan ∧ (s.ctx.locals.getD j default).kind ≠ .variant)) :
    PhiVal s ν os' t os₂ :=
  ⟨fun hm => let ⟨fr, h1, h2⟩ := h.1 hm; ⟨fr, h1, hk fr h2 (hfr fr h1).1 (hfr fr h1).2⟩,
    h.2.1,
    fun n hn => let ⟨j, h1, h2⟩ := h.2.2.1 n hn; ⟨j, h1, hk j h2 (hν n j h1).1 (hν n j h1).2⟩,
    h.2.2.2⟩

theorem ctlK_assign (hE : CtlE p n) : ∀ (l : Nat) (x : String) (rhs : Expr),
    CtlAt p (Check.chkKind (n + 1)) (.assign l (.var x) rhs) := by
  intro l x rhs s hw hwi hgs
  have hc1 : codeS1 rhs = true := by
    simp only [codeT, codeS1, Bool.and_eq_true] at hw; exact hw.1.1.2
  have hfr : ∀ y ∈ W2.fv rhs, y ∈ W2.fv (.assign l (.var x) rhs) := fun y hy => by
    rw [asg_fv]; exact List.mem_cons_of_mem _ hy
  rw [chkKind_assign_var]
  qs_bindc; apply qs_prog; intro _ _
  rw [hwi.prog]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => fr_asgTail _ _ _ _ _)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => qs_mono (hE rhs s1 (w2T hc1) (h1.winv hwi)
      (hgs.sub h1.guards (by gpart) (by gpart)))
      fun i s2 ⟨hc2, hw2, hk2, _⟩ s3 h3 _ _ => ?_)
  have hw3 : WInv p s3 := h3.winv hw2
  refine qs_assignTail hw3 fun s4 hr _ _ id hb _ _ s5 h5 => ?_
  have hw4 := hr.winv hw3
  have hid := find_loc_mem hb
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  have hk3 : Keep (W2.fv (.assign l (.var x) rhs)) s s3 :=
    ((h1.keep.trans (hk2.mono hfr) (h1.ctl (p := p)) hwi).trans h3.keep (h1.ctl.trans hc2) hwi)
  have hc4 : Ctl p s s4 := hc3.trans (hr.ctl hw3)
  have hk4 : Keep (W2.fv (.assign l (.var x) rhs)) s s4 := hk3.trans (hr.keep hw3) hc3 hwi
  refine ⟨hc4.trans (asgSt_ctl hw4 hid h5), asgSt_winv hw4 hid h5,
    hk4.trans (asgSt_keep hw4 hb (by rw [asg_fv]; exact List.mem_cons_self) h5) hc4 hwi,
    fun h => by simp [asgs] at h⟩

theorem goodK_assign (hCE : CtlE p n) : ∀ (l : Nat) (x : String) (rhs : Expr),
    3 * wd (.assign l (.var x) rhs) < n + 2 →
    GoodAt p C (Check.chkKind (n + 1)) (.assign l (.var x) rhs) := by
  intro l x rhs _ s _ hw _ hwi hgs _ _ _
  have hc1 : codeS1 rhs = true := by
    simp only [codeS1, Bool.and_eq_true] at hw; exact hw.1.1.2
  rw [chkKind_assign_var]
  qs_bindc; apply qs_prog; intro _ _
  rw [hwi.prog]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => fr_asgTail _ _ _ _ _)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => qs_mono (hCE rhs s1 (w2T hc1) (h1.winv hwi)
      (hgs.sub h1.guards (by gpart) (by gpart)))
      fun i s2 ⟨_, hw2, _, _⟩ s3 h3 _ _ => ?_)
  exact qs_assignTail (h3.winv hw2) fun _ _ _ _ _ _ _ _ _ _ => rfl

theorem frK_assign (hCE : CtlE p n) (hF : FrE p n) : ∀ (l : Nat) (x : String) (rhs : Expr),
    FrAt p (Check.chkKind (n + 1)) (.assign l (.var x) rhs) := by
  intro l x rhs s hw hwi hgs
  have hc1 : codeS1 rhs = true := by
    simp only [codeS1, Bool.and_eq_true] at hw; exact hw.1.1.2
  rw [chkKind_assign_var]
  qs_bindc; apply qs_prog; intro _ _
  rw [hwi.prog]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => fr_asgTail _ _ _ _ _)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => qs_mono (qs_and (hF rhs s1 hc1 (h1.winv hwi)
      (hgs.sub h1.guards (by gpart) (by gpart))) (hCE rhs s1 (w2T hc1) (h1.winv hwi)
      (hgs.sub h1.guards (by gpart) (by gpart))))
      fun i s2 ⟨hf2, _, hw2, _⟩ s3 h3 _ _ => ?_)
  have hw3 : WInv p s3 := h3.winv hw2
  refine qs_assignTail hw3 fun s4 hr _ _ id hb _ _ s5 h5 h => ?_
  exact asgSt_frLive (hr.winv hw3) (find_loc_mem hb) h5 (hr.frLive hw3
    (FrLive.ctx h3.frame h3.flow h3.aborted (hf2 (FrLive.ctx h1.frame h1.flow h1.aborted h))))

theorem asg_find_mem : ∀ {Γ : W2.Ctx} {x : String} {e : W2.Entry}, Γ.find x = some e → (x, e) ∈ Γ
  | [], _, _, h => by simp [W2.Ctx.find] at h
  | (y, e') :: Γ, x, e, h => by
    simp only [W2.Ctx.find] at h
    split at h
    · cases h; rename_i hy; simp at hy; subst hy; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (asg_find_mem h)

/-- A level `ν` maps to the local a name is bound to carries that name (S1b). -/
theorem nameAt_of_nuOf {p : Program} {s : St} {f : Flow} {G X : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    {x : String} {id n : Nat} (h : CorrN p s f G X ν cm bs Γ mk) (hns : ∀ b ∈ bs, b.1 ≠ "self")
    (hnd : (locIds bs).Nodup) (hb : (bs.find? (·.1 == x)).map (·.2) = some (.loc id))
    (hn : nuOf bs Γ n = some id) : nameAt Γ n = some x := by
  induction h with
  | nil => simp at hb
  | self _ _ _ ih | selfS _ _ _ _ ih =>
    simp only [nuOf, ↓reduceIte] at hn
    split at hn
    · cases hn
    · rw [nameAt_cons_lt (nuOf_lt hn)]; exact ih hns hnd hb hn
  | @loc _ y id' _ _ bs' Γ' _ _ _ _ _ _ _ ih
  | @masked _ y id' _ bs' Γ' _ _ _ _ ih
  | @held _ y id' _ bs' Γ' _ _ _ _ _ ih
  | @ref _ y id' _ _ bs' Γ' _ _ _ _ _ _ ih =>
    have hy : y ≠ "self" := hns _ List.mem_cons_self
    simp only [locIds, List.nodup_cons] at hnd
    have hlt : n < Γ'.length + 1 := nuOf_lt hn
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt | rfl
    · rw [nuOf_cons_lt hy hlt] at hn
      rw [nameAt_cons_lt hlt]
      by_cases hyx : y = x
      · subst hyx
        simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq,
          Binding.loc.injEq] at hb
        subst hb
        exact absurd (nuOf_mem hn) hnd.1
      · have hyx' : (y == x) = false := by simpa using hyx
        simp only [List.find?_cons, hyx'] at hb
        exact ih (fun b hb' => hns b (List.mem_cons_of_mem _ hb')) hnd.2 hb hn
    · rw [nuOf_top hy, Option.some.injEq] at hn
      subst hn
      by_cases hyx : y = x
      · subst hyx; simp [nameAt]
      · have hyx' : (y == x) = false := by simpa using hyx
        simp only [List.find?_cons, hyx'] at hb
        exact absurd (find_loc_mem hb) hnd.1
  | @cap _ _ y _ _ bs' Γ' _ _ _ _ _ ih
  | @inst _ _ y _ _ bs' Γ' _ _ _ _ _ _ _ _ ih =>
    have hy : y ≠ "self" := hns _ List.mem_cons_self
    by_cases hyx : y = x
    · subst hyx; simp at hb
    · have hyx' : (y == x) = false := by simpa using hyx
      simp only [List.find?_cons, hyx'] at hb
      have hlt : n < Γ'.length + 1 := nuOf_lt hn
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt | rfl
      · rw [nuOf_cons_lt hy hlt] at hn
        rw [nameAt_cons_lt hlt]
        exact ih (fun b hb' => hns b (List.mem_cons_of_mem _ hb')) (by simpa [locIds] using hnd)
          hb hn
      · simp [nuOf, hy] at hn

/-- `killIn` leaves alone the borrows of `Δ` none of which reaches a `bad` node. -/
theorem asg_killIn_none {Δ : W2.Ctx} {bad : W2.Node → Bool}
    (hb : ∀ y r, (y, W2.Entry.ref r) ∈ Δ → (Δ.reach r.os).any bad = false) :
    ∀ {Γ : W2.Ctx}, (∀ e ∈ Γ, e ∈ Δ) → W2.Ctx.killIn Δ bad Γ = some Γ
  | [], _ => rfl
  | (y, e) :: Γ, h => by
    have ih := asg_killIn_none hb (Γ := Γ) fun e' he' => h e' (List.mem_cons_of_mem _ he')
    cases e with
    | ref r => simp [W2.Ctx.killIn, hb y r (h _ List.mem_cons_self), ih]
    | _ => simp [W2.Ctx.killIn, ih]

/-- A context none of whose borrows holds level `n` (named `x`) or its variant: no borrow reaches
either (`Ctx.reachF_ind`). -/
theorem asg_reach_noLv {Γ : W2.Ctx} {x : String} {n : Nat} (hnb : NoBr Γ x)
    (hn : nameAt Γ n = some x) : ∀ y r, (y, W2.Entry.ref r) ∈ Γ →
      (Γ.reach r.os).any (fun o => o == .loc n || o == .variant n none) = false := by
  intro y r hy
  have hP : ∀ y r, (y, W2.Entry.ref r) ∈ Γ → ∀ o ∈ r.os, o ≠ .loc n ∧ o ≠ .variant n none :=
    fun y r hy o ho => ⟨fun e => hnb y r hy n (.inl (e ▸ ho)) hn,
      fun e => hnb y r hy n (.inr (e ▸ ho)) hn⟩
  refine List.any_eq_false.mpr fun o ho e => ?_
  have := KW.Soundness.Ctx.reachF_ind (Γ := Γ) (fun o => o ≠ .loc n ∧ o ≠ .variant n none)
    (fun m r' _ he o ho => by
      obtain ⟨y', hy'⟩ := KW.Soundness.Ctx.ent_mem he
      exact hP y' r' hy' o ho)
    _ r.os (hP y r hy) _ ho
  simp only [Bool.or_eq_true, beq_iff_eq] at e
  exact e.elim this.1 this.2

/-- A change of the guarded set at a local no `loc` constructor names. -/
theorem corrN_G_notin {p : Program} {s : St} {f : Flow} {G G' X : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    {id : Nat} (h : CorrN p s f G X ν cm bs Γ mk) (hid : id ∉ locIds bs)
    (hg : ∀ j, G' j → j ≠ id → G j) : CorrN p s f G' X ν cm bs Γ mk := by
  induction h with
  | nil => exact .nil _
  | loc h1 h2 h3 h4 h5 _ ih =>
    simp only [locIds, List.mem_cons, not_or] at hid
    exact .loc h1 h2 h3 (fun h => h4 (hg _ h (Ne.symm hid.1))) h5 (ih hid.2)
  | masked h1 h2 _ ih =>
    simp only [locIds, List.mem_cons, not_or] at hid; exact .masked h1 h2 (ih hid.2)
  | held h1 h2 h3 _ ih =>
    simp only [locIds, List.mem_cons, not_or] at hid; exact .held h1 h2 h3 (ih hid.2)
  | cap h1 h2 h3 _ ih => simp only [locIds] at hid; exact .cap h1 h2 h3 (ih hid)
  | inst h1 h2 h3 h4 h5 h6 _ ih => simp only [locIds] at hid; exact .inst h1 h2 h3 h4 h5 h6 (ih hid)
  | self h1 h2 _ ih => exact .self h1 h2 (ih hid)
  | selfS h1 h2 h3 _ ih => exact .selfS h1 h2 h3 (ih hid)
  | ref h1 h2 h3 h4 _ ih =>
    simp only [locIds, List.mem_cons, not_or] at hid; exact .ref h1 h2 h3 h4 (ih hid.2)

/-- A change of the guarded set at a borrow local: `Corr` reads the guarded set only at owned
locals (`CorrN.loc`). -/
theorem corrN_G_ref {p : Program} {s : St} {f : Flow} {G G' X : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    {x : String} {id : Nat} {r : W2.RefE} (h : CorrN p s f G X ν cm bs Γ mk)
    (hnd : (locIds bs).Nodup) (hx : x ≠ "self")
    (hb : (bs.find? (·.1 == x)).map (·.2) = some (.loc id)) (hf : Γ.find x = some (.ref r))
    (hg : ∀ j, G' j → j ≠ id → G j) : CorrN p s f G' X ν cm bs Γ mk := by
  induction h with
  | nil => simp at hb
  | @loc _ y id' _ _ _ _ _ h1 h2 h3 h4 h5 hrest ih =>
    simp only [locIds, List.nodup_cons] at hnd
    by_cases hy : y = x
    · subst hy; simp [W2.Ctx.find] at hf
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      have hid : id' ≠ id := by intro e; subst e; exact hnd.1 (find_loc_mem hb)
      exact .loc h1 h2 h3 (fun h => h4 (hg _ h hid)) h5
        (ih hnd.2 hb (by simpa [W2.Ctx.find, hyx] using hf))
  | @masked _ y _ _ _ _ _ h1 h2 hrest ih =>
    simp only [locIds, List.nodup_cons] at hnd
    by_cases hy : y = x
    · subst hy; simp [W2.Ctx.find] at hf
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      exact .masked h1 h2 (ih hnd.2 hb (by simpa [W2.Ctx.find, hyx] using hf))
  | @held _ y _ _ _ _ _ h1 h2 h3 hrest ih =>
    simp only [locIds, List.nodup_cons] at hnd
    by_cases hy : y = x
    · subst hy; simp [W2.Ctx.find] at hf
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      exact .held h1 h2 h3 (ih hnd.2 hb (by simpa [W2.Ctx.find, hyx] using hf))
  | @cap _ _ y _ _ _ _ _ h1 h2 h3 hrest ih =>
    simp only [locIds] at hnd
    by_cases hy : y = x
    · subst hy; simp at hb
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      exact .cap h1 h2 h3 (ih hnd hb (by simpa [W2.Ctx.find, hyx] using hf))
  | @inst _ _ y _ _ _ _ _ h1 h2 h3 h4 h5 h6 hrest ih =>
    simp only [locIds] at hnd
    by_cases hy : y = x
    · subst hy; simp at hb
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      exact .inst h1 h2 h3 h4 h5 h6 (ih hnd hb (by simpa [W2.Ctx.find, hyx] using hf))
  | self h1 h2 hrest ih =>
    have hsx : ("self" == x) = false := by simp; exact fun h => hx h.symm
    exact .self h1 h2 (ih hnd hb (by rw [ctx_find_cons_ne hsx] at hf; exact hf))
  | selfS h1 h2 h3 hrest ih =>
    have hsx : ("self" == x) = false := by simp; exact fun h => hx h.symm
    exact .selfS h1 h2 h3 (ih hnd hb (by rw [ctx_find_cons_ne hsx] at hf; exact hf))
  | @ref _ y id' _ _ _ _ _ h1 h2 h3 h4 hrest ih =>
    simp only [locIds, List.nodup_cons] at hnd
    by_cases hy : y = x
    · subst hy
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq,
        Binding.loc.injEq] at hb
      subst hb
      exact .ref h1 h2 h3 h4 (corrN_G_notin hrest hnd.1 hg)
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      exact .ref h1 h2 h3 h4 (ih hnd.2 hb (by simpa [W2.Ctx.find, hyx] using hf))

/-- `setOs` keeps the borrow it re-origins where `find` sees it. -/
theorem setOs_find_ref : ∀ {Γ : W2.Ctx} {x : String} {os : List W2.Node} {r : W2.RefE},
    Γ.find x = some (.ref r) → (Γ.setOs x os).find x = some (.ref { r with os := os })
  | [], _, _, _, h => by simp [W2.Ctx.find] at h
  | (y, e) :: Γ, x, os, r, h => by
    simp only [W2.Ctx.find] at h
    simp only [W2.Ctx.setOs]
    split at h
    · rename_i hy; cases h; simp [hy, W2.Ctx.find]
    · rename_i hy; simp only [hy, W2.Ctx.find, Bool.false_eq_true, ite_false]
      exact setOs_find_ref h

set_option maxHeartbeats 4000000 in
theorem simK_assign (hE : SimE p C n) : ∀ (l : Nat) (x : String) (rhs : Expr),
    3 * wd (.assign l (.var x) rhs) < n + 2 →
    SimAt p C (Check.chkKind (n + 1)) (.assign l (.var x) rhs)
      (n + 1 + 1 - 3 * wd (.assign l (.var x) rhs)) := by
  intro l x rhs hk s Γ cm mk hw hsyn hai hv hasg hgi hi hgh
  have hkx : 3 * wd rhs < n := by simp only [wd] at hk; omega
  simp only [codeS1, Bool.and_eq_true] at hw
  have hx : x ≠ "self" := by simpa using hw.1.1.1
  have hc1 : codeS1 rhs = true := hw.1.1.2
  have hcons : (W4.consumes rhs).contains x = false := by simpa using hw.1.2
  have hbor : (borrowsOf rhs).contains x = false := by simpa using hw.2
  have hair : W4.argsIn (W4.sigOf p) rhs = true := by simpa [W4.argsIn] using hai
  have hfr : ∀ y ∈ W2.fv rhs, y ∈ W2.fv (.assign l (.var x) rhs) := fun y hy => by
    rw [asg_fv]; exact List.mem_cons_of_mem _ hy
  have hxm : x ∈ asgs (.assign l (.var x) rhs) := by simp [asgs]
  rw [chkKind_assign_var]
  qs_bindc; apply qs_prog; intro _ _
  rw [hi.prog]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => fr_asgTail _ _ _ _ _)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => qs_mono (hE rhs hkx s1 Γ cm mk hc1
      (by simpa [synOK] using hsyn) hair (hv.sub hfr)
      (hasg.sub fun y hy => by simp [asgs]; exact .inr hy)
      (GImm.st (hgi.sub (fun h => by simpa [hasGuard] using h)
          (fun h => by simpa [bfree] using h)
          (fun h => by simpa [Check.takesPayload, Check.takesPayload.go] using h))
        h1.guards h1.clause)
      (h1.inv hi) (hgh.ctlS h1.ctl (by gfuel) (fun h => by simpa [noGuard] using h)))
      fun i s2 ⟨o, ho, hp, haa⟩ s3 h3 _ _ => ?_)
  have harr : noGuard (.assign l (.var x) rhs) = true → SeqArrOk p s o.arr := fun h =>
    seq_arrOk_pre (h1.ctl (p := p)) (haa (by simpa [noGuard] using h))
  have hp' : Post p C s Γ cm mk o i s3 := (PostE.pre h1 hp).post h3
  have hw3 := hp'.winv
  have hb3 : binds s3.ctx = binds s.ctx := by unfold binds; rw [hp'.ctl.scopes]
  refine qs_assignTail hw3 fun s4 hr vos hos id hb hexp hnd s5 h5 => ?_
  have hw4 := hr.winv hw3
  have hb4 : binds s4.ctx = binds s.ctx := hr.binds.trans hb3
  have hid := find_loc_mem hb
  have hid3 : id ∈ locIds (binds s3.ctx) := by rw [← hr.binds]; exact hid
  have hc' : Ctl p s3 (asgW s5 id l { i with origins := vos }) :=
    (hr.ctl hw3).trans (asgSt_ctl hw4 hid h5)
  have hw' := asgSt_winv (l := l) (i := { i with origins := vos }) hw4 hid h5
  have hab' : (asgW s5 id l { i with origins := vos }).aborted = s3.aborted :=
    (asgSt_aborted h5).trans hr.aborted
  have hid4 : id < s3.ctx.locals.size := hw3.bindSz id hid3
  by_cases hn : o.ty = .never
  · refine ⟨⟨.never, o.ctx, o.arr, []⟩, by simp [W2.chk, ho, hn], ?_, harr⟩
    exact hp'.asg hc' hw' hab' hc'.locals hc'.clause hc'.frame rfl (EffLe.refl _)
      (fun h => absurd rfl h)
  obtain ⟨hc, hdead, hty, ⟨htw, hlv⟩, hφ⟩ := hp'.ok hn
  replace hc := hc.seqNil
  have hb' : ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) := hb4 ▸ hb
  have hv' := seq_vis_gle (KW.Soundness.chk_gle' rhs ho).1 hv (fun _ h => h)
  obtain ⟨hm, hnh, hnc, hmuv⟩ := hv' x (by rw [asg_fv]; exact List.mem_cons_self)
  have hnm := chk_noMv rhs hc1 hcons (hasg x hxm).1 ho
  -- no borrow check₂ leaves holds a level of `x` (`chk_noBrO`), so the write's fresh generation
  -- (weir's `asgGen`, where `x` is unowned) renames no origin φ reads
  have hnb := (chk_noBrO hi.frag.frag rhs hc1 hair hbor hi.corr.bnd (hasg x hxm).2 ho).1
  have hget4 : s4.flow.get id = s3.flow.get id := hr.own id hid4
  have hloc4 : s4.ctx.locals.getD id default = s3.ctx.locals.getD id default := hr.ext.getD hid4
  -- the write keeps other bound locals dead: a dead holder's witness is an unbound `.var` local,
  -- which the write neither renames (`RenewSt.orig` keeps non-loan, non-variant origins) nor
  -- re-owns (only `id` is)
  have hdH : ∀ j ∈ locIds (binds s.ctx), j ≠ id →
      DeadH p s3 s3.flow j → DeadH p s3 (asgW s5 id l { i with origins := vos }).flow j := by
    rintro j hj hji ⟨k, hk, hkj, hks, hku, hkv, hkd⟩
    have hj3 := hw3.bindSz j (hb3 ▸ hj)
    have hki : k ≠ id := fun e => hku (e ▸ hid3)
    have hkk : (s3.ctx.locals.getD k default).kind ≠ .loan ∧
        (s3.ctx.locals.getD k default).kind ≠ .variant := by
      rw [hkv]; exact ⟨nofun, nofun⟩
    refine ⟨k, asgSt_orig_other h5 hji hki (Nat.lt_of_lt_of_le hj3 hr.ext.size)
        (Nat.lt_of_lt_of_le hks hr.ext.size) (by rw [hr.ext.getD hks]; exact hkk)
        (hr.orig j k hj3 hks hk hkk), hkj, hks, hku, hkv, ?_⟩
    unfold DeadF at hkd ⊢
    rw [asgSt_get_other h5 hki (Nat.lt_of_lt_of_le hks hr.ext.size), hr.own k hks]; exact hkd
  have hca : ∀ G : Nat → Prop, Corr p s3 s3.flow G cm (binds s.ctx) o.ctx mk → ¬ G id →
      (∀ t, W2.Ctx.find o.ctx x = some (.loc t true) →
        Corr p s3 (asgW s5 id l { i with origins := vos }).flow G cm (binds s.ctx) o.ctx mk) ∧
      (∀ r os, W2.Ctx.find o.ctx x = some (.ref r) → (∀ n ∈ os, ValNode n) →
        PhiRef s3 (asgW s5 id l { i with origins := vos }).flow (fun _ => False)
          (nuOf (binds s.ctx) o.ctx) id false os →
        Corr p s3 (asgW s5 id l { i with origins := vos }).flow G cm (binds s.ctx)
          (o.ctx.setOs x os) mk) :=
    fun G hcG hng => corr_asg (f' := (asgW s5 id l { i with origins := vos }).flow) hcG
      (LocExt.refl s3) rfl rfl hi.nodup hx
      hb' hm asgW_get_id hng
      (fun e => (hw3.frame id e).2.1 hid3)
      (fun j hj hji => by
        have hj3 := hw3.bindSz j (hb3 ▸ hj)
        rw [asgSt_get_other h5 hji (Nat.lt_of_lt_of_le hj3 hr.ext.size), hr.own j hj3])
      (fun j hj hji y hy hyi hK => by
        have hj3 := hw3.bindSz j (hb3 ▸ hj)
        have hy3 : y < s3.ctx.locals.size ∧ (s3.ctx.locals.getD y default).kind ≠ .loan ∧
            (s3.ctx.locals.getD y default).kind ≠ .variant := by
          rcases hK with hK | ⟨k, hk⟩
          · obtain ⟨h1, -, -, h4⟩ := hw3.frame y hK
            exact ⟨h1, by rw [h4.1]; exact ⟨nofun, nofun⟩⟩
          · have hy' := nuOf_mem hk
            refine ⟨hw3.bindSz y (hb3 ▸ hy'), ?_⟩
            rw [CorrN.kindVar hcG y hy']; exact ⟨nofun, nofun⟩
        exact asgSt_orig_other h5 hji hyi (Nat.lt_of_lt_of_le hj3 hr.ext.size)
          (Nat.lt_of_lt_of_le hy3.1 hr.ext.size) (by rw [hr.ext.getD hy3.1]; exact hy3.2)
          (hr.orig j y hj3 hy3.1 hy hy3.2)) hdH
      (fun y r hy n hn hν => hnb y r hy n hn (nameAt_of_nuOf hcG hi.noself hi.nodup hb' hν))
      fun j l' hl' hk' => by
        have hj3 : j < s3.ctx.locals.size := (Array.getElem?_eq_some_iff.mp hl').1
        have hji : j ≠ id := fun e => by
          subst e
          have := CorrN.kindVar hcG _ (find_loc_mem hb')
          rw [Array.getD_eq_getD_getElem?, hl'] at this
          simp [hk'] at this
        rw [asgSt_get_other h5 hji (Nat.lt_of_lt_of_le hj3 hr.ext.size), hr.own j hj3]
  have hG : ∀ j, Guarded (asgW s5 id l { i with origins := vos }) j → Guarded s3 j :=
    fun j ⟨g, hg, h⟩ =>
    ⟨g, by rw [hc'.guards] at hg; exact hg, h⟩
  have fin : ∀ Γk, Corr p s3 (asgW s5 id l { i with origins := vos }).flow (Guarded s3) cm
      (binds s.ctx) Γk mk →
      Post p C s Γ cm mk ⟨.unit, Γk, o.arr, []⟩ { ty := .unit, eff := i.eff }
        (asgW s5 id l { i with origins := vos }) :=
    fun Γk hck => hp'.asg hc' hw' hab' hc'.locals hc'.clause hc'.frame rfl (EffLe.refl _)
      (fun _ => ⟨corr_G hG (corr_ext hc'.locals hc'.clause hc'.frame hck (fun _ _ hj => by
          rw [seq_ctl_binds hc']; exact hj) hc'.hdr),
        ((asgSt_dead h5).trans hr.dead).trans hdead, rfl, ⟨rfl, by simp⟩, PhiVal.nil⟩)
  have hloc := hexp
  rcases corr_find_loc hc hx hb' with ⟨t, hlo, hcase⟩ | ⟨r, hf, hrl, hr', -⟩
  · rcases hcase with ⟨hm', -⟩ | ⟨-, ⟨o', hf, hown, hng, -⟩ | ⟨hf, -⟩⟩
    · rw [hm] at hm'; cases hm'
    · have htl : tyL t := by obtain ⟨_, _, _, _, h⟩ := hlo; exact h
      have htw2 : W2.tyW2 t = true := tyL_w2 htl fun T kd e => by subst e; exact hnc T kd o' hf
      have ho' : o' = true := by
        cases o'
        · exact absurd rfl (hnm _ (asg_find_mem hf) rfl t)
        · rfl
      subst ho'
      rw [hloc4, (LocOK.getD hlo).1, hty] at hloc
      have het : t = o.ty := seq_expect_of htw htw2 hloc
      subst het
      have hmd : W2.md p o.ty = false := by
        cases e : W2.md p o.ty
        · rfl
        · exact absurd ⟨by rw [hget4]; exact hown.2 e rfl,
            by rw [hloc4, (LocOK.getD hlo).1, ← md_of p _ htl]; exact e⟩ hnd
      obtain ⟨nl, hnl⟩ := lvl_of_find hf
      -- no borrow holds `x` or its variant (`chk_noBrO`), so the write kills none
      have hret : o.ctx.written nl = some o.ctx := by
        unfold W2.Ctx.written W2.Ctx.kill
        exact asg_killIn_none (fun y r hy => asg_reach_noLv hnb (nameAt_of_lvl hnl) y r hy)
          fun _ h => h
      refine ⟨⟨.unit, o.ctx, o.arr, []⟩, by simp [W2.chk, ho, hn, hnl, hf, hmd, hret], fin _ ?_,
        harr⟩
      exact (hca _ hc hng).1 _ hf
    · exact absurd hf (hnh _)
  · have hmu := hmuv (by simp [Check.nonDerefNames, Check.placeVar]) r hf
    have hrl := hrl.ok hmu
    obtain ⟨hrt, hrk⟩ := RefLocOK.getD hrl
    rw [hloc4, hrt, hty] at hloc
    obtain ⟨-, -, -, -, hrf, hw4'⟩ := hrl
    have het : r.ty = o.ty := seq_expect_of4 htw hw4' hloc
    obtain ⟨nl, hnl⟩ := lvl_of_find hf
    -- no borrow holds `x` (`chk_noBrO`), so the reassignment kills none
    have hkl : (o.ctx.kill fun nd => nd == .loc nl) = some o.ctx := by
      unfold W2.Ctx.kill
      refine asg_killIn_none (fun y r' hy => List.any_eq_false.mpr fun o' ho' e => ?_) fun _ h => h
      have := asg_reach_noLv hnb (nameAt_of_lvl hnl) y r' hy
      rw [List.any_eq_false] at this
      exact this o' ho' (by simp only [beq_iff_eq] at e; simp [e])
    -- the value is stored with what the write left it holding: φ's nodes, kept (decision 10791)
    have hφ' : PhiVal s3 (nuOf (binds s.ctx) o.ctx) vos o.ty o.os :=
      hφ.osKeep hos
        (fun fr hK => by
          obtain ⟨h1, -, -, h4⟩ := hw3.frame fr hK
          exact ⟨h1, by rw [h4.1]; exact ⟨nofun, nofun⟩⟩)
        (fun n j hk => by
          have hy' := nuOf_mem hk
          exact ⟨hw3.bindSz j (hb3 ▸ hy'), by rw [CorrN.kindVar hc j hy']; exact ⟨nofun, nofun⟩⟩)
    refine ⟨⟨.unit, o.ctx.setOs x o.os, o.arr, []⟩,
      by simp [W2.chk, ho, hn, hnl, hf, hmu, hr'.2, het, hkl], fin _ ?_, harr⟩
    -- the guarded set is read only at owned locals: the borrow local `x` leaves it
    have hck := (hca (fun j => Guarded s3 j ∧ j ≠ id) (corr_G (fun _ h => h.1) hc)
      (fun h => h.2 rfl)).2 r o.os hf hlv (PhiRef.of_phiVal hφ' (het ▸ hrf) asgW_orig_id
        fun hs => by simpa [ValNode] using hlv _ hs)
    unfold Corr at hck ⊢
    exact corrN_G_ref hck hi.nodup hx hb' (setOs_find_ref hf) fun j h hj => ⟨h, hj⟩

end

end KW.Refine
