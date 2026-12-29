/-
The S covering lemma at every fuel up to weir's (`scov_fuel`), by induction on fuel as
`all_fuel`, with the frame statements (`Ctl*`) of `all_fuel` for the states between operands.
-/
module

public import KW.Refine.ConsSWith
public import KW.Refine.ConsSMatchRef
public import KW.Refine.SimAll

@[expose] public section

namespace KW.Refine
open KW.Check (St Summary)

/-- Every S covering statement at fuel `n`. -/
structure SCovAll (p : Program) (K : List (Check.Inst × Summary)) (n : Nat) : Prop where
  e : SCovE p K n
  k : SCovK p K n
  b : SCovB p K n
  c : SCovCh p K n
  a : SCovA p K n

section
variable {p : Program} {C : W2.Cert} {K : List (Check.Inst × Summary)}

theorem scov_zero : SCovAll p K 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e h; have := wd_pos e; omega
  · intro e h; have := wd_pos e; omega
  · intro e h; omega
  · intro e blk h; omega
  · intro ts args extra line s h; omega

theorem scovK_succ (hP : CovP p K) {n : Nat} (hcs : ∀ m ≤ n, All p C m) (h : ∀ m ≤ n, SCovAll p K m) :
    SCovK p K (n + 1) := by
  have hc := hcs n (Nat.le_refl n)
  have hn := h n (Nat.le_refl n)
  intro e hd
  cases e with
  | unit l => exact scov_nil (by simp [suses])
  | int l v => exact scov_nil (by simp [suses])
  | bool l v => exact scov_nil (by simp [suses])
  | str l v => exact scov_nil (by simp [suses])
  | coin l => exact scov_nil (by simp [suses])
  | structLit l x => exact scov_nil (by simp [suses])
  | read l q => exact scov_nil (by simp [suses])
  | destroy l x => exact scov_nil (by simp [suses])
  | discard l x => exact scov_nil (by simp [suses])
  | forget l x => exact scov_nil (by simp [suses])
  | event l x => exact scovK_event hn.e l x hd
  | bin l op a b => exact scovK_bin hc.ctlE hn.e l op a b hd
  | seq l a b => exact scovK_seq hc.ctlE hn.e hn.c l a b hd
  | onAbort l x g => exact scovK_onAbort hc.ctlB hn.b hn.e l x g hd
  | abort l v => exact scovK_abort hn.e l v hd
  | let_ l x ann a b => exact scovK_let hc.ctlE hc.ctlC hn.e hn.c l x ann a b hd
  | if_ l c t e => exact scovK_if hc.ctlE hn.e hc.ctlB hn.b l c t e hd
  | call l f ts cs args => exact scovK_call hP hc.ctlA hn.a l f ts cs args hd
  | perform l c op args => exact scovK_perform hc.ctlA hn.a l c op args hd
  | with_ l c hn' cs args body =>
    exact scovK_with hP n (fun m hm => (hcs m hm).ctlA) (fun m hm => (h m hm).a) (fun m hm => (h m hm).b)
      l c hn' cs args body hd
  | match_ l b x pats bodies =>
    cases b with
    | none => exact scovK_match_arms hc.ctlE hn.e hc.ctlB hn.b l x pats bodies hd
    | some b =>
      cases b with
      | false => exact scovK_matchRef hc.ctlB hn.b l x pats bodies hd
      | true => exact scovK_matchMut hc.ctlE hc.ctlB hn.e hn.b l x pats bodies hd
  | variant l v bare args => exact scovK_variant hc.ctlE hn.e l v bare args hd
  | resume l k v => exact scovK_resume hn.e l k v hd
  | cancel l k => exact scovK_cancel l k
  | assign l q rhs =>
    cases q with
    | var x => exact scovK_assign hc.ctlE hn.e l x rhs hd
    | deref q =>
      cases q with
      | var b => exact scovK_asgDeref hc.ctlE hc.ctlB hn.e hn.b l b rhs hd
      | _ => intro s h1; simp [codeT, codeS1] at h1
    | _ => intro s h1; simp [codeT, codeS1] at h1
  | borrow l q =>
    cases q with
    | var x => exact scovK_borrow l x
    | _ => intro s h1; simp [codeT, codeS1] at h1
  | _ => intro s h1; simp [codeT, codeS1] at h1

theorem scov_succ (hP : CovP p K) {n : Nat} (hcs : ∀ m ≤ n, All p C m) (h : ∀ m ≤ n, SCovAll p K m) :
    SCovAll p K (n + 1) := by
  have hc := hcs n (Nat.le_refl n)
  have hn := h n (Nat.le_refl n)
  have hC : SCovCh p K (n + 1) := by
    cases n with
    | zero => exact scovC_one
    | succ m => exact scovC_succ (h m (by omega)).k
  exact ⟨scovE_succ hn.k, scovK_succ hP hcs h, scovB_succ hn.e, hC, scovA_succ hc.ctlE hn.e⟩

end

/-- The S covering statements at every fuel up to weir's. -/
theorem scov_fuel {p : Program} {K : List (Check.Inst × Summary)} (hP : CovP p K) :
    ∀ n ≤ Check.fuel, SCovAll p K n := by
  have : ∀ n ≤ Check.fuel, ∀ m ≤ n, SCovAll p K m := by
    intro n
    induction n with
    | zero => intro _ m hm; rw [Nat.le_zero.mp hm]; exact scov_zero
    | succ n ih =>
      intro hn m hm
      rcases Nat.lt_or_ge m (n + 1) with h | h
      · exact ih (by omega) m (Nat.lt_succ_iff.mp h)
      · rw [Nat.le_antisymm hm h]
        exact scov_succ hP (fun k hk => all_fuel (C := {}) k (by omega)) (ih (by omega))
  exact fun n hn => this n hn n (Nat.le_refl n)

end KW.Refine
