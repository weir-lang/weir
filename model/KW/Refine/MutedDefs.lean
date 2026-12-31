/-
Every run of `KW.Check` on a W₂ or W₃ program, muted or not, keeps the types it handles free of
`ref`/`queue` and of the error type inside a `cont` (`mut_ok`), and the answer types handlers fix
free of the error type (`MI`, `PS`); so the summaries every round computes satisfy `AnswersOK`.
A function body may borrow a local of the error type (`&x`, S1b): it runs in the mode `weak`,
where a shared borrow may carry the error type (`mut_wk`), no clause is entered and no answer
probe is under way; handler and drop-glue units, whose code is `bfree`, run `outer`, and
`clauseWithTy`'s probe `probe` (`Md`). A clause body that borrows (`clauseB`, decision 3520) runs
in a mode `cl` of its own between the clause's entry and its restore (`PSX`): its variables may
carry the error type behind a borrow but no `R` along a chain of borrows (`noAnsR`; the answer
node, which no name binds, has the `with` type, `R` in the probe: `okl`, `varScopes`), and it
holds no `resume` and no `on_abort` (`MC`), so `answerMeets` meets no `R` there; a `fallible`
one's `abort` may record a value of the error type behind a borrow, which `chkClause` does not
take as the clause's abort type (decision 3750: `MI.abortTys`). A suspending clause's body that borrows
(a `match &*o`, S3, decision 3521) runs in a mode `sus` (no guard): a payload binder of an arm may
be `&err` (a pattern naming no variant, or more binders than payloads), a local the scope has left
once the arm ends, so `MI` keeps what each name is bound to (`ScpOK`) beside every local's type
(`okmL`); each arm runs in a mode `arm` that tracks its scopes' depth, so its end restores them.
-/
module

public import Lean.Elab.Tactic
public import KW.Refine.Atom
public import KW.Refine.Lawful
public import KW.Refine.FragFacts

@[expose] public section

namespace KW.Refine
open KW.Check

/-- No `R` along a chain of borrows: what a read through borrow locals of a clause body that
borrows may give (decision 3520). -/
def noAnsR : CTy → Bool
  | .answer _ => false
  | .ref t | .refMut t => noAnsR t
  | _ => true

/-- No queue type at the top; a borrow (a borrow parameter's type, a `match &mut` binder's, decision
3522) or a continuation (a `cont k` binder's type) of a `mut_ok` type without the error type, and
a borrow or box of one that is not `R`. -/
def mut_ok : CTy → Bool
  | .queue .. => false
  | .ref t | .refMut t => mut_ok t && !t.hasErr && !t.isAnswer
  | .cont t _ => mut_ok t && !t.hasErr
  | .box t => mut_ok t && !t.hasErr && !t.isAnswer
  | .rref _ t | .rbox _ t => mut_ok t && !t.hasErr && !t.isAnswer
  | .tracked .. | .pool .. | .gen .. | .cons .. => false
  | _ => true

theorem mut_ok_hasErr {t : CTy} (h : mut_ok t = true) (he : t ≠ .err) : t.hasErr = false := by
  cases t <;> simp_all [mut_ok, CTy.hasErr]

/-- `mut_ok` but for a borrow, which may carry the error type (`&x` of a local of the error type,
S1b; `match &mut x`'s binders, decision 3522). -/
def mut_wk : CTy → Bool
  | .ref t | .refMut t => mut_wk t
  | t => mut_ok t

theorem mut_wk_of_ok {t : CTy} (h : mut_ok t = true) : mut_wk t = true := by
  induction t with
  | ref u ih =>
    simp only [mut_ok, Bool.and_eq_true] at h
    simp only [mut_wk]; exact ih h.1.1
  | refMut u ih =>
    simp only [mut_ok, Bool.and_eq_true] at h
    simp only [mut_wk]; exact ih h.1.1
  | _ => simpa [mut_wk] using h

theorem noAnsR_isAnswer {t : CTy} (h : noAnsR t = true) : t.isAnswer = false := by
  cases t <;> simp_all [noAnsR, CTy.isAnswer]

theorem noAnsR_of_ok {t : CTy} (h : mut_ok t = true) (ha : t.isAnswer = false) : noAnsR t = true := by
  induction t with
  | ref u ih | refMut u ih =>
    simp only [mut_ok, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ih h.1.1 h.2
  | answer k => simp [CTy.isAnswer] at ha
  | _ => rfl

/-- A borrow chain without `R` and without the error type is `mut_ok`. -/
theorem mut_ok_of_wk {t : CTy} (h : mut_wk t = true) (hn : noAnsR t = true) (he : t.hasErr = false) :
    mut_ok t = true := by
  induction t with
  | ref u ih | refMut u ih =>
    simp only [mut_wk] at h
    simp only [noAnsR] at hn
    simp only [CTy.hasErr] at he
    simp [mut_ok, ih h hn he, he, noAnsR_isAnswer hn]
  | answer k => simp [noAnsR] at hn
  | _ => simpa [mut_wk] using h

/-- No `R` behind a shared borrow and the referent `mut_ok`, the error type allowed: the type of a
payload binder of `match &*o` (`.ref raw`, `raw` the error type where the pattern names no
variant or more binders than the variant has payloads), or a `mut_ok` type. -/
def mut_rk : CTy → Bool
  | .ref t => mut_ok t && !t.isAnswer
  | t => mut_ok t

theorem mut_rk_of_ok {t : CTy} (h : mut_ok t = true) : mut_rk t = true := by
  cases t <;> simp_all [mut_rk, mut_ok]

/-- The checker's modes (S1b): a function body (`weak`), a handler or drop-glue unit (`outer`),
`clauseWithTy`'s probe (`probe`), a clause body that borrows (`cl pr`, decision 3520: within the
probe when `pr`); a suspending clause's body that borrows (`sus pr`, S3, decision 3521), and an
arm of its `match &*o` binding `bs` (`arm pr bs d L`): its scopes are `L` deep, the `d` outermost
the suspending body's, whose names are bound to `mut_ok` locals (`ScpOK`). -/
inductive Md | weak | outer | probe | cl (pr : Bool) | sus (pr : Bool)
  | arm (pr : Bool) (bs : List String) (d L : Nat)
  deriving DecidableEq

/-- The modes whose code is `bfree`. -/
def Md.strict : Md → Bool
  | .outer | .probe => true
  | _ => false

/-- A clause body that borrows. -/
def Md.isCl : Md → Bool
  | .cl .. => true
  | _ => false

/-- A suspending clause's body that borrows (S3). -/
def Md.isSus : Md → Bool
  | .sus _ => true
  | _ => false

/-- An arm of `match &*o` in a suspending clause's body (S3). -/
def Md.isArm : Md → Bool
  | .arm .. => true
  | _ => false

/-- The modes that track what names are bound to (S3). -/
def Md.scp : Md → Bool
  | .sus _ | .arm .. => true
  | _ => false

/-- The modes guards may be in force in (none in a clause body that borrows). -/
def Md.gok : Md → Bool
  | .weak | .outer | .probe => true
  | _ => false

/-- The modes where a shared borrow of a kept type is kept. -/
def Md.wk : Md → Bool
  | .weak | .cl .. => true
  | _ => false

/-- A payload binder of the arm of `match &*o` the mode is in, which may be bound to a borrow of
the error type. -/
def Md.bad : Md → String → Bool
  | .arm _ bs _ _, x => bs.contains x
  | _, _ => false

/-- The binders of the arm of `match &*o` the mode is in. -/
def Md.armBs : Md → Option (List String)
  | .arm _ bs _ _ => some bs
  | _ => none

/-- Within `clauseWithTy`'s probe, where `answerMeets` may fix the hint. -/
def Md.hinted : Md → Bool
  | .probe => true
  | .cl pr => pr
  | .sus pr => pr
  | .arm pr .. => pr
  | _ => false

/-- The types a mode keeps. -/
def okm : Md → CTy → Bool
  | .weak, t => mut_wk t
  | .cl .., t => mut_wk t && noAnsR t
  | _, t => mut_ok t

/-- The types a mode keeps of every local: in a mode that tracks what names are bound to, a
local may be a payload binder of an arm left (`mut_rk`). -/
def okmL : Md → CTy → Bool
  | .sus _, t | .arm .., t => mut_rk t
  | md, t => okm md t

theorem okmL_of_okm {md : Md} {t : CTy} (h : okm md t = true) : okmL md t = true := by
  cases md <;> first | exact h | exact mut_rk_of_ok h

theorem okm_of_okmL {md : Md} (hs : md.scp = false) {t : CTy} (h : okmL md t = true) :
    okm md t = true := by
  cases md <;> first | exact h | simp [Md.scp] at hs

theorem okm_of_ok (md : Md) {t : CTy} (h : mut_ok t = true) (ha : t.isAnswer = false) :
    okm md t = true := by
  cases md
  · exact mut_wk_of_ok h
  · exact h
  · exact h
  · simp [okm, mut_wk_of_ok h, noAnsR_of_ok h ha]
  all_goals exact h

/-- A type the muted modes keep names no tracked or pool owner or `Gen` handle (S6 R6a), so
`CTy.join`'s owner-bound arm never fires on it. -/
theorem mut_ok_ownedIn {t : CTy} (h : mut_ok t = true) : t.ownedIn = false := by
  induction t <;> simp_all [mut_ok, CTy.ownedIn]

theorem mut_wk_ownedIn {t : CTy} (h : mut_wk t = true) : t.ownedIn = false := by
  induction t with
  | ref u ih => simp only [mut_wk] at h; simp only [CTy.ownedIn]; exact ih h
  | refMut u ih => simp only [mut_wk] at h; simp only [CTy.ownedIn]; exact ih h
  | _ => exact mut_ok_ownedIn (by simpa [mut_wk] using h)

theorem okm_ownedIn {md : Md} {t : CTy} (h : okm md t = true) : t.ownedIn = false := by
  cases md <;> simp only [okm, Bool.and_eq_true] at h <;>
    first | exact mut_wk_ownedIn h | exact mut_wk_ownedIn h.1 | exact mut_ok_ownedIn h

theorem okm_of_ok' {md : Md} (hmd : md.isCl = false) {t : CTy} (h : mut_ok t = true) :
    okm md t = true := by
  cases md
  · exact mut_wk_of_ok h
  · exact h
  · exact h
  · simp [Md.isCl] at hmd
  all_goals exact h

theorem okm_strict {md : Md} (h : md.strict = true) {t : CTy} (ht : okm md t = true) : mut_ok t = true := by
  cases md <;> first | exact ht | simp [Md.strict] at h

/-- A mode that tracks what names are bound to keeps `mut_ok` types. -/
theorem okm_scp {md : Md} (h : md.scp = true) {t : CTy} (ht : okm md t = true) : mut_ok t = true := by
  cases md <;> first | exact ht | simp [Md.scp] at h

theorem okm_cont {md : Md} {u : CTy} {k : Kind} (h : okm md (.cont u k) = true) :
    mut_ok u = true ∧ u.hasErr = false := by
  cases md <;> simpa [okm, mut_wk, mut_ok, noAnsR] using h

theorem okmL_cont {md : Md} {u : CTy} {k : Kind} (h : okmL md (.cont u k) = true) :
    mut_ok u = true ∧ u.hasErr = false := by
  cases md <;> simpa [okmL, okm, mut_rk, mut_wk, mut_ok, noAnsR] using h

/-- A local a mode keeps: of a type the mode keeps of every local (`okmL`), or a node no name
binds (not a `var`) of a `mut_ok` type: the answer node of a clause body that borrows is typed by
the clause's `with` type, `R` in `clauseWithTy`'s probe (decision 3662). -/
def okl (md : Md) (l : Local) : Prop := okmL md l.ty = true ∨ (l.kind ≠ .var ∧ mut_ok l.ty = true)

/-- Every name a scope binds to a local binds a variable (`declare`). -/
abbrev varScopes (c : Ctx) : Prop :=
  ∀ sc ∈ c.scopes, ∀ x id, (x, Binding.loc id) ∈ sc → ∃ l, c.locals[id]? = some l ∧ l.kind = .var

/-- The locals a mode keeps; in a clause body that borrows, the names bind variables. -/
abbrev mutLocals (md : Md) (c : Ctx) : Prop :=
  (∀ l ∈ c.locals, okl md l) ∧ (md.isCl = true → varScopes c)

/-- Between two modes that track what names are bound to (`sus`, `arm`): the same locals. -/
theorem mutLocals_scp {md md' : Md} {c : Ctx} (h : mutLocals md c) (hs : md.scp = true)
    (hs' : md'.scp = true) (c' : Ctx) (hl : c'.locals = c.locals) : mutLocals md' c' := by
  have he : okmL md = okmL md' := by
    cases md <;> cases md' <;> first | rfl | simp [Md.scp] at hs hs'
  have hc : md'.isCl = false := by cases md' <;> first | rfl | simp [Md.scp] at hs'
  refine ⟨fun l hl' => ?_, fun h' => absurd h' (by simp [hc])⟩
  rw [hl] at hl'
  have := h.1 l hl'
  unfold okl at this ⊢
  rwa [← he]

theorem okl_of_okm {md : Md} {l : Local} (h : okm md l.ty = true) : okl md l := .inl (okmL_of_okm h)

theorem okl_of_okmL {md : Md} {l : Local} (h : okmL md l.ty = true) : okl md l := .inl h

/-- A variable, or any local outside a clause body that borrows, has a type the mode keeps of
every local. -/
theorem okl_okmL {md : Md} {l : Local} (h : okl md l) (hv : md.isCl = false ∨ l.kind = .var) :
    okmL md l.ty = true := by
  rcases h with h | ⟨hk, h⟩
  · exact h
  · rcases hv with hv | hv
    · exact okmL_of_okm (okm_of_ok' hv h)
    · exact absurd hv hk

/-- … and outside the modes that track what names are bound to, a type the mode keeps. -/
theorem okl_okm {md : Md} {l : Local} (h : okl md l) (hv : md.isCl = false ∨ l.kind = .var)
    (hs : md.scp = false) : okm md l.ty = true :=
  okm_of_okmL hs (okl_okmL h hv)

theorem okl_cont {md : Md} {l : Local} {u : CTy} {k : Kind} (h : okl md l) (ht : l.ty = .cont u k) :
    mut_ok u = true ∧ u.hasErr = false := by
  rcases h with h | ⟨-, h⟩
  · rw [ht] at h; exact okmL_cont h
  · rw [ht] at h; simpa [mut_ok] using h

/-- Summaries whose fixed answers are `mut_ok`, not the error type, not `!` and not `R`. -/
def mut_known (K : List (Check.Inst × Summary)) : Prop :=
  ∀ x ∈ K, ∀ hi, x.2.handler = some hi → ∀ t, hi.answer = .fixed t →
    mut_ok t = true ∧ t ≠ .err ∧ t ≠ .never ∧ t.isAnswer = false

/-- A `resume` value in an arm of `match &*o` binding `bs`: a literal, or a name no binder is. -/
def valC (bs : List String) : Expr → Bool
  | .read _ (.var y) => !bs.contains y
  | .unit _ | .int .. | .bool .. => true
  | _ => false

/-- The code of an arm of `match &*o` binding `bs` (S3, `armS`): deref reads, bound by `let` or
dropped, ending in `resume k(v)` or `cancel k` of a `k` and a `v` no binder is. -/
def armC (bs : List String) : Expr → Bool
  | .resume _ k v => !bs.contains k && valC bs v && armC bs v
  | .cancel _ k => !bs.contains k
  | .let_ _ _ ann a b => ann.all W2.tyW2 && derefRead a && armC bs a && armC bs b
  | .seq _ a b => armNT a && armC bs a && armC bs b
  | .unit _ | .int .. | .bool .. => true
  | .read _ (.var y) => !bs.contains y
  | .read _ (.deref q) => derefVar q
  | _ => false

def armCL (bs : List String) : List Expr → Bool
  | [] => true
  | e :: es => armC bs e && armCL bs es

/-- The arms of a `match &*o`, each `armC` of its pattern's binders. -/
def armCs : List Pat → List Expr → Bool
  | pat :: pats, b :: bodies => armC (pat.binders.map (·.1)) b && armCs pats bodies
  | _, _ => true

mutual
/-- The code of a suspending clause's body that borrows (S3): `bfree` but for a `match &*o` of a
borrow local whose arms are `armC`, and no `on_abort`. -/
def bfreeS : Expr → Bool
  | .borrow .. | .borrowMut .. | .onAbort .. => false
  | .match_ _ (some false) (.read _ (.deref (.var o))) pats bodies =>
    o != "self" && pats.length == bodies.length && armCs pats bodies
  | .match_ _ (some _) .. => false
  | .assign _ _ e | .event _ e | .abort _ e | .resume _ _ e | .project _ e _ | .new _ _ e => bfreeS e
  | .let_ _ _ _ a b | .seq _ a b | .bin _ _ a b => bfreeS a && bfreeS b
  | .if_ _ c t e => bfreeS c && bfreeS t && bfreeS e
  | .call _ _ _ _ args | .perform _ _ _ args | .variant _ _ _ args | .fieldLit _ _ _ args =>
    bfreeSL args
  | .with_ _ _ _ _ args body => bfreeSL args && bfreeS body
  | .match_ _ none x _ bodies => bfreeS x && bfreeSL bodies
  | _ => true
def bfreeSL : List Expr → Bool
  | [] => true
  | e :: es => bfreeS e && bfreeSL es
end

/-- What the names of scopes `scs` are bound to among `ls`: locals the mode keeps, or, in an arm of
`match &*o`, a payload binder's borrow (`mut_rk`). -/
def ScopeOK (md : Md) (scs : List (List (String × Binding))) (ls : Array Local) : Prop :=
  ∀ sc ∈ scs, ∀ b ∈ sc, ∀ id, b.2 = .loc id → id < ls.size ∧
    (okm md (ls.getD id default).ty = true ∨ (md.bad b.1 = true ∧ mut_rk (ls.getD id default).ty = true))

/-- Names of `scs` bound to `mut_ok` locals of `ls`. -/
def ScopeOK0 (scs : List (List (String × Binding))) (ls : Array Local) : Prop :=
  ∀ sc ∈ scs, ∀ b ∈ sc, ∀ id, b.2 = .loc id → mut_ok (ls.getD id default).ty = true

/-- In a mode that tracks what names are bound to (S3): `ScopeOK`; in an arm, the scopes are `L`
deep and the `d` outermost bind `mut_ok` locals. -/
def ScpOK' : Md → List (List (String × Binding)) → Array Local → Prop
  | .sus pr, scs, ls => ScopeOK (.sus pr) scs ls
  | .arm pr bs d L, scs, ls => ScopeOK (.arm pr bs d L) scs ls ∧ scs.length = L ∧ d < L ∧
      ScopeOK0 (scs.drop (L - d)) ls
  | _, _, _ => True

abbrev ScpOK (md : Md) (c : Ctx) : Prop := ScpOK' md c.scopes c.locals

/-- The types a handler-local context fixes: its clause's `with` type and fields (W₄ types, the
handler's, read by `self.f`, slice B), and what `resume` returns; the guards in force are S1 code,
borrow-free (`bfree`) in a strict mode (slice G), which an abort that crosses one runs (`unwind`),
none in a clause body that borrows; a function body (`weak`) is in no clause; what names are bound
to (`ScpOK`). -/
abbrev mut_cl (md : Md) (c : Ctx) : Prop :=
  ((md = .weak → c.clause = none) ∧ ∀ cl, c.clause = some cl →
      mut_ok cl.withTy = true ∧ ∀ q ∈ cl.fields, W4.tyW4 q.ty = true) ∧
    (∀ t, c.resumeTy = some t → mut_ok t = true) ∧
    (∀ g ∈ c.guards, codeT g.body = true ∧ (md.strict = true → bfree g.body = true) ∧
      md.gok = true) ∧ ScpOK md c

/-- The answer hint: concrete when set; unset outside the probe. -/
abbrev mut_hint (md : Md) (h : Option (Option CTy)) : Prop :=
  (∀ t, h = some (some t) → mut_ok t = true ∧ t ≠ .err ∧ t ≠ .never ∧ t.isAnswer = false) ∧
    (md.hinted = false → h = none)

/-- What every action keeps. -/
structure MI (p : Program) (md : Md) (s : St) : Prop where
  prog : s.prog = p
  known : mut_known s.known
  reached : s.reached.Nodup
  locals : mutLocals md s.ctx
  clause : mut_cl md s.ctx
  hint : mut_hint md s.answerHint
  /-- An `abort` value recorded: `mut_ok` unless it mentions the error type, which `chkClause`
  never takes as the clause's abort type (decision 3750). -/
  abortTys : ∀ t ∈ s.abortTys, t.hasErr = false → mut_ok t = true

/-- The context part of `MI`. -/
abbrev mut_ctx (md : Md) (c : Ctx) : Prop :=
  mutLocals md c ∧ mut_cl md c

/-- From every `MI` state, `m` ends in one and returns a value satisfying `Q`. -/
def PS {α} (p : Program) (md : Md) (m : Check.M α) (Q : α → Prop) : Prop :=
  ∀ s, MI p md s → MI p md (m.run s).2 ∧ Q (m.run s).1

/-- `PS` across a change of mode. -/
def PSX {α} (p : Program) (md md' : Md) (m : Check.M α) (Q : α → Prop) : Prop :=
  ∀ s, MI p md s → MI p md' (m.run s).2 ∧ Q (m.run s).1

/-- What code each mode checks: `bfree` code in a strict mode; in a clause body that borrows, S1
code without `on_abort` (decision 3520); in a suspending one's, `bfreeS` code, and in an arm of
its `match &*o`, `armC` code (S3). -/
abbrev MC (md : Md) (e : Expr) : Prop :=
  (md.strict = true → bfree e = true) ∧ (md.isCl = true → codeS1 e = true ∧ hasGuard e = false) ∧
    (md.isSus = true → bfreeS e = true) ∧ ∀ bs, md.armBs = some bs → armC bs e = true

/-- `MC` of each expression of a list. -/
abbrev MCL (md : Md) (es : List Expr) : Prop :=
  (md.strict = true → bfreeL es = true) ∧
    (md.isCl = true → codesS1 es = true ∧ hasGuardL es = false) ∧
    (md.isSus = true → bfreeSL es = true) ∧ ∀ bs, md.armBs = some bs → armCL bs es = true

/-- `bfree` code where guards may be is any such mode's. -/
theorem MC_of_bfree {md : Md} {e : Expr} (h : bfree e = true) (hmd : md.gok = true) : MC md e := by
  refine ⟨fun _ => h, fun e' => ?_, fun e' => ?_, fun bs e' => ?_⟩ <;>
    cases md <;> simp_all [Md.isCl, Md.gok, Md.isSus, Md.armBs]

/-- Code `bfree` in a strict mode, in a mode where guards may be, is the mode's (a guard's block,
slice G). -/
theorem MC_of_strict {md : Md} {e : Expr} (h : md.strict = true → bfree e = true)
    (hmd : md.gok = true) : MC md e := by
  refine ⟨h, fun e' => ?_, fun e' => ?_, fun bs e' => ?_⟩ <;>
    cases md <;> simp_all [Md.isCl, Md.gok, Md.isSus, Md.armBs]

theorem MC_weak (e : Expr) : MC .weak e :=
  ⟨fun h => (by simp [Md.strict] at h), fun h => (by simp [Md.isCl] at h),
    fun h => (by simp [Md.isSus] at h), fun _ h => (by simp [Md.armBs] at h)⟩

/-- An `abort` value of a type the mode keeps, in a clause, without the error type, is `mut_ok`
(in a clause body that borrows, `mut_ok_of_wk`; decision 3750). -/
theorem mut_abort_ok {md : Md} {c : Ctx} {cl : ClauseCtx} (hc : mut_cl md c) (h : c.clause = some cl)
    {t : CTy} (ht : okm md t = true) (he : t.hasErr = false) : mut_ok t = true := by
  cases md with
  | weak => rw [hc.1.1 rfl] at h; cases h
  | cl pr =>
    simp only [okm, Bool.and_eq_true] at ht
    exact mut_ok_of_wk ht.1 ht.2 he
  | _ => exact ht

section
variable {p : Program} {md : Md} {α β : Type}

theorem PS.x {m : Check.M α} {Q : α → Prop} (h : PS p md m Q) : PSX p md md m Q := h

theorem PSX.ps {m : Check.M α} {Q : α → Prop} (h : PSX p md md m Q) : PS p md m Q := h

theorem psx_bind {md md1 md2 : Md} {x : Check.M α} {f : α → Check.M β} {Q1 : α → Prop} {Q : β → Prop}
    (hx : PSX p md md1 x Q1) (hf : ∀ a, Q1 a → PSX p md1 md2 (f a) Q) : PSX p md md2 (x >>= f) Q :=
  fun s hs => let h1 := hx s hs; hf _ h1.2 _ h1.1

theorem psx_modify {md md' : Md} {g : St → St} (h : ∀ s, MI p md s → MI p md' (g s)) :
    PSX p md md' (modify g : Check.M Unit) fun _ => True := fun s hs => ⟨h s hs, trivial⟩

theorem mut_pure {a : α} {Q : α → Prop} (h : Q a) : PS p md (pure a : Check.M α) Q := fun _ hs => ⟨hs, h⟩

theorem mut_pure_true (a : α) : PS p md (pure a : Check.M α) fun _ => True := mut_pure trivial

theorem mut_bind {x : Check.M α} {f : α → Check.M β} {Q1 : α → Prop} {Q : β → Prop} (hx : PS p md x Q1)
    (hf : ∀ a, Q1 a → PS p md (f a) Q) : PS p md (x >>= f) Q := fun s hs =>
  let h1 := hx s hs
  hf _ h1.2 _ h1.1

theorem mut_bind_true {x : Check.M α} {f : α → Check.M β} {Q : β → Prop} (hx : PS p md x fun _ => True)
    (hf : ∀ a, PS p md (f a) Q) : PS p md (x >>= f) Q := mut_bind hx fun a _ => hf a

theorem mut_mono {m : Check.M α} {Q Q' : α → Prop} (h : PS p md m Q) (hq : ∀ a, Q a → Q' a) : PS p md m Q' :=
  fun s hs => let h1 := h s hs; ⟨h1.1, hq _ h1.2⟩

theorem mut_get : PS p md (get : Check.M St) (MI p md) := fun _ hs => ⟨hs, hs⟩

theorem mut_modify {g : St → St} (h : ∀ s, MI p md s → MI p md (g s)) :
    PS p md (modify g : Check.M Unit) fun _ => True := fun s hs => ⟨h s hs, trivial⟩

theorem mut_modifyGet {g : St → α × St} {Q : α → Prop} (h : ∀ s, MI p md s → MI p md (g s).2 ∧ Q (g s).1) :
    PS p md (modifyGet g : Check.M α) Q := h

theorem mut_set {s' : St} (h : MI p md s') : PS p md (set s' : Check.M PUnit) fun _ => True :=
  fun _ _ => ⟨h, trivial⟩

theorem mut_ite {c : Prop} [Decidable c] {x y : Check.M α} {Q : α → Prop} (hx : PS p md x Q)
    (hy : PS p md y Q) : PS p md (if c then x else y) Q := by
  split <;> assumption

theorem mut_ite_h {c : Prop} [Decidable c] {x y : Check.M α} {Q : α → Prop} (hx : c → PS p md x Q)
    (hy : PS p md y Q) : PS p md (if c then x else y) Q := by
  split
  · exact hx ‹_›
  · exact hy

/-- A loop whose accumulator keeps `B`. -/
theorem mut_forIn {γ : Type} {xs : List γ} {init : β} {f : γ → β → Check.M (ForInStep β)} (B : β → Prop)
    (h : ∀ a ∈ xs, ∀ b, B b → PS p md (f a b) fun r => B r.value) (hb : B init) :
    PS p md (forIn xs init f) B := by
  induction xs generalizing init with
  | nil => exact mut_pure hb
  | cons a xs ih =>
    simp only [List.forIn_cons]
    refine mut_bind (h a List.mem_cons_self init hb) fun r hr => ?_
    cases r with
    | done b => exact mut_pure hr
    | yield b => exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) hr

theorem mut_forIn_true {γ : Type} {xs : List γ} {init : β} {f : γ → β → Check.M (ForInStep β)}
    (h : ∀ a ∈ xs, ∀ b, PS p md (f a b) fun _ => True) : PS p md (forIn xs init f) fun _ => True :=
  mut_forIn (fun _ => True) (fun a ha b _ => h a ha b) trivial

theorem mut_keep_ctx {s : St} {c : Ctx} (hs : MI p md s) (hc : mut_ctx md c) :
    MI p md { s with ctx := c } :=
  ⟨hs.prog, hs.known, hs.reached, hc.1, hc.2, hs.hint, hs.abortTys⟩

theorem mut_ctx_of {s : St} (hs : MI p md s) : mut_ctx md s.ctx := ⟨hs.locals, hs.clause⟩

theorem mut_errBlamed (r : String) (l : Nat) (m : String) (b : Blame) :
    PS p md (errBlamed r l m b) fun _ => True := by
  unfold errBlamed
  refine mut_modify fun s hs => ?_
  split
  · exact ⟨hs.prog, hs.known, hs.reached, hs.locals, hs.clause, hs.hint, hs.abortTys⟩
  · exact hs

theorem mut_errMsg (r : String) (l : Nat) (m : String) : PS p md (errMsg r l m) fun _ => True :=
  mut_errBlamed r l m []

theorem mut_err (r : String) (l : Nat) : PS p md (err r l) fun _ => True := mut_errMsg r l ""

theorem mut_errLoan (l : Nat) (k : Option LoanKey) : PS p md (errLoan l k) fun _ => True := by
  unfold errLoan
  refine mut_modify fun s hs => ?_
  split
  · exact ⟨hs.prog, hs.known, hs.reached, hs.locals, hs.clause, hs.hint, hs.abortTys⟩
  · exact hs

/-- A bind whose first action returns a type the mode keeps. -/
theorem mut_bind_ty {x : Check.M CTy} {f : CTy → Check.M β} {Q : β → Prop}
    (hx : PS p md x fun t => okm md t = true) (hf : ∀ a, okm md a = true → PS p md (f a) Q) :
    PS p md (x >>= f) Q := mut_bind hx hf

/-- A bind whose first action returns an `Info` of a type the mode keeps. -/
theorem mut_bind_info {x : Check.M Info} {f : Info → Check.M β} {Q : β → Prop}
    (hx : PS p md x fun i => okm md i.ty = true) (hf : ∀ a, okm md a.ty = true → PS p md (f a) Q) :
    PS p md (x >>= f) Q := mut_bind hx hf

end

/-- An action whose `PS` a hypothesis gives; helpers' lemmas are in the `ps` atom table
(`mut_register`). -/
syntax "mut_atom" : tactic
/-- A state update that keeps `MI`. -/
syntax "mut_mod" : tactic
/-- `PS` of a `do` block, through binds, branches, loops, the atom table and `mut_atom`. -/
syntax "mut_tac" : tactic
/-- Side conditions on values. -/
syntax "mut_side" : tactic

atom_register ps mut_err
atom_register ps mut_errMsg
atom_register ps mut_errBlamed
atom_register ps mut_errLoan
atom_register ps mut_get
macro_rules | `(tactic| mut_atom) => `(tactic| assumption)

macro_rules
  | `(tactic| mut_mod) => `(tactic| (apply mut_modify; intro _ hs; exact ⟨hs.prog, hs.known, hs.reached, hs.locals, hs.clause, hs.hint, hs.abortTys⟩))
theorem ScpOK_empty {md : Md} (ha : md.isArm = false) : ScpOK md ({} : Ctx) := by
  cases md <;> simp_all [Md.isArm, ScpOK', ScopeOK]

theorem mut_reset {p : Program} {md : Md} {s : St} (hs : MI p md s) (ha : md.isArm = false) :
    MI p md { s with ctx := {}, flow := {}, aborted := [], handed := [] } :=
  ⟨hs.prog, hs.known, hs.reached, ⟨fun _ hl => (by simp at hl), fun _ _ hsc => (by simp at hsc)⟩,
    ⟨⟨fun _ => rfl, fun _ h => (by cases h)⟩, fun _ h => (by cases h), fun _ h => (by cases h),
      ScpOK_empty ha⟩,
    hs.hint, hs.abortTys⟩

macro_rules
  | `(tactic| mut_mod) => `(tactic| (apply mut_modify; intro _ hs; exact mut_reset hs (by first | rfl | assumption)))
macro_rules
  | `(tactic| mut_mod) => `(tactic| (apply mut_modifyGet; intro _ hs; exact ⟨⟨hs.prog, hs.known, hs.reached, hs.locals, hs.clause, hs.hint, hs.abortTys⟩, trivial⟩))

macro_rules | `(tactic| mut_side) => `(tactic| trivial)
macro_rules | `(tactic| mut_side) => `(tactic| assumption)
macro_rules | `(tactic| mut_side) => `(tactic| rfl)
macro_rules | `(tactic| mut_side) => `(tactic| (refine okm_of_ok _ ?_ ?_ <;> mut_side))

theorem isAnswer_of (t : Ty) : (CTy.of t).isAnswer = false := by cases t <;> rfl
macro_rules | `(tactic| mut_side) => `(tactic| exact isAnswer_of _)

open Lean Meta Elab Tactic in
/-- A `do` block's join point `have jp := v; b` heading a `PS` goal, proved once: leaves `b` with
`jp` opaque and `mut_hjp : ∀ rs, PS p md (jp rs) Q`, then `v`'s body. Inlining it instead copies the
rest of the block into every jump. An `if` updating `let mut` variables gives it several
arguments, them and the branch's unit. One given a handler's interface is inlined: what comes after
rests on the answer each jump gives it (`chkHandlerBody`). -/
elab "mut_jp" : tactic => liftMetaTactic fun g => do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``PS 5 do throwError "mut_jp: not PS"
  let .letE nm t v b _ := (ty.getArg! 3).consumeMData | throwError "mut_jp: no join point"
  let (ps, α, p, md, Q) := (ty.getAppFn, ty.getArg! 0, ty.getArg! 1, ty.getArg! 2, ty.getArg! 4)
  let act ← inferType (ty.getArg! 3)
  let ok ← forallTelescope t fun xs cod => do
    if xs.isEmpty || cod.hasAnyFVar (fun f => xs.any (·.fvarId! == f)) then return false
    if ← xs.anyM fun x => return (← inferType x).isConstOf ``Check.HandlerIface then return false
    isDefEq cod act
  unless ok do throwError "mut_jp: not a join point"
  let hTy ← withLocalDeclD nm t fun j => do
    let hjTy ← forallTelescope t fun xs _ => mkForallFVars xs (mkApp5 ps α p md (mkAppN j xs) Q)
    withLocalDeclD `mut_hjp hjTy fun hj => mkForallFVars #[j, hj] (mkApp5 ps α p md (b.instantiate1 j) Q)
  let hvTy ← forallTelescope t fun xs _ => mkForallFVars xs (mkApp5 ps α p md (v.beta xs) Q)
  let h ← mkFreshExprSyntheticOpaqueMVar hTy
  let hv ← mkFreshExprSyntheticOpaqueMVar hvTy
  g.assign (mkApp2 h v hv)
  let (_, g1) ← h.mvarId!.introN 2 [nm, `mut_hjp]
  return [g1, hv.mvarId!]

open Lean Meta Elab Tactic in
/-- A value `have` heading a `PS` goal's action, substituted there alone: `dsimp only` would
inline every join point after it too, and `split`, tried before it, would split what lies below,
each time with a copy of the whole block. -/
elab "mut_have" : tactic => liftMetaTactic fun g => do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``PS 5 do throwError "mut_have: not PS"
  let .letE _ t v b _ := (ty.getArg! 3).consumeMData | throwError "mut_have: no have"
  if (← whnfR t).isForall then throwError "mut_have: a join point"
  let ty' := mkApp5 ty.getAppFn (ty.getArg! 0) (ty.getArg! 1) (ty.getArg! 2) (b.instantiate1 v)
    (ty.getArg! 4)
  return [← g.replaceTargetDefEq ty']

open Lean Elab Tactic in
/-- `atom ps` in the main goal's local context: a `PS` goal's mode may be a local of the goal,
ahead of its action. -/
elab "mut_atomps" : tactic => withMainContext do evalTactic (← `(tactic| atom ps))

macro_rules
  | `(tactic| mut_tac) => `(tactic| repeat' (first
      | mut_jp
      | mut_have
      | (intro _a _h; subst _a)
      | (with_reducible intro)
      | (with_reducible apply mut_bind; with_reducible (first | mut_atomps | mut_atom))
      | (with_reducible refine mut_bind_ty ?_ ?_)
      | (with_reducible refine mut_bind_info ?_ ?_)
      | (with_reducible refine mut_bind_true ?_ ?_)
      | (with_reducible refine mut_pure ?_)
      | (with_reducible apply mut_forIn_true)
      | (with_reducible apply mut_ite)
      | with_reducible mut_mod
      | with_reducible (first | mut_atomps | mut_atom)
      | (with_reducible apply mut_mono; with_reducible (first | mut_atomps | mut_atom))
      | split
      | mut_side
      | (dsimp only)))

set_option hygiene false in
macro_rules | `(tactic| mut_atom) => `(tactic| apply mut_hjp)

/-- Registers `name` as an atom. -/
macro "mut_register " n:ident : command => `(atom_register ps $n close)

section
variable {p : Program} {md : Md}

theorem mut_prog : PS p md prog (· = p) := by
  unfold prog
  exact mut_bind mut_get fun s hs => mut_pure hs.prog
mut_register mut_prog

theorem mut_getCtx : PS p md getCtx (mut_ctx md) := by
  unfold getCtx
  exact mut_bind mut_get fun s hs => mut_pure (mut_ctx_of hs)
mut_register mut_getCtx

end

section
variable {p : Program} {md : Md}

theorem mut_modifyCtx {f : Ctx → Ctx} (h : ∀ c, mut_ctx md c → mut_ctx md (f c)) :
    PS p md (modifyCtx f) fun _ => True := by
  unfold modifyCtx
  exact mut_modify fun s hs => mut_keep_ctx hs (h _ (mut_ctx_of hs))
macro_rules | `(tactic| mut_atom) => `(tactic| (apply mut_modifyCtx; intro _c _hc; exact ⟨_hc.1, _hc.2.1, fun _t _ht => (by cases _ht; assumption), _hc.2.2.2⟩))
macro_rules | `(tactic| mut_atom) => `(tactic| (apply mut_modifyCtx; intro _c _hc; first | exact _hc | exact ⟨_hc.1, _hc.2⟩ | (split <;> exact ⟨_hc.1, _hc.2⟩)))

theorem mut_guards_cons {g : GuardFrame} {gs : List GuardFrame} {md : Md}
    (h : ∀ g' ∈ gs, codeT g'.body = true ∧ (md.strict = true → bfree g'.body = true) ∧ md.gok = true)
    (hg : codeT g.body = true ∧ (md.strict = true → bfree g.body = true) ∧ md.gok = true) :
    ∀ g' ∈ g :: gs,
      codeT g'.body = true ∧ (md.strict = true → bfree g'.body = true) ∧ md.gok = true := by
  intro g' hg'
  rcases List.mem_cons.mp hg' with rfl | hg'
  · exact hg
  · exact h g' hg'

/-- A pushed guard's block is `bfree` in a strict mode: its `MC`. -/
theorem MC.bf {md : Md} {e : Expr} (h : MC md e) : md.strict = true → bfree e = true := h.1

/-- A guard frame pushed (`on_abort`) or popped. -/
macro_rules | `(tactic| mut_atom) => `(tactic| (apply mut_modifyCtx; intro _c _hc; exact ⟨_hc.1, _hc.2.1, _hc.2.2.1, mut_guards_cons _hc.2.2.2.1 ⟨by mut_side, MC.bf (by mut_side), by mut_side⟩, _hc.2.2.2.2⟩))
macro_rules | `(tactic| mut_atom) => `(tactic| (apply mut_modifyCtx; intro _c _hc; exact ⟨_hc.1, _hc.2.1, _hc.2.2.1, fun _g _h => _hc.2.2.2.1 _g (List.mem_of_mem_drop _h), _hc.2.2.2.2⟩))

theorem mut_getFlow : PS p md getFlow fun _ => True := by unfold getFlow; mut_tac
mut_register mut_getFlow
theorem mut_modifyFlow (f) : PS p md (modifyFlow f) fun _ => True := by unfold modifyFlow; mut_tac
mut_register mut_modifyFlow
theorem mut_owned (i) : PS p md (owned i) fun _ => True := by unfold owned; mut_tac
mut_register mut_owned
theorem mut_setOwned (i b) : PS p md (setOwned i b) fun _ => True := by unfold setOwned; mut_tac
mut_register mut_setOwned
theorem mut_origins (i) : PS p md (origins i) fun _ => True := by unfold origins; mut_tac
mut_register mut_origins
theorem mut_reach (i) : PS p md (reach i) fun _ => True := by unfold reach; mut_tac
mut_register mut_reach

theorem mut_ctx_getD {c : Ctx} (hc : mut_ctx md c) (i : Nat) : okl md (c.locals.getD i default) := by
  rw [Array.getD_eq_getD_getElem?]
  cases h : c.locals[i]? with
  | none => exact .inl (okmL_of_okm (okm_of_ok md (by rfl) (by rfl)))
  | some l => exact hc.1.1 l (Array.mem_of_getElem? h)

theorem mut_local (i) : PS p md (local_ i) fun l => okl md l := by
  unfold local_
  exact mut_bind mut_getCtx fun c hc => mut_pure (mut_ctx_getD hc i)
mut_register mut_local

theorem okl_or {l : Local} (h : okl md l) : mut_ok l.ty = true ∨ okmL md l.ty = true :=
  h.elim .inr fun h => .inl h.2
macro_rules | `(tactic| mut_side) => `(tactic| exact okl_or ‹_›)

/-- What a name is bound to (`lookup`): a local the mode keeps, or a payload binder's borrow; in a
clause body that borrows, the name binds a variable (`varScopes`), of a type the mode keeps. -/
theorem mut_lookup_ok {c : Ctx} (hc : mut_ctx md c) {x : String} {id : Nat}
    (h : c.scopes.findSome? (fun s => (s.reverse.find? (·.1 == x)).map (·.2)) = some (.loc id)) :
    okm md (c.locals.getD id default).ty = true ∨
      (md.bad x = true ∧ mut_rk (c.locals.getD id default).ty = true) := by
  obtain ⟨sc, hsc, hf⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨b, hb, hbe⟩ := Option.map_eq_some_iff.mp hf
  have hbm := List.mem_reverse.mp (List.mem_of_find?_eq_some hb)
  have hbx : b.1 = x := by simpa using List.find?_some hb
  cases hs : md.scp
  · cases hcl : md.isCl
    · exact .inl (okl_okm (mut_ctx_getD hc id) (.inl hcl) hs)
    · obtain ⟨y, bb⟩ := b
      simp only at hbx hbe
      subst hbx hbe
      obtain ⟨l, hl, hk⟩ := hc.1.2 hcl sc hsc y id hbm
      exact .inl (okl_okm (mut_ctx_getD hc id)
        (.inr (by rw [Array.getD_eq_getD_getElem?, hl]; exact hk)) hs)
  · have key : ScopeOK md c.scopes c.locals := by
      have h4 := hc.2.2.2.2
      cases md <;> first | exact h4 | exact h4.1 | simp [Md.scp] at hs
    have := (key sc hsc b hbm id hbe).2
    rwa [hbx] at this

theorem mut_freshUid : PS p md freshUid fun _ => True := by unfold freshUid; mut_tac
mut_register mut_freshUid
theorem mut_movedUse (x t l) : PS p md (movedUse x t l) fun _ => True := by unfold movedUse; mut_tac
mut_register mut_movedUse

theorem mut_withMute {α} {m : Check.M α} {Q : α → Prop} (h : PS p md m Q) : PS p md (withMute m) Q := by
  unfold withMute; mut_tac
atom_register ps mut_withMute

theorem mut_withLater {α} {m : Check.M α} {Q : α → Prop} (names) (h : PS p md m Q) :
    PS p md (withLater names m) Q := by
  unfold withLater; mut_tac
atom_register ps mut_withLater

theorem mut_discard {α} {x : Check.M α} (h : PS p md x fun _ => True) : PS p md (discard x) fun _ => True :=
  mut_bind_true h fun _ => mut_pure_true _
atom_register ps mut_discard

theorem getElem?_push_some {a : Array Local} {x l : Local} {i : Nat} (h : a[i]? = some l) :
    (a.push x)[i]? = some l := by
  rw [Array.getElem?_push]
  have : i < a.size := by
    rcases Nat.lt_or_ge i a.size with h' | h'
    · exact h'
    · rw [Array.getElem?_eq_none h'] at h; cases h
  simp [Nat.ne_of_lt this, h]

theorem mutLocals_push {c : Ctx} {l : Local} (hc : mutLocals md c) (h : okl md l) :
    mutLocals md { c with locals := c.locals.push l } := by
  refine ⟨fun l' hl' => ?_, fun hcl sc hsc x id hm => ?_⟩
  · rcases Array.mem_push.mp hl' with hl' | rfl
    · exact hc.1 l' hl'
    · exact h
  · obtain ⟨l', hl', hk⟩ := hc.2 hcl sc hsc x id hm
    exact ⟨l', getElem?_push_some hl', hk⟩

theorem getD_push_lt {ls : Array Local} {l : Local} {i : Nat} (h : i < ls.size) :
    (ls.push l).getD i default = ls.getD i default := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt h]

theorem getD_push_size {ls : Array Local} {l : Local} : (ls.push l).getD ls.size default = l := by
  simp [Array.getD_eq_getD_getElem?]

/-- Scopes whose bindings are old ones or `x` bound to a fresh local `l`. -/
theorem ScopeOK.decl {md : Md} {scs scs' : List (List (String × Binding))} {ls : Array Local}
    {x : String} {l : Local}
    (hl : okm md l.ty = true ∨ (md.bad x = true ∧ mut_rk l.ty = true)) (h : ScopeOK md scs ls)
    (hs : ∀ sc ∈ scs', ∀ b ∈ sc, (∃ sc0 ∈ scs, b ∈ sc0) ∨ b = (x, .loc ls.size)) :
    ScopeOK md scs' (ls.push l) := by
  intro sc hsc b hb id hid
  rcases hs sc hsc b hb with ⟨sc0, hsc0, hb0⟩ | rfl
  · obtain ⟨h1, h2⟩ := h sc0 hsc0 b hb0 id hid
    rw [getD_push_lt h1]
    exact ⟨by rw [Array.size_push]; omega, h2⟩
  · cases hid
    rw [getD_push_size]
    exact ⟨by rw [Array.size_push]; omega, hl⟩

theorem ScopeOK0.push {scs : List (List (String × Binding))} {ls : Array Local} {l : Local}
    (h : ScopeOK0 scs ls) (hb : ∀ sc ∈ scs, ∀ b ∈ sc, ∀ id, b.2 = .loc id → id < ls.size) :
    ScopeOK0 scs (ls.push l) := by
  intro sc hsc b hbm id hid
  rw [getD_push_lt (hb sc hsc b hbm id hid)]
  exact h sc hsc b hbm id hid

theorem ScopeOK.push {md : Md} {scs : List (List (String × Binding))} {ls : Array Local} {l : Local}
    (h : ScopeOK md scs ls) : ScopeOK md scs (ls.push l) := by
  intro sc hsc b hb id hid
  obtain ⟨h1, h2⟩ := h sc hsc b hb id hid
  rw [getD_push_lt h1]
  exact ⟨by rw [Array.size_push]; omega, h2⟩

theorem ScpOK'.push {md : Md} {scs : List (List (String × Binding))} {ls : Array Local} {l : Local}
    (h : ScpOK' md scs ls) : ScpOK' md scs (ls.push l) := by
  cases md with
  | sus pr => exact ScopeOK.push h
  | arm pr bs d L =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨ScopeOK.push h1, h2, h3,
      h4.push fun sc hsc b hb id hid => (h1 sc (List.mem_of_mem_drop hsc) b hb id hid).1⟩
  | _ => trivial

/-- Bindings of no local. -/
def noLoc (sc : List (String × Binding)) : Bool :=
  sc.all fun b => match b.2 with
    | .loc _ => false
    | _ => true

theorem noLoc_snoc_cap (sc : List (String × Binding)) (n : String) (c : CapInfo) :
    noLoc (sc ++ [(n, Binding.cap c)]) = noLoc sc := by
  simp [noLoc]

theorem ScpOK'.pushScope {md : Md} {scs : List (List (String × Binding))} {ls : Array Local}
    {sc : List (String × Binding)} (ha : md.isArm = false) (hn : md.scp = true → noLoc sc = true)
    (h : ScpOK' md scs ls) : ScpOK' md (sc :: scs) ls := by
  cases md with
  | sus pr =>
    intro sc' hsc' b hb id hid
    rcases List.mem_cons.mp hsc' with rfl | hsc'
    · have := List.all_eq_true.mp (hn rfl) b hb
      rw [hid] at this
      cases this
    · exact h sc' hsc' b hb id hid
  | arm => simp [Md.isArm] at ha
  | _ => trivial

theorem ScpOK'.tail {md : Md} {scs : List (List (String × Binding))} {ls : Array Local}
    (ha : md.isArm = false) (h : ScpOK' md scs ls) : ScpOK' md scs.tail ls := by
  cases md with
  | sus pr => exact fun sc hsc => h sc (List.mem_of_mem_tail hsc)
  | arm => simp [Md.isArm] at ha
  | _ => trivial

/-- The scopes after `declare` of `x` as local `n`. -/
def declScs (x : String) (n : Nat) : List (List (String × Binding)) → List (List (String × Binding))
  | s :: rest => (s ++ [(x, Binding.loc n)]) :: rest
  | [] => [[(x, Binding.loc n)]]

/-- `x` bound to a fresh local in the innermost scope (`declare`). -/
theorem ScpOK'.decl {md : Md} {scs : List (List (String × Binding))} {ls : Array Local}
    {x : String} {l : Local}
    (hl : okm md l.ty = true ∨ (md.bad x = true ∧ mut_rk l.ty = true)) (h : ScpOK' md scs ls) :
    ScpOK' md (declScs x ls.size scs) (ls.push l) := by
  have hs : ∀ sc ∈ declScs x ls.size scs, ∀ b ∈ sc, (∃ sc0 ∈ scs, b ∈ sc0) ∨ b = (x, .loc ls.size) := by
    intro sc hsc b hb
    rcases scs with _ | ⟨s, rest⟩
    · simp [declScs] at hsc; subst hsc; simp at hb; exact .inr hb
    · rcases List.mem_cons.mp hsc with rfl | hsc
      · rcases List.mem_append.mp hb with hb | hb
        · exact .inl ⟨s, List.mem_cons_self, hb⟩
        · simp at hb; exact .inr hb
      · exact .inl ⟨sc, List.mem_cons_of_mem _ hsc, hb⟩
  cases md with
  | sus pr => exact ScopeOK.decl hl h hs
  | arm pr bs d L =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    rcases scs with _ | ⟨s, rest⟩
    · simp at h2; omega
    · obtain ⟨k, hk⟩ : ∃ k, L - d = k + 1 := ⟨L - d - 1, by omega⟩
      refine ⟨ScopeOK.decl hl h1 hs, by simpa [declScs] using h2, h3, ?_⟩
      have e1 : ((s ++ [(x, .loc ls.size)]) :: rest).drop (L - d) = rest.drop k := by
        rw [hk]; rfl
      have e2 : (s :: rest).drop (L - d) = rest.drop k := by rw [hk]; rfl
      show ScopeOK0 (((s ++ [(x, Binding.loc ls.size)]) :: rest).drop (L - d)) (ls.push l)
      rw [e1]
      rw [e2] at h4
      exact h4.push fun sc hsc b hb id hid =>
        (h1 sc (List.mem_cons_of_mem _ (List.mem_of_mem_drop hsc)) b hb id hid).1
  | _ => trivial

/-- A `PS` run from one state. -/
def PSat {α} (p : Program) (md : Md) (s : St) (m : Check.M α) (Q : α → Prop) : Prop :=
  MI p md (m.run s).2 ∧ Q (m.run s).1

theorem ps_of_psat {α} {m : Check.M α} {Q : α → Prop} (h : ∀ s, MI p md s → PSat p md s m Q) :
    PS p md m Q := h

theorem psat_bind {α β} {s : St} {x : Check.M α} {f : α → Check.M β} {Q : β → Prop} :
    PSat p md s (x >>= f) Q ↔ PSat p md (x.run s).2 (f (x.run s).1) Q := Iff.rfl

theorem psat_pure {α} {s : St} {a : α} {Q : α → Prop} : PSat p md s (pure a) Q ↔ MI p md s ∧ Q a :=
  Iff.rfl

theorem psat_of_ps {α} {s : St} {m : Check.M α} {Q : α → Prop} (h : PS p md m Q) (hs : MI p md s) :
    PSat p md s m Q := h s hs

theorem getCtx_run (s : St) : (getCtx : Check.M Ctx).run s = (s.ctx, s) := rfl
theorem local_run (s : St) (i : Nat) : (local_ i).run s = (s.ctx.locals.getD i default, s) := rfl
theorem modifyCtx_run (s : St) (g : Ctx → Ctx) : (modifyCtx g).run s = ((), { s with ctx := g s.ctx }) := rfl
theorem newLocal_run (s : St) (l : Local) (o : Bool) (os : List Nat) :
    (newLocal l o os).run s = (s.ctx.locals.size, { s with
      ctx := { s.ctx with locals := s.ctx.locals.push l },
      flow := (s.flow.set s.ctx.locals.size o).setOrig s.ctx.locals.size os }) := rfl

/-- A new local; a node no name binds may have any `mut_ok` type (`okl`). -/
theorem mut_newLocal' {l : Local} (o os) (h : okl md l) :
    PS p md (newLocal l o os) fun _ => True := by
  unfold newLocal
  refine mut_bind mut_getCtx fun c hc => ?_
  refine mut_bind (mut_modifyCtx (f := fun c => { c with locals := c.locals.push l }) ?_) fun _ _ => ?_
  · intro c hc
    exact ⟨mutLocals_push hc.1 h, hc.2.1, hc.2.2.1, hc.2.2.2.1, ScpOK'.push hc.2.2.2.2⟩
  · mut_tac

theorem mut_newLocal {l : Local} (o os) (h : okm md l.ty = true) :
    PS p md (newLocal l o os) fun _ => True := mut_newLocal' o os (okl_of_okm h)
atom_register ps mut_newLocal

theorem noLoc_not_mem {sc : List (String × Binding)} (h : noLoc sc = true) (x : String) (id : Nat) :
    (x, Binding.loc id) ∉ sc := by
  intro hm
  have := List.all_eq_true.mp h _ hm
  simp at this

/-- A scope that binds no local in a mode that tracks what names are bound to, nor in a clause
body that borrows (a unit's capabilities). -/
theorem mut_pushScope (sc) (ha : md.isArm = false) (hn : md.scp = true → noLoc sc = true)
    (hsc : md.isCl = true → ∀ x id, (x, Binding.loc id) ∉ sc) :
    PS p md (pushScope sc) fun _ => True := by
  unfold pushScope
  refine mut_modifyCtx fun c hc => ⟨⟨hc.1.1, fun hcl sc' hsc' x id hm => ?_⟩, hc.2.1, hc.2.2.1,
    hc.2.2.2.1, ScpOK'.pushScope ha hn hc.2.2.2.2⟩
  rcases List.mem_cons.mp hsc' with rfl | hsc'
  · exact absurd hm (hsc hcl x id)
  · exact hc.1.2 hcl sc' hsc' x id hm
atom_register ps mut_pushScope
macro_rules | `(tactic| mut_side) => `(tactic| (intro _h _x _id _hm; simp at _hm; done))
macro_rules | `(tactic| mut_side) => `(tactic| (intro _h; simp [Md.isCl] at _h; done))
theorem mut_popScope (ha : md.isArm = false) : PS p md popScope fun _ => True := by
  refine ps_of_psat fun s hs => ?_
  unfold popScope
  rw [psat_bind, getCtx_run]
  dsimp only
  split
  · rename_i sc rest e
    rw [psat_bind, modifyCtx_run]
    have hc := mut_ctx_of hs
    have ht := ScpOK'.tail ha hc.2.2.2.2
    rw [e] at ht
    refine ⟨mut_keep_ctx hs ⟨⟨hc.1.1, fun hcl sc' hsc' x id hm => ?_⟩, hc.2.1, hc.2.2.1,
      hc.2.2.2.1, ht⟩, trivial⟩
    exact hc.1.2 hcl sc' (by rw [e]; exact List.mem_cons_of_mem _ hsc') x id hm
  · exact ⟨hs, trivial⟩
atom_register ps mut_popScope

theorem MI_set {s : St} {c : Ctx} {f : Flow} (hs : MI p md s) (hc : mut_ctx md c) :
    MI p md { s with ctx := c, flow := f } :=
  ⟨hs.prog, hs.known, hs.reached, hc.1, hc.2, hs.hint, hs.abortTys⟩

/-- `declare` of `x`, bound to a local the mode keeps, or a payload binder's borrow; the name binds
a variable (`varScopes`). -/
theorem mut_declare_gen {t : CTy} (x l) (h : okm md t = true ∨ (md.bad x = true ∧ mut_rk t = true)) :
    PS p md (declare x t l) fun _ => True := by
  intro s hs
  have hc := mut_ctx_of hs
  have hL : okmL md t = true := by
    rcases h with h | h
    · exact okmL_of_okm h
    · cases md <;> simp_all [Md.bad, okmL]
  refine ⟨?_, trivial⟩
  refine MI_set (s := s) hs ?_
  have hloc : ∀ l' ∈ s.ctx.locals.push ⟨x, .var, t, s.ctx.level, l⟩, okl md l' := by
    intro l' hl'
    rcases Array.mem_push.mp hl' with hl' | rfl
    · exact hc.1.1 l' hl'
    · exact .inl hL
  have hnew : ∃ l', (s.ctx.locals.push ⟨x, .var, t, s.ctx.level, l⟩)[s.ctx.locals.size]? = some l' ∧
      l'.kind = .var := ⟨⟨x, .var, t, s.ctx.level, l⟩, by simp, rfl⟩
  have hvs : md.isCl = true → ∀ sc ∈ declScs x s.ctx.locals.size s.ctx.scopes, ∀ y id,
      (y, Binding.loc id) ∈ sc → ∃ l', (s.ctx.locals.push ⟨x, .var, t, s.ctx.level, l⟩)[id]? = some l' ∧
        l'.kind = .var := by
    intro hcl sc hsc y id hm
    have hold := hc.1.2 hcl
    cases hsc0 : s.ctx.scopes with
    | nil =>
      rw [hsc0] at hsc
      simp only [declScs, List.mem_singleton] at hsc
      subst hsc
      simp only [List.mem_singleton, Prod.mk.injEq, Binding.loc.injEq] at hm
      rw [hm.2]; exact hnew
    | cons sc0 rest =>
      rw [hsc0] at hsc
      simp only [declScs, List.mem_cons] at hsc
      rcases hsc with rfl | hsc
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨l', hl', hk⟩ := hold sc0 (by simp [hsc0]) y id hm
          exact ⟨l', getElem?_push_some hl', hk⟩
        · simp only [List.mem_singleton, Prod.mk.injEq, Binding.loc.injEq] at hm
          rw [hm.2]; exact hnew
      · obtain ⟨l', hl', hk⟩ := hold sc (by simp [hsc0, hsc]) y id hm
        exact ⟨l', getElem?_push_some hl', hk⟩
  have hd := ScpOK'.decl (l := ⟨x, .var, t, s.ctx.level, l⟩) h hc.2.2.2.2
  dsimp only
  split
  · rename_i sc rest e
    rw [e] at hd hvs
    exact ⟨⟨hloc, hvs⟩, hc.2.1, hc.2.2.1, hc.2.2.2.1, hd⟩
  · rename_i e
    rw [e] at hd hvs
    exact ⟨⟨hloc, hvs⟩, hc.2.1, hc.2.2.1, hc.2.2.2.1, hd⟩

theorem mut_declare {t : CTy} (x l) (h : okm md t = true ∨ (md.bad x = true ∧ mut_rk t = true)) :
    PS p md (declare x t l) fun _ => True :=
  mut_declare_gen x l h
atom_register ps mut_declare

theorem mut_lookup (x) : PS p md (Check.lookup x) fun _ => True := by unfold Check.lookup; mut_tac
mut_register mut_lookup
theorem mut_lookupLocal (x) : PS p md (lookupLocal x) fun _ => True := by unfold lookupLocal; mut_tac
mut_register mut_lookupLocal
theorem mut_inScope : PS p md inScope fun _ => True := by unfold inScope; mut_tac
mut_register mut_inScope
theorem mut_scopeCaps : PS p md scopeCaps fun _ => True := by unfold scopeCaps; mut_tac
mut_register mut_scopeCaps
theorem mut_owes (l) : PS p md (owes l) fun _ => True := by unfold owes; mut_tac
mut_register mut_owes
theorem mut_liveLater (l) : PS p md (liveLater l) fun _ => True := by unfold liveLater; mut_tac
mut_register mut_liveLater
theorem mut_live : PS p md live fun _ => True := by unfold live; mut_tac
mut_register mut_live
theorem mut_isDead (o) : PS p md (isDead o) fun _ => True := by unfold isDead; mut_tac
mut_register mut_isDead
theorem mut_lossErr (r l) : PS p md (lossErr r l) fun _ => True := by unfold lossErr; mut_tac
mut_register mut_lossErr
theorem mut_valueDeps (os s l) : PS p md (valueDeps os s l) fun _ => True := by unfold valueDeps; mut_tac
mut_register mut_valueDeps
theorem mut_regionDeps (t os o l b) : PS p md (regionDeps t os o l b) fun _ => True := by unfold regionDeps; mut_tac
mut_register mut_regionDeps
theorem mut_localDeps (i l) : PS p md (localDeps i l) fun _ => True := by unfold localDeps; mut_tac
mut_register mut_localDeps
theorem mut_selfHeld (l) : PS p md (selfHeld l) fun _ => True := by unfold selfHeld; mut_tac
mut_register mut_selfHeld
theorem mut_checkDeps (i l) : PS p md (checkDeps i l) fun _ => True := by unfold checkDeps; mut_tac
mut_register mut_checkDeps
theorem mut_releaseDeps (i l) : PS p md (releaseDeps i l) fun _ => True := by
  unfold releaseDeps; mut_tac
mut_register mut_releaseDeps
theorem mut_releaseCheck (q i t l) : PS p md (releaseCheck q i t l) fun _ => True := by
  unfold releaseCheck; mut_tac
mut_register mut_releaseCheck
theorem mut_capUse (c l) : PS p md (capUse c l) fun _ => True := by unfold capUse; mut_tac
mut_register mut_capUse

end

theorem mut_lookup_mem {l : List (Check.Inst × Summary)} {k : Check.Inst} {b : Summary}
    (h : l.lookup k = some b) : (k, b) ∈ l := by
  obtain ⟨l1, l2, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  simp

/-- A summary whose fixed answer is `mut_ok`, not the error type, not `!` and not `R`. -/
def mut_sum (sm : Summary) : Prop :=
  ∀ hi, sm.handler = some hi → ∀ t, hi.answer = .fixed t →
    mut_ok t = true ∧ t ≠ .err ∧ t ≠ .never ∧ t.isAnswer = false

section
variable {p : Program} {md : Md}

/-- `answerMeets` in the probe fixes the hint at the side meeting `R`, if that side is `mut_ok`. -/
theorem mut_answerMeets_gen {a b : CTy}
    (h : md.hinted = true → (a.isAnswer = true → b.isAnswer = false → mut_ok b = true) ∧
      (b.isAnswer = true → a.isAnswer = false → mut_ok a = true)) :
    PS p md (answerMeets a b) fun _ => True := by
  unfold answerMeets
  refine mut_bind mut_get fun s hs => ?_
  by_cases hh : md.hinted = true
  case neg =>
    simp only [hs.hint.2 (by simpa using hh)]
    exact mut_pure_true _
  have key : ∀ t, (match a, b with
      | .answer _, t => if !(t.isAnswer || t == .never || t == .err || t == .fresh || t.hasErr || t.hasAnswer) then some t else none
      | t, .answer _ => if !(t.isAnswer || t == .never || t == .err || t == .fresh || t.hasErr || t.hasAnswer) then some t else none
      | _, _ => none) = some t → mut_ok t = true ∧ t ≠ .err ∧ t ≠ .never ∧ t.isAnswer = false := by
    intro t ht
    split at ht <;> (try split at ht) <;> (try cases ht)
    all_goals
      rename_i hc
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hc
      first
        | exact ⟨(h hh).1 (by first | rfl | simp_all [CTy.isAnswer]) hc.1.1.1.1.1, hc.1.1.1.2, hc.1.1.1.1.2, hc.1.1.1.1.1⟩
        | exact ⟨(h hh).2 (by first | rfl | simp_all [CTy.isAnswer]) hc.1.1.1.1.1, hc.1.1.1.2, hc.1.1.1.1.2, hc.1.1.1.1.1⟩
  split
  · dsimp only
    split
    · rename_i t ht
      have := key t ht
      refine mut_modify fun s' hs' => ⟨hs'.prog, hs'.known, hs'.reached, hs'.locals, hs'.clause,
        ⟨?_, fun h => by rw [hh] at h; cases h⟩, hs'.abortTys⟩
      intro u hu
      cases hu
      exact this
    · exact mut_pure_true _
  · exact mut_pure_true _

theorem okm_hinted {x y : CTy} (hh : md.hinted = true) (hx : okm md x = true) (hy : okm md y = true)
    (hxa : x.isAnswer = true) : mut_ok y = true := by
  cases md with
  | weak => simp [Md.hinted] at hh
  | outer => simp [Md.hinted] at hh
  | probe => exact hy
  | cl pr =>
    simp only [okm, Bool.and_eq_true] at hx
    rw [noAnsR_isAnswer hx.2] at hxa
    cases hxa
  | sus _ => exact hy
  | arm _ _ _ _ => exact hy

theorem mut_answerMeets {a b : CTy} (ha : okm md a = true) (hb : okm md b = true) :
    PS p md (answerMeets a b) fun _ => True :=
  mut_answerMeets_gen fun hh => ⟨fun h1 _ => okm_hinted hh ha hb h1, fun h1 _ => okm_hinted hh hb ha h1⟩
atom_register ps mut_answerMeets

theorem mut_ok_of_rk {x : CTy} (h : mut_rk x = true) (he : x.hasErr = false) : mut_ok x = true := by
  cases x <;> simp_all [mut_rk, mut_ok, CTy.hasErr]

/-- In the probe, a type of a local or a `mut_ok` one (the clause's `with` type `R`) without the
error type is `mut_ok`. -/
theorem okx_ok {x : CTy} (hh : md.hinted = true) (h : mut_ok x = true ∨ okmL md x = true)
    (he : x.hasErr = false) : mut_ok x = true := by
  rcases h with h | h
  · exact h
  cases md with
  | weak => simp [Md.hinted] at hh
  | outer => exact h
  | probe => exact h
  | cl pr =>
    simp only [okmL, okm, Bool.and_eq_true] at h
    exact mut_ok_of_wk h.1 h.2 he
  | sus _ => exact mut_ok_of_rk h he
  | arm _ _ _ _ => exact mut_ok_of_rk h he

/-- `expectTy` of types a local or the mode keeps: where neither holds the error type, a type
`answerMeets` may fix the hint at is `mut_ok` (`okx_ok`). -/
theorem mut_expectTy {a b : CTy} (l) (ha : mut_ok a = true ∨ okmL md a = true)
    (hb : mut_ok b = true ∨ okmL md b = true) : PS p md (expectTy a b l) fun _ => True := by
  unfold expectTy
  refine mut_ite_h (fun hc => ?_) (mut_pure_true _)
  have hae : a.hasErr = false := by revert hc; cases a.hasErr <;> simp
  have hbe : b.hasErr = false := by revert hc; cases b.hasErr <;> simp
  exact mut_bind_true (mut_answerMeets_gen fun hh =>
    ⟨fun _ _ => okx_ok hh hb hbe, fun _ _ => okx_ok hh ha hae⟩) fun _ => mut_err _ _
atom_register ps mut_expectTy

macro_rules | `(tactic| mut_side) => `(tactic| exact Or.inr ‹_›)
macro_rules | `(tactic| mut_side) => `(tactic| (refine Or.inl ?_; mut_side))
macro_rules | `(tactic| mut_side) => `(tactic| exact Or.inr (okmL_of_okm ‹_›))
macro_rules | `(tactic| mut_side) => `(tactic| (refine okmL_of_okm ?_; mut_side))

theorem mut_droppedValue (t l) : PS p md (droppedValue t l) fun _ => True := by unfold droppedValue; mut_tac
mut_register mut_droppedValue
theorem mut_mergePaths (a b l) : PS p md (mergePaths a b l) fun _ => True := by unfold mergePaths; mut_tac
mut_register mut_mergePaths
theorem mut_mergeAborted (a b l) : PS p md (mergeAborted a b l) fun _ => True := by unfold mergeAborted; mut_tac
mut_register mut_mergeAborted
theorem mut_referentEnd (m st ns es l) : PS p md (referentEnd m st ns es l) fun _ => True := by
  unfold referentEnd; mut_tac
mut_register mut_referentEnd
theorem mut_unwoundHolders (st t l) : PS p md (unwoundHolders st t l) fun _ => True := by
  unfold unwoundHolders; mut_tac
mut_register mut_unwoundHolders
theorem mut_lostDep (st i) : PS p md (lostDep st i) fun _ => True := by unfold lostDep; mut_tac
mut_register mut_lostDep
theorem mut_guardBlockCheck (gi g) : PS p md (guardBlockCheck gi g) fun _ => True := by
  unfold guardBlockCheck; mut_tac
mut_register mut_guardBlockCheck
theorem mut_lostRule (o) : PS p md (lostRule o) fun _ => True := by unfold lostRule; mut_tac
mut_register mut_lostRule
/-- A probe keeps every state it starts from but its report. -/
theorem mut_probe {α} (m : Check.M α) : PS p md (probe m) fun _ => True := fun _ hs =>
  ⟨⟨hs.prog, hs.known, hs.reached, hs.locals, hs.clause, hs.hint, hs.abortTys⟩, trivial⟩
mut_register mut_probe
theorem mut_markRun (g n) : PS p md (markRun g n) fun _ => True := by unfold markRun; mut_tac
mut_register mut_markRun
/-- A guard's check where it is written, whose diagnostics may count later (`heldStart`). -/
theorem mut_heldStart {α β} (sh n) {first : Check.M α} {rest : α → Check.M β} {Q : β → Prop}
    (h1 : PS p md first fun _ => True) (h2 : ∀ a, PS p md (rest a) Q) :
    PS p md (heldStart sh n first rest) Q := by
  unfold heldStart
  split
  · refine mut_bind mut_get fun _ _ => ?_
    refine mut_bind h1 fun a _ => ?_
    refine mut_bind mut_get fun _ _ => ?_
    refine mut_bind (mut_modify fun s hs => ⟨hs.prog, hs.known, hs.reached, hs.locals, hs.clause,
      hs.hint, hs.abortTys⟩) fun _ _ => ?_
    refine mut_bind (h2 a) fun b hb => ?_
    refine mut_bind (mut_modify fun s hs => ⟨hs.prog, hs.known, hs.reached, hs.locals, hs.clause,
      hs.hint, hs.abortTys⟩) fun _ _ => ?_
    exact mut_pure hb
  · exact mut_bind h1 fun a _ => h2 a
mut_register mut_heldStart

theorem ScpOK_gok {md : Md} (h : md.gok = true) (scs : List (List (String × Binding))) (ls : Array Local) :
    ScpOK' md scs ls := by
  cases md <;> first | trivial | simp [Md.gok] at h

/-- A guard run in its own lexical context keeps `MI` if its checker does on the guard. -/
theorem mut_runGuard (blk : Expr → Check.M Info)
    (hblk : ∀ e, codeT e = true → (md.strict = true → bfree e = true) → md.gok = true →
      PS p md (blk e) fun _ => True)
    (g : GuardFrame) (o : List GuardFrame) (st : Flow)
    (hg : codeT g.body = true ∧ (md.strict = true → bfree g.body = true) ∧ md.gok = true)
    (ho : ∀ g' ∈ o, codeT g'.body = true ∧ (md.strict = true → bfree g'.body = true) ∧
      md.gok = true) :
    PS p md (runGuard blk g o st) fun _ => True := by
  unfold runGuard
  refine mut_bind (mut_markRun g _) fun _ _ => ?_
  refine mut_bind mut_get fun s0 hs0 => ?_
  have hnc : md.isCl = true → ∀ c : Ctx, varScopes c := fun h =>
    absurd hg.2.2 (by cases md <;> simp_all [Md.isCl, Md.gok])
  refine mut_bind (mut_modifyCtx fun c hc => ⟨⟨hc.1.1, fun h => hnc h _⟩, hc.2.1, hc.2.2.1, ho,
    ScpOK_gok hg.2.2 _ _⟩)
    fun _ _ => ?_
  refine mut_bind (mut_modify fun s hs => ⟨hs.prog, hs.known, hs.reached, hs.locals, hs.clause,
    hs.hint, hs.abortTys⟩) fun _ _ => ?_
  refine mut_bind (hblk _ hg.1 hg.2.1 hg.2.2) fun gi _ => ?_
  refine mut_bind (mut_guardBlockCheck gi _) fun _ _ => ?_
  refine mut_bind mut_getFlow fun _ _ => ?_
  refine mut_bind (mut_modifyCtx fun c hc => ⟨⟨hc.1.1, fun h => hnc h _⟩, hc.2.1, hc.2.2.1,
    hs0.clause.2.2.1, ScpOK_gok hg.2.2 _ _⟩) fun _ _ => ?_
  refine mut_bind (mut_modify fun s hs => ⟨hs.prog, hs.known, hs.reached, hs.locals, hs.clause,
    hs.hint, hs.abortTys⟩) fun _ _ => ?_
  exact mut_pure trivial

set_option maxHeartbeats 2000000 in
theorem mut_unwind (blk : Expr → Check.M Info)
    (hblk : ∀ e, codeT e = true → (md.strict = true → bfree e = true) → md.gok = true →
      PS p md (blk e) fun _ => True)
    (t) : PS p md (unwind blk t) fun _ => True := by
  unfold unwind
  refine mut_bind mut_getFlow fun _ _ => ?_
  refine mut_bind mut_getCtx fun c hc => ?_
  have hgs : ∀ a ∈ c.guards.zipIdx.filter (·.1.level > t),
      (codeT a.1.body = true ∧ (md.strict = true → bfree a.1.body = true) ∧ md.gok = true) ∧
      ∀ g' ∈ c.guards.drop (a.2 + 1),
        codeT g'.body = true ∧ (md.strict = true → bfree g'.body = true) ∧ md.gok = true :=
    fun a ha =>
    ⟨hc.2.2.2.1 _ (List.fst_mem_of_mem_zipIdx (List.mem_filter.mp ha).1),
      fun g' hg' => hc.2.2.2.1 g' (List.mem_of_mem_drop hg')⟩
  mut_tac
  all_goals exact mut_runGuard blk hblk _ _ _ (hgs _ ‹_›).1 (hgs _ ‹_›).2
theorem mut_visit (k l) : PS p md (Check.visit k l) fun _ => True := by unfold Check.visit; mut_tac
mut_register mut_visit
theorem mut_releasedOwner (i) : PS p md (releasedOwner i) fun _ => True := by unfold releasedOwner; mut_tac
mut_register mut_releasedOwner
theorem mut_unwindRelease (q t st l) : PS p md (unwindRelease q t st l) fun _ => True := by unfold unwindRelease; mut_tac
mut_register mut_unwindRelease
theorem mut_recordCrossing (blk : Expr → Check.M Info) (t l) :
    PS p md (recordCrossing blk t l) fun _ => True := by
  unfold recordCrossing; mut_tac
mut_register mut_recordCrossing
theorem mut_edgeCheck (blk : Expr → Check.M Info)
    (hblk : ∀ e, codeT e = true → (md.strict = true → bfree e = true) → md.gok = true →
      PS p md (blk e) fun _ => True)
    (a s l) : PS p md (edgeCheck blk a s l) fun _ => True := by
  unfold edgeCheck; mut_tac
  all_goals exact mut_unwind blk hblk _
theorem mut_selfConflict (sh b s l) : PS p md (selfConflict sh b s l) fun _ => True := by
  unfold selfConflict; mut_tac
mut_register mut_selfConflict
theorem mut_reentryCheck (l) : PS p md (reentryCheck l) fun _ => True := by unfold reentryCheck; mut_tac
mut_register mut_reentryCheck
theorem mut_replacedNode (v) : PS p md (replacedNode v) fun _ => True := by unfold replacedNode; mut_tac
mut_register mut_replacedNode
theorem mut_noteShapeWrite (ts) : PS p md (noteShapeWrite ts) fun _ => True := by
  unfold noteShapeWrite; mut_tac
mut_register mut_noteShapeWrite
theorem mut_retireVariants (ts) : PS p md (retireVariants ts) fun _ => True := by
  unfold retireVariants; mut_tac
mut_register mut_retireVariants
theorem mut_freesEnter (fs l) : PS p md (freesEnter fs l) fun _ => True := by
  unfold freesEnter; mut_tac
mut_register mut_freesEnter
theorem mut_pointCheck (blk : Expr → Check.M Info)
    (hblk : ∀ e, codeT e = true → (md.strict = true → bfree e = true) → md.gok = true →
      PS p md (blk e) fun _ => True)
    (h s l) : PS p md (pointCheck blk h s l) fun _ => True := by
  unfold pointCheck; mut_tac
  all_goals exact mut_edgeCheck blk hblk _ _ _
theorem mut_handedConflict (e h s l) : PS p md (handedConflict e h s l) fun _ => True := by
  unfold handedConflict; mut_tac
mut_register mut_handedConflict
theorem mut_reportLoan (c e m l) : PS p md (reportLoan c e m l) fun _ => True := by
  unfold reportLoan; mut_tac
mut_register mut_reportLoan
theorem mut_keepEntered (h) : PS p md (keepEntered h) fun _ => True := by unfold keepEntered; mut_tac
mut_register mut_keepEntered
theorem mut_entryLoans (h a l) : PS p md (entryLoans h a l) fun _ => True := by
  unfold entryLoans; mut_tac
mut_register mut_entryLoans
theorem mut_entryCheck (h a l) : PS p md (entryCheck h a l) fun _ => True := by unfold entryCheck; mut_tac
mut_register mut_entryCheck
theorem mut_crossFinally (blk : Expr → Check.M Info) (f u w e l) :
    PS p md (crossFinally blk f u w e l) fun _ => True := by
  unfold crossFinally; mut_tac
mut_register mut_crossFinally
theorem mut_ownedOut (t o l) : PS p md (ownedOut t o l) fun _ => True := by unfold ownedOut; mut_tac
mut_register mut_ownedOut
theorem mut_hold {t : CTy} (os l) (h : okm md t = true) : PS p md (hold t os l) fun _ => True := by
  unfold hold; mut_tac
atom_register ps mut_hold
theorem mut_release (m) : PS p md (release m) fun _ => True := by unfold release; mut_tac
mut_register mut_release
theorem mut_glueUnconsumed (s) : PS p md (glueUnconsumed s) fun _ => True := by
  unfold glueUnconsumed; mut_tac
mut_register mut_glueUnconsumed

/-- A value named for consumption: of a type the mode keeps or a `mut_ok` one. -/
theorem mut_ownedValue (x l) :
    PS p md (ownedValue x l) fun r => ∀ id t, r = some (id, t) → okmL md t = true ∨ mut_ok t = true := by
  unfold ownedValue
  refine mut_bind (mut_lookupLocal x) fun r _ => ?_
  split
  · refine mut_bind (mut_owned _) fun _ _ => ?_
    split
    · refine mut_bind (mut_local _) fun _ _ => mut_bind (mut_movedUse _ _ _) fun _ _ =>
        mut_pure fun _ _ h => by cases h
    · refine mut_bind (mut_checkDeps _ _) fun _ _ => mut_bind (mut_local _) fun l hl =>
        mut_pure fun _ _ h => by cases h; exact hl.elim .inl fun h => .inr h.2
  · exact mut_bind (mut_err _ _) fun _ _ => mut_pure fun _ _ h => by cases h
mut_register mut_ownedValue
/-- As `mut_ownedValue`, without its dependency check (`ownedLocal`). -/
theorem mut_ownedLocal (x l) :
    PS p md (ownedLocal x l) fun r => ∀ id t, r = some (id, t) → okmL md t = true ∨ mut_ok t = true := by
  unfold ownedLocal
  refine mut_bind (mut_lookupLocal x) fun r _ => ?_
  split
  · refine mut_bind (mut_owned _) fun _ _ => ?_
    split
    · refine mut_bind (mut_local _) fun _ _ => mut_bind (mut_movedUse _ _ _) fun _ _ =>
        mut_pure fun _ _ h => by cases h
    · refine mut_bind (mut_local _) fun l hl =>
        mut_pure fun _ _ h => by cases h; exact hl.elim .inl fun h => .inr h.2
  · exact mut_bind (mut_err _ _) fun _ _ => mut_pure fun _ _ h => by cases h
mut_register mut_ownedLocal

theorem lookup_run (s : St) (x : String) : (Check.lookup x).run s =
    (s.ctx.scopes.findSome? fun sc => (sc.reverse.find? (·.1 == x)).map (·.2), s) := rfl

/-- A read of a name no payload binder of the arm the mode is in is (`lookup`, by name). -/
theorem mut_checkVar (x l) (hx : md.bad x = false) : PS p md (checkVar x l) fun i => okm md i.ty = true := by
  unfold checkVar
  refine mut_ite (by mut_tac) ?_
  refine ps_of_psat fun s hs => ?_
  rw [psat_bind, lookup_run]
  dsimp only
  split
  · rename_i id hid
    rw [psat_bind, local_run]
    dsimp only
    have hok := mut_lookup_ok (mut_ctx_of hs) hid
    rw [hx] at hok
    simp only [Bool.false_eq_true, false_and, or_false] at hok
    refine psat_of_ps ?_ hs
    mut_tac
  · exact psat_of_ps (by mut_tac) hs
  · exact psat_of_ps (by mut_tac) hs
atom_register ps mut_checkVar

theorem mut_ownCheck (o l) : PS p md (ownCheck o l) fun _ => True := by unfold ownCheck; mut_tac
mut_register mut_ownCheck
theorem mut_lendCheck (w l) : PS p md (lendCheck w l) fun _ => True := by unfold lendCheck; mut_tac
mut_register mut_lendCheck

theorem mut_consumeCont (k l) :
    PS p md (consumeCont k l) fun r => ∀ u kk, r = some (u, kk) → mut_ok u = true := by
  unfold consumeCont
  refine mut_bind (mut_ownedValue k l) fun r hr => ?_
  rcases r with _ | ⟨id, t⟩
  · exact mut_pure fun _ _ h => by cases h
  · have ht := hr id t rfl
    dsimp only
    refine mut_bind_true (mut_setOwned _ _) fun _ => ?_
    revert ht
    split <;> intro ht
    · replace ht : _ ∧ _ := ht.elim okmL_cont fun h => by simpa [mut_ok] using h
      refine mut_bind_true mut_getFlow fun _ => mut_bind_true (mut_ownCheck _ _) fun _ => mut_pure ?_
      intro _ _ h
      cases h
      exact ht.1
    · exact mut_pure fun _ _ h => by cases h
    · exact mut_bind_true (mut_err _ _) fun _ => mut_pure fun _ _ h => by cases h
mut_register mut_consumeCont

theorem mut_some_fst {t : CTy} {s : Kind} (h : ∀ u kk, some (t, s) = some (u, kk) → mut_ok u = true) :
    mut_ok t = true := h t s rfl

theorem mut_shapeNode (x) : PS p md (shapeNode x) fun _ => True := by unfold shapeNode; mut_tac
mut_register mut_shapeNode
theorem mut_shapeExit (t r l) : PS p md (shapeExit t r l) fun _ => True := by unfold shapeExit; mut_tac
mut_register mut_shapeExit
theorem mut_argShape (i l) : PS p md (argShape i l) fun _ => True := by unfold argShape; mut_tac
mut_register mut_argShape
theorem mut_variantStorage (s) : PS p md (variantStorage s) fun _ => True := by
  unfold variantStorage; mut_tac
mut_register mut_variantStorage
theorem mut_variantNode (s) : PS p md (variantNode s) fun _ => True := by unfold variantNode; mut_tac
mut_register mut_variantNode
theorem mut_sharedNode : PS p md sharedNode fun _ => True := by unfold sharedNode; mut_tac
mut_register mut_sharedNode
theorem mut_shapeOf (ss b) : PS p md (shapeOf ss b) fun _ => True := by unfold shapeOf; mut_tac
mut_register mut_shapeOf
theorem mut_shapeNodes : PS p md shapeNodes fun _ => True := by unfold shapeNodes; mut_tac
mut_register mut_shapeNodes
theorem mut_shapeNodesFor (x) : PS p md (shapeNodesFor x) fun _ => True := by
  unfold shapeNodesFor; mut_tac
mut_register mut_shapeNodesFor
theorem mut_handedValue (t os a l) : PS p md (handedValue t os a l) fun _ => True := by
  unfold handedValue; mut_tac
mut_register mut_handedValue
theorem mut_addHanded (f) : PS p md (addHanded f) fun _ => True := by unfold addHanded; mut_tac
mut_register mut_addHanded
theorem mut_statesOf (u) : PS p md (statesOf u) fun _ => True := by unfold statesOf; mut_tac
mut_register mut_statesOf
theorem mut_opDeps (c o) : PS p md (opDeps c o) fun _ => True := by unfold opDeps; mut_tac
mut_register mut_opDeps
theorem mut_endScope (ha : md.isArm = false) : PS p md endScope fun _ => True := by
  unfold endScope; mut_tac
atom_register ps mut_endScope
theorem mut_resolveCaps (n l) : PS p md (resolveCaps n l) fun _ => True := by unfold resolveCaps; mut_tac
mut_register mut_resolveCaps
theorem mut_matchCapParams (ps g l) : PS p md (matchCapParams ps g l) fun _ => True := by
  unfold matchCapParams; mut_tac
mut_register mut_matchCapParams
theorem mut_summaryLoans (a g l) : PS p md (summaryLoans a g l) fun _ => True := by
  unfold summaryLoans; mut_tac
mut_register mut_summaryLoans
theorem mut_siteLoans (a g l) : PS p md (siteLoans a g l) fun _ => True := by
  unfold siteLoans; mut_tac
mut_register mut_siteLoans
theorem mut_renewLoan (l n) : PS p md (renewLoan l n) fun _ => True := by unfold renewLoan; mut_tac
mut_register mut_renewLoan
theorem mut_loseRoutes (w) : PS p md (loseRoutes w) fun _ => True := by unfold loseRoutes; mut_tac
mut_register mut_loseRoutes
theorem mut_endLoans (lp k n) : PS p md (endLoans lp k n) fun _ => True := by unfold endLoans; mut_tac
mut_register mut_endLoans
theorem mut_gainOrigins (q h w k n) : PS p md (gainOrigins q h w k n) fun _ => True := by
  unfold gainOrigins; mut_tac
mut_register mut_gainOrigins
theorem mut_gainAll (q g w n) : PS p md (gainAll q g w n) fun _ => True := by
  unfold gainAll; mut_tac
mut_register mut_gainAll
theorem mut_literalApart (q i n) : PS p md (literalApart q i n) fun j => j.ty = i.ty := by
  unfold literalApart; mut_tac
mut_register mut_literalApart
theorem mut_sharedEndsExclusive (lp l n) : PS p md (sharedEndsExclusive lp l n) fun _ => True := by
  unfold sharedEndsExclusive; mut_tac
mut_register mut_sharedEndsExclusive
theorem mut_writerEndsLoansAs (e w k n) : PS p md (writerEndsLoansAs e w k n) fun _ => True := by
  unfold writerEndsLoansAs; mut_tac
mut_register mut_writerEndsLoansAs
theorem mut_heldMutEndsLoans (lp k s n) : PS p md (heldMutEndsLoans lp k s n) fun _ => True := by
  unfold heldMutEndsLoans; mut_tac
mut_register mut_heldMutEndsLoans
theorem mut_heldMutStep (lp k l e n) : PS p md (heldMutStep lp k l e n) fun _ => True := by
  unfold heldMutStep; mut_tac
mut_register mut_heldMutStep
theorem mut_movedEndsReborrows (os r n) : PS p md (movedEndsReborrows os r n) fun _ => True := by
  unfold movedEndsReborrows; mut_tac
mut_register mut_movedEndsReborrows
theorem mut_receivedEndsReborrows (q t os n) :
    PS p md (receivedEndsReborrows q t os n) fun _ => True := by
  unfold receivedEndsReborrows; mut_tac
mut_register mut_receivedEndsReborrows
theorem mut_useEndsReborrows (q t pl os n) : PS p md (useEndsReborrows q t pl os n) fun _ => True := by
  unfold useEndsReborrows; mut_tac
mut_register mut_useEndsReborrows
theorem mut_placeWriter (r) : PS p md (placeWriter r) fun _ => True := by unfold placeWriter; mut_tac
mut_register mut_placeWriter
theorem mut_retireVariantsBut (ts k a) : PS p md (retireVariantsBut ts k a) fun _ => True := by
  unfold retireVariantsBut; mut_tac
mut_register mut_retireVariantsBut
theorem mut_retireVariantsBy (ts k w q) : PS p md (retireVariantsBy ts k w q) fun _ => True := by
  unfold retireVariantsBy; mut_tac
mut_register mut_retireVariantsBy
theorem mut_takeFooting : PS p md takeFooting fun _ => True := by unfold takeFooting; mut_tac
mut_register mut_takeFooting
theorem mut_markFooted (f a) : PS p md (markFooted f a) fun _ => True := by
  unfold markFooted; mut_tac
mut_register mut_markFooted
theorem mut_takeFooted : PS p md takeFooted fun _ => True := by unfold takeFooted; mut_tac
mut_register mut_takeFooted
theorem mut_takeReservedArg : PS p md takeReservedArg fun _ => True := by
  unfold takeReservedArg; mut_tac
mut_register mut_takeReservedArg
theorem mut_noteRoute (q l lp) : PS p md (noteRoute q l lp) fun _ => True := by
  unfold noteRoute; mut_tac
mut_register mut_noteRoute
theorem mut_noteResultRoute (q l ss st) : PS p md (noteResultRoute q l ss st) fun _ => True := by
  unfold noteResultRoute; mut_tac
mut_register mut_noteResultRoute
theorem mut_noteScrut (q x) : PS p md (noteScrut q x) fun _ => True := by unfold noteScrut; mut_tac
mut_register mut_noteScrut
theorem mut_noteParts (q v ids) : PS p md (noteParts q v ids) fun _ => True := by
  unfold noteParts; mut_tac
mut_register mut_noteParts
theorem mut_takeLoan (q e l r b ps) : PS p md (takeLoan q e l r b ps) fun _ => True := by
  unfold takeLoan; mut_tac
mut_register mut_takeLoan

theorem mut_holderCopy (q r l) : PS p md (holderCopy q r l) fun _ => True := by
  unfold holderCopy; mut_tac
mut_register mut_holderCopy
/-- `copyReborrow` changes only the loans and the origins: it returns its argument's type. -/
theorem mut_copyReborrow (q pl f i l) : PS p md (copyReborrow q pl f i l) fun j => j.ty = i.ty := by
  unfold copyReborrow; mut_tac
mut_register mut_copyReborrow
theorem mut_scopeEndEscape (m b bl i l) : PS p md (scopeEndEscape m b bl i l) fun _ => True := by
  unfold scopeEndEscape; mut_tac
mut_register mut_scopeEndEscape
theorem mut_placeStorage (q) : PS p md (placeStorage q) fun _ => True := by
  unfold placeStorage; mut_tac
mut_register mut_placeStorage
theorem mut_paramPath (q) : PS p md (paramPath q) fun _ => True := by
  induction q with
  | field r f ih => cases r <;> simp only [paramPath] <;> mut_tac
  | deref r ih => cases r <;> simp only [paramPath] <;> mut_tac
  | _ => simp only [paramPath]; mut_tac
mut_register mut_paramPath
theorem mut_noteWrite (q f) : PS p md (noteWrite q f) fun _ => True := by unfold noteWrite; mut_tac
mut_register mut_noteWrite
theorem mut_noteReachesAll (r) : PS p md (noteReachesAll r) fun _ => True := by
  unfold noteReachesAll; mut_tac
mut_register mut_noteReachesAll
theorem mut_noteLent (q f) : PS p md (noteLent q f) fun _ => True := by unfold noteLent; mut_tac
mut_register mut_noteLent
theorem mut_noteHanded (a t os f) : PS p md (noteHanded a t os f) fun _ => True := by
  unfold noteHanded; mut_tac
mut_register mut_noteHanded
theorem mut_placeOrigins (q) : PS p md (placeOrigins q) fun _ => True := by
  unfold placeOrigins; mut_tac
mut_register mut_placeOrigins
theorem mut_noteMutRead (q a i) : PS p md (noteMutRead q a i) fun _ => True := by
  unfold noteMutRead; mut_tac
mut_register mut_noteMutRead

theorem mut_resultLoan (t os l) : PS p md (resultLoan t os l) fun _ => True := by
  unfold resultLoan; mut_tac
mut_register mut_resultLoan
theorem mut_opDepsOf (ci r) : PS p md (opDepsOf ci r) fun _ => True := by unfold opDepsOf; mut_tac
mut_register mut_opDepsOf
theorem mut_instanceLends (q ci) : PS p md (instanceLends q ci) fun _ => True := by
  unfold instanceLends; mut_tac
mut_register mut_instanceLends
theorem mut_lentAt (a t os) : PS p md (lentAt a t os) fun _ => True := by
  unfold lentAt; mut_tac
mut_register mut_lentAt
theorem mut_storeIntoLent (cs ts oss l) : PS p md (storeIntoLent cs ts oss l) fun _ => True := by
  unfold storeIntoLent; mut_tac
mut_register mut_storeIntoLent
theorem mut_writeBack (ts hs oss ls hd ex l g) :
    PS p md (writeBack ts hs oss ls hd ex l g) fun _ => True := by
  unfold writeBack; mut_tac
mut_register mut_writeBack
theorem mut_unseenStore (ts hs oss ls st l) : PS p md (unseenStore ts hs oss ls st l) fun _ => True := by
  unfold unseenStore; mut_tac
mut_register mut_unseenStore
theorem mut_handedBy (oss) : PS p md (handedBy oss) fun _ => True := by unfold handedBy; mut_tac
mut_register mut_handedBy
theorem mut_operandTarget (a t os) : PS p md (operandTarget a t os) fun _ => True := by
  unfold operandTarget; mut_tac
mut_register mut_operandTarget
theorem mut_writeBehind (t k n) : PS p md (writeBehind t k n) fun _ => True := by
  unfold writeBehind; mut_tac
mut_register mut_writeBehind
theorem mut_activateOperands (as ts fs oss n) :
    PS p md (activateOperands as ts fs oss n) fun _ => True := by
  unfold activateOperands; mut_tac
mut_register mut_activateOperands
theorem mut_writerEndsLoans (o w k n) : PS p md (writerEndsLoans o w k n) fun _ => True := by
  unfold writerEndsLoans; mut_tac
mut_register mut_writerEndsLoans
theorem mut_instanceEndsLoans (n k l) : PS p md (instanceEndsLoans n k l) fun _ => True := by
  unfold instanceEndsLoans; mut_tac
mut_register mut_instanceEndsLoans
theorem mut_entryEnds (q h) {a : Check.M (List (List Nat))} (ha : PS p md a fun _ => True) (l) :
    PS p md (entryEnds q h a l) fun _ => True := by
  unfold entryEnds; mut_tac
mut_register mut_entryEnds
theorem mut_entryEnds_one (q h) {os : Check.M (List Nat)} (hos : PS p md os fun _ => True) (l) :
    PS p md (entryEnds q h (do return [← os]) l) fun _ => True := by
  unfold entryEnds; mut_tac
theorem mut_entryEnds_pure (q h a l) : PS p md (entryEnds q h (pure a) l) fun _ => True := by
  unfold entryEnds; mut_tac
mut_register mut_entryEnds_pure
theorem mut_exitEnds (q w n l) : PS p md (exitEnds q w n l) fun _ => True := by
  unfold exitEnds; mut_tac
mut_register mut_exitEnds
theorem mut_heldAfter (q m os) : PS p md (heldAfter q m os) fun _ => True := by
  unfold heldAfter; mut_tac
mut_register mut_heldAfter
theorem mut_destroyEnds (q t) {os : Check.M (List Nat)} (hos : PS p md os fun _ => True) (l) :
    PS p md (destroyEnds q t os l) fun _ => True := by
  unfold destroyEnds; mut_tac
mut_register mut_destroyEnds
theorem mut_ownWriter (a) : PS p md (ownWriter a) fun _ => True := by unfold ownWriter; mut_tac
mut_register mut_ownWriter
theorem mut_handingCheck (as ts oss h fs ks l) :
    PS p md (handingCheck as ts oss h fs ks l) fun _ => True := by
  unfold handingCheck; mut_tac
mut_register mut_handingCheck
/-- What a unit receives binds nothing in a program without `&mut` (`usesMut`), the muted
modes' programs. -/
theorem mut_clauseReceive (q x t fr lv r) (hum : Check.usesMut q = false) :
    PS p md (clauseReceive q x t fr lv r) fun _ => True := by
  rw [clauseReceive_free hum]; exact mut_pure trivial
atom_register ps mut_clauseReceive
theorem mut_receiveSelf (q fs) (hum : Check.usesMut q = false) :
    PS p md (receiveSelf q fs) fun _ => True := by
  rw [receiveSelf_free hum]; exact mut_pure trivial
atom_register ps mut_receiveSelf
theorem mut_mutOperands (as ts pts es oss h fs ks c l g) :
    PS p md (mutOperands as ts pts es oss h fs ks c l g) fun _ => True := by
  unfold mutOperands; mut_tac
mut_register mut_mutOperands
theorem mut_storedThrough (i o ex l) : PS p md (storedThrough i o ex l) fun _ => True := by
  unfold storedThrough; mut_tac
mut_register mut_storedThrough
theorem mut_capsThrough (q) : PS p md (capsThrough q) fun _ => True := by
  unfold capsThrough; mut_tac
mut_register mut_capsThrough
theorem mut_noteWithin (q o ps) : PS p md (noteWithin q o ps) fun _ => True := by
  unfold noteWithin; mut_tac
mut_register mut_noteWithin
theorem mut_takeWithin (q) : PS p md (takeWithin q) fun _ => True := by unfold takeWithin; mut_tac
mut_register mut_takeWithin
theorem mut_noteInstance (q u w) : PS p md (noteInstance q u w) fun _ => True := by
  unfold noteInstance; mut_tac
mut_register mut_noteInstance
theorem mut_callFooting (q as) : PS p md (callFooting q as) fun _ => True := by
  unfold callFooting; mut_tac
mut_register mut_callFooting
theorem mut_opsFooting (q as) : PS p md (opsFooting q as) fun _ => True := by
  unfold opsFooting; mut_tac
mut_register mut_opsFooting
theorem mut_endArgs (as) : PS p md (endArgs as) fun _ => True := by
  unfold endArgs; mut_tac
mut_register mut_endArgs
theorem mut_opsChecked (as oss) : PS p md (opsChecked as oss) fun _ => True := by
  unfold opsChecked; mut_tac
mut_register mut_opsChecked
theorem mut_valueOperands (q fd oss) : PS p md (valueOperands q fd oss) fun _ => True := by
  unfold valueOperands; mut_tac
mut_register mut_valueOperands
theorem mut_callOperands (q f as ts pts es oss got l) :
    PS p md (callOperands q f as ts pts es oss got l) fun _ => True := by
  unfold callOperands; mut_tac
mut_register mut_callOperands
theorem mut_callStores (q r b l) : PS p md (callStores q r b l) fun _ => True := by
  unfold callStores; mut_tac
mut_register mut_callStores
theorem mut_withOperands (q as ts fts oss inst w l) :
    PS p md (withOperands q as ts fts oss inst w l) fun _ => True := by
  unfold withOperands; mut_tac
mut_register mut_withOperands
theorem mut_performOperands (q as ts pts oss ci r l) :
    PS p md (performOperands q as ts pts oss ci r l) fun _ => True := by
  unfold performOperands; mut_tac
mut_register mut_performOperands
theorem mut_performDeps (q ci op od r ts hs oss ls l) :
    PS p md (performDeps q ci op od r ts hs oss ls l) fun _ => True := by
  unfold performDeps; mut_tac
mut_register mut_performDeps
theorem mut_loanResult (b t os l) : PS p md (loanResult b t os l) fun _ => True := by
  unfold loanResult; mut_tac
mut_register mut_loanResult
theorem mut_keptOperands (q as ts oss t os l) :
    PS p md (keptOperands q as ts oss t os l) fun _ => True := by
  unfold keptOperands; mut_tac
mut_register mut_keptOperands

theorem mut_instSummary (u) : PS p md (instSummary u) mut_sum := by
  unfold instSummary
  have tail : PS p md (do let d ← get; pure ((d.known.lookup u).getD {})) mut_sum := by
    refine mut_bind mut_get fun s' hs' => mut_pure ?_
    cases h : s'.known.lookup u with
    | none => intro hi h'; cases h'
    | some sm =>
      intro hi h1 t h2
      exact hs'.known (u, sm) (mut_lookup_mem h) hi h1 t h2
  refine mut_bind mut_get fun s hs => ?_
  dsimp only
  split
  · rename_i hc
    refine mut_bind (mut_set ⟨hs.prog, hs.known, ?_, hs.locals, hs.clause, hs.hint, hs.abortTys⟩)
      fun _ _ => tail
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    refine List.nodup_append.2 ⟨hs.reached, (List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩), fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    rintro rfl
    have : s.reached.contains a = true := List.contains_iff_mem.2 ha
    rw [hc.2] at this
    exact Bool.noConfusion this
  · exact tail
mut_register mut_instSummary

theorem mut_calleeSummary (fd) : PS p md (calleeSummary fd) fun _ => True := by
  unfold calleeSummary; mut_tac
mut_register mut_calleeSummary
theorem mut_supplyCheck (w ps g b l) : PS p md (supplyCheck w ps g b l) fun _ => True := by
  unfold supplyCheck; mut_tac
mut_register mut_supplyCheck
theorem mut_diverges (u) : PS p md (diverges u) fun _ => True := by unfold diverges; mut_tac
mut_register mut_diverges
theorem mut_frameAllocCall (fd f e l) : PS p md (frameAllocCall fd f e l) fun _ => True := by
  unfold frameAllocCall; mut_tac
mut_register mut_frameAllocCall
theorem mut_handlerSummary (h) : PS p md (handlerSummary h) mut_sum := by
  unfold handlerSummary
  refine mut_bind (mut_instSummary _) fun sm hsm => mut_bind mut_get fun _ _ => ?_
  split
  · exact mut_pure hsm
  · refine mut_bind mut_prog fun _ _ => mut_pure ?_
    intro hi h t ht
    cases h; cases ht
mut_register mut_handlerSummary
theorem mut_glueSummary (h) : PS p md (glueSummary h) fun _ => True := by unfold glueSummary; mut_tac
mut_register mut_glueSummary
theorem mut_answerLoud (t) : PS p md (answerLoud t) fun _ => True := by
  unfold answerLoud; mut_tac
mut_register mut_answerLoud
theorem mut_answerLacks (t) : PS p md (answerLacks t) fun _ => True := by
  unfold answerLacks; mut_tac
mut_register mut_answerLacks
theorem mut_glueInstance (sd g l) : PS p md (glueInstance sd g l) fun _ => True := by
  unfold glueInstance; mut_tac
mut_register mut_glueInstance
theorem mut_capForEffect (e) : PS p md (capForEffect e) fun _ => True := by unfold capForEffect; mut_tac
mut_register mut_capForEffect
theorem mut_dropsCaps (tp w l) : PS p md (dropsCaps tp w l) fun _ => True := by
  unfold dropsCaps; mut_tac
mut_register mut_dropsCaps
theorem mut_destroyParam (q t c s l) : PS p md (destroyParam q t c s l) fun _ => True := by
  unfold destroyParam; mut_tac
mut_register mut_destroyParam
theorem mut_noteParam (q t) : PS p md (noteParam q t) fun _ => True := by
  unfold noteParam; mut_tac
mut_register mut_noteParam
theorem mut_unitDestroys (q) : PS p md (unitDestroys q) fun _ => True := by
  unfold unitDestroys; mut_tac
mut_register mut_unitDestroys
set_option maxHeartbeats 2000000 in
theorem mut_targDrops (tp a s d l) : PS p md (targDrops tp a s d l) fun _ => True := by
  unfold targDrops; mut_tac
mut_register mut_targDrops
set_option maxHeartbeats 2000000 in
theorem mut_callInst (q fd t g) : PS p md (callInst q fd t g) fun _ => True := by
  unfold callInst; mut_tac
mut_register mut_callInst
theorem mut_storageReach (o) : PS p md (storageReach o) fun _ => True := by
  unfold storageReach; mut_tac
mut_register mut_storageReach
theorem mut_callResultOrigins (q fd xs ps oss r) :
    PS p md (callResultOrigins q fd xs ps oss r) fun _ => True := by
  unfold callResultOrigins; mut_tac
mut_register mut_callResultOrigins
theorem mut_callOwners (q r ts) : PS p md (callOwners q r ts) fun _ => True := by
  unfold callOwners; mut_tac
mut_register mut_callOwners
theorem mut_ambientId : PS p md ambientId fun _ => True := by unfold ambientId; mut_tac
mut_register mut_ambientId
theorem mut_unitRegions : PS p md unitRegions fun _ => True := by unfold unitRegions; mut_tac
mut_register mut_unitRegions
theorem mut_regionId (r) : PS p md (regionId r) fun _ => True := by unfold regionId; mut_tac
mut_register mut_regionId
theorem mut_writtenTy (t l) : PS p md (writtenTy t l) fun _ => True := by unfold writtenTy; mut_tac
mut_register mut_writtenTy
theorem mut_freshRegion (x) : PS p md (freshRegion x) fun _ => True := by unfold freshRegion; mut_tac
mut_register mut_freshRegion
/-- An owner binder's branded type is its type, an owner's, which every mode keeps (a clause's
owner parameter, `chkClause`), or a tracked or pool owner's given a brand. -/
theorem mut_brandOwner (q x t) : PS p md (brandOwner q x t) fun t' =>
    t' = t ∨ (okm md t' = true ∧ mut_rk t' = true) ∨
      (∃ a ts, (t = .tracked none ts ∧ t' = .tracked (some a) ts) ∨
        (t = .pool none ts ∧ t' = .pool (some a) ts)) := by
  unfold brandOwner; mut_tac
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl ⟨by cases md <;> rfl, rfl⟩)
    | exact Or.inr (Or.inr ⟨_, _, Or.inl ⟨rfl, rfl⟩⟩)
    | exact Or.inr (Or.inr ⟨_, _, Or.inr ⟨rfl, rfl⟩⟩)
mut_register mut_brandOwner
theorem mut_liveOwner (o l) : PS p md (liveOwner o l) fun _ => True := by unfold liveOwner; mut_tac
mut_register mut_liveOwner
theorem mut_backingsOf (os) : PS p md (backingsOf os) fun _ => True := by unfold backingsOf; mut_tac
mut_register mut_backingsOf
theorem mut_enterBackings (os a l) : PS p md (enterBackings os a l) fun _ => True := by unfold enterBackings; mut_tac
mut_register mut_enterBackings
theorem mut_releaseValue (t os w u a l) : PS p md (releaseValue t os w u a l) fun _ => True := by unfold releaseValue; mut_tac
mut_register mut_releaseValue
theorem mut_letRegionEnd (q i b t l e) : PS p md (letRegionEnd q i b t l e) fun _ => True := by unfold letRegionEnd; mut_tac
mut_register mut_letRegionEnd
theorem mut_stmtRelease (q t os l) : PS p md (stmtRelease q t os l) fun _ => True := by unfold stmtRelease; mut_tac
mut_register mut_stmtRelease
theorem mut_ownerRegionEscape (q ps ts) : PS p md (ownerRegionEscape q ps ts) fun _ => True := by
  unfold ownerRegionEscape; mut_tac
mut_register mut_ownerRegionEscape
theorem mut_resultLoans (q r l) : PS p md (resultLoans q r l) fun _ => True := by
  unfold resultLoans; mut_tac
mut_register mut_resultLoans
theorem mut_paramRelease (q ps l) : PS p md (paramRelease q ps l) fun _ => True := by
  unfold paramRelease; mut_tac
mut_register mut_paramRelease
theorem mut_clauseExit (q ps t l) : PS p md (clauseExit q ps t l) fun _ => True := by
  unfold clauseExit; mut_tac
mut_register mut_clauseExit
theorem mut_pathDiesOwed (q l) : PS p md (pathDiesOwed q l) fun _ => True := by unfold pathDiesOwed; mut_tac
mut_register mut_pathDiesOwed
theorem mut_handedRegions (q b os t l) : PS p md (handedRegions q b os t l) fun _ => True := by
  unfold handedRegions; mut_tac
mut_register mut_handedRegions
theorem mut_capRegion (c) : PS p md (capRegion c) fun _ => True := by unfold capRegion; mut_tac
mut_register mut_capRegion
theorem mut_withFieldTys (q h) : PS p md (withFieldTys q h) fun _ => True := by
  unfold withFieldTys; mut_tac
mut_register mut_withFieldTys
theorem mut_withHomeExit (q) : PS p md (withHomeExit q) fun _ => True := by
  unfold withHomeExit; mut_tac
mut_register mut_withHomeExit
theorem mut_withFieldFix (q h i sr f t l) : PS p md (withFieldFix q h i sr f t l) fun _ => True := by
  unfold withFieldFix; mut_tac
mut_register mut_withFieldFix
theorem mut_regionCap (o a l) : PS p md (regionCap o a l) fun _ => True := by unfold regionCap; mut_tac
mut_register mut_regionCap
theorem mut_resolveCapsR (n l) : PS p md (resolveCapsR n l) fun _ => True := by unfold resolveCapsR; mut_tac
mut_register mut_resolveCapsR
theorem mut_resolveCapsG (q n l) : PS p md (resolveCapsG q n l) fun _ => True := by unfold resolveCapsG; mut_tac
mut_register mut_resolveCapsG
theorem mut_recheckCaps (n g l) : PS p md (recheckCaps n g l) fun _ => True := by unfold recheckCaps; mut_tac
mut_register mut_recheckCaps
theorem mut_recheckCapsG (q n g l) : PS p md (recheckCapsG q n g l) fun _ => True := by unfold recheckCapsG; mut_tac
mut_register mut_recheckCapsG
theorem mut_callAfterArgs (q n g t o l) : PS p md (callAfterArgs q n g t o l) fun _ => True := by unfold callAfterArgs; mut_tac
mut_register mut_callAfterArgs
theorem mut_withRegion (q h i sr n u l) : PS p md (withRegion q h i sr n u l) fun _ => True := by
  unfold withRegion; mut_tac
mut_register mut_withRegion
theorem mut_withRegionEnd (q sr t l) : PS p md (withRegionEnd q sr t l) fun _ => True := by
  unfold withRegionEnd; mut_tac
mut_register mut_withRegionEnd
theorem mut_ownerDestroy (q i t l) : PS p md (ownerDestroy q i t l) fun _ => True := by unfold ownerDestroy; mut_tac
mut_register mut_ownerDestroy
theorem mut_chkOwnerNew (t l c) : PS p md (chkOwnerNew t l c) fun _ => True := by unfold chkOwnerNew; mut_tac
mut_register mut_chkOwnerNew
theorem mut_boxFrees (q t s l) : PS p md (boxFrees q t s l) fun _ => True := by
  unfold boxFrees; mut_tac
mut_register mut_boxFrees
set_option maxHeartbeats 4000000 in
theorem mut_destroyValue (blk : Expr → Check.M Info)
    (hblk : ∀ e, codeT e = true → (md.strict = true → bfree e = true) → md.gok = true →
      PS p md (blk e) fun _ => True)
    (l c x t) (os : Check.M (List Nat)) (hos : PS p md os fun _ => True) :
    PS p md (destroyValue blk l c x t os) fun i => okm md i.ty = true := by
  unfold destroyValue; mut_tac
  all_goals try exact mut_entryEnds_one _ _ hos _
  all_goals try exact mut_destroyEnds _ _ hos _
  all_goals first | exact mut_pointCheck blk hblk _ _ _ | exact okm_of_ok _ (by rfl) (by rfl)
theorem mut_chkDestroy (blk : Expr → Check.M Info)
    (hblk : ∀ e, codeT e = true → (md.strict = true → bfree e = true) → md.gok = true →
      PS p md (blk e) fun _ => True)
    (l c x) : PS p md (chkDestroy blk l c x) fun i => okm md i.ty = true := by
  unfold chkDestroy; mut_tac
  all_goals exact mut_destroyValue blk hblk _ _ _ _ _ (by mut_tac)
theorem mut_resumeCheck (hi h e lv l) : PS p md (resumeCheck hi h e lv l) fun _ => True := by
  unfold resumeCheck; mut_tac
mut_register mut_resumeCheck
theorem mut_cancelCheck (h e u lv a l) : PS p md (cancelCheck h e u lv a l) fun _ => True := by
  unfold cancelCheck; mut_tac
mut_register mut_cancelCheck
theorem mut_handlerSig (h ed i) : PS p md (handlerSig h ed i) fun _ => True := by unfold handlerSig; mut_tac
mut_register mut_handlerSig
theorem mut_sigWhy (h i) : PS p md (sigWhy h i) fun _ => True := by unfold sigWhy; mut_tac
mut_register mut_sigWhy

end

/-! ## W₂ and W₃ programs -/

theorem mut_of_tyW2 {t : Ty} (h : W2.tyW2 t = true) : mut_ok (CTy.of t) = true := by
  cases t <;> simp_all [W2.tyW2, CTy.of, mut_ok]

theorem mut_of_tyW4' : ∀ {t : Ty}, W4.tyW4 t = true →
    mut_ok (CTy.of t) = true ∧ (CTy.of t).hasErr = false
  | .ref u, h => by
    have ih := mut_of_tyW4' (t := u) (by simpa [W4.tyW4] using h)
    simp [CTy.of, mut_ok, CTy.hasErr, ih.1, ih.2, isAnswer_of]
  | .unit, _ | .int, _ | .bool, _ | .str, _ | .never, _ | .struct _, _ | .enum _, _ => by
    simp [CTy.of, mut_ok, CTy.hasErr]
  | .cont .., h | .queue .., h => by simp [W4.tyW4, W2.tyW2] at h

/-- A W₄ local type (a W₂ one or a shared borrow of one). -/
theorem mut_of_tyW4 {t : Ty} (h : W4.tyW4 t = true) : mut_ok (CTy.of t) = true :=
  (mut_of_tyW4' h).1

theorem mut_of_retW4 {t : Ty} (h : W4.retW4 t = true) : mut_ok (CTy.of t) = true := by
  by_cases hn : t = .never
  · subst hn; rfl
  · exact mut_of_tyW4 (tyW4_of_retW4 h hn)

/-- A `cont` binder's type, whose result is an op's. -/
theorem mut_cont_retW4 {t : Ty} (k : Kind) (h : W4.retW4 t = true) : mut_ok (.cont (CTy.of t) k) = true := by
  by_cases hn : t = .never
  · subst hn; rfl
  · obtain ⟨h1, h2⟩ := mut_of_tyW4' (tyW4_of_retW4 h hn)
    simp [mut_ok, h1, h2]

/-- The parameter and result types of an op the refinement covers (`DeclW3.opSig`). -/
def mut_op (od : OpDecl) : Prop := (∀ q ∈ od.params, W4.tyW4 q.ty = true) ∧ W4.retW4 od.ret = true

/-- What the checker meets in a handler the refinement covers: fields of W₄ types (slice B),
clauses with W₄
parameter types and bodies of S1 code (a non-suspending clause's) or tails of the clause's `cont`
binder (`tailS`, a suspending one's, which may hold `match &*o`, decision 3521), a W₂ `finally`;
a `finally` borrows nothing (`bfree`, S1b), a clause body as `clauseB` admits (decision 3520). -/
def mut_hd (h : HandlerDecl) : Prop :=
  (∀ q ∈ h.fields, W4.tyW4 q.ty = true) ∧
    (∀ cl ∈ h.clauses, (∀ q ∈ cl.params, W4.tyW4 q.ty = true) ∧ codeT cl.body = true ∧
      clauseB cl = true ∧ (W2.kindS cl.kind = false → codeS1 cl.body = true) ∧
      (W2.kindS cl.kind = true → ∃ kn, cl.cont = some kn ∧ tailS kn cl.body = true)) ∧
    ∀ fb, h.finBody = some fb → codeS1 fb = true ∧ bfree fb = true

/-- A clause context's fields are of W₄ types (`mut_cl`), a handler's (`FieldsW4.of`). -/
def FieldsW4 (cl : ClauseCtx) : Prop := ∀ q ∈ cl.fields, W4.tyW4 q.ty = true

theorem FieldsW4.of {cl : ClauseCtx} {h : HandlerDecl} (hh : mut_hd h) (e : cl.fields = h.fields) :
    FieldsW4 cl := fun q hq => hh.1 q (e ▸ hq)

section
variable {p : Program} {md : Md}

theorem mut_frag (hd : DeclW3 p) :
    (∀ fd ∈ p.fns, codeS1 fd.body = true ∧ (∀ q ∈ fd.params, W4.tyW4 q.ty = true) ∧
      W4.retW4 fd.ret = true) ∧
    (∀ sd ∈ p.structs, ∀ b, sd.drop = some b → codeS1 b = true) ∧
    (∀ h ∈ p.handlers, (∀ q ∈ h.fields, W4.tyW4 q.ty = true) → mut_hd h) ∧
    (∀ ed ∈ p.effects, ∀ od ∈ ed.ops, mut_op od) := by
  refine ⟨fun fd hfd => ⟨hd.fnBody fd hfd, (hd.fnSig fd hfd).1, (hd.fnSig fd hfd).2⟩,
    fun sd hsd b hb => ?_, fun h hh hfs => ?_,
    fun ed hed od hod => ⟨(hd.opSig ed hed od hod).1, (hd.opSig ed hed od hod).2⟩⟩
  · have h5 := hd.dropBody sd hsd
    rw [hb] at h5
    simpa using h5
  · refine ⟨hfs, fun cl hcl => ?_,
      fun fb hfb => ⟨hd.finBody h hh fb hfb, hd.finFree h hh fb hfb⟩⟩
    obtain ⟨hb2, hb3⟩ := hd.clauseBody h hh cl hcl
    refine ⟨hd.clauseSig h hh cl hcl, ?_⟩
    cases hk : W2.kindS cl.kind
    · exact ⟨codeT_of_code _ (hb2 hk), hd.clauseFree h hh cl hcl hk, fun _ => hb2 hk,
        fun e => (by cases e)⟩
    · obtain ⟨kn, hkn, -, -, ht⟩ := hb3 hk
      exact ⟨codeT_of_tailS kn _ ht, hd.suspB h hh cl hcl hk, fun e => (by cases e),
        fun _ => ⟨kn, hkn, ht⟩⟩

theorem mut_fnDecl (hd : DeclW3 p) {f : String} {fd : FnDecl} (h : fnDecl p f = some fd) :
    codeS1 fd.body = true ∧ (∀ q ∈ fd.params, W4.tyW4 q.ty = true) ∧ W4.retW4 fd.ret = true :=
  (mut_frag hd).1 fd (List.mem_of_find?_eq_some h)

/-- A handler the refinement covers is `mut_hd` (its fields' types from `FragW4R`, slice B). -/
theorem mut_handlerDecl (hfr : FragW4R p) (hd : DeclW3 p) {n : String} {h : HandlerDecl}
    (hh : handlerDecl p n = some h) : mut_hd h :=
  have hm := List.mem_of_find?_eq_some hh
  (mut_frag hd).2.2.1 h hm fun q hq => W4.tyW4_of_tyW2 (fragR_fields hfr hm q hq)

theorem mut_effectDecl (hd : DeclW3 p) {n : String} {ed : EffectDecl}
    (he : effectDecl p n = some ed) : ∀ od ∈ ed.ops, mut_op od :=
  (mut_frag hd).2.2.2 ed (List.mem_of_find?_eq_some he)

theorem mut_opDecl (hd : DeclW3 p) {e o : String} {od : OpDecl} (h : opDecl p e o = some od) :
    mut_op od := by
  unfold opDecl at h
  cases he : effectDecl p e with
  | none => rw [he] at h; cases h
  | some ed =>
    rw [he] at h
    exact mut_effectDecl hd he od (List.mem_of_find?_eq_some h)

theorem mut_join {a b t : CTy} (h : a.join b = some t) (ha : okm md a = true) (hb : okm md b = true) :
    okm md t = true := by
  unfold CTy.join at h
  split at h <;> (try split at h) <;> (try cases h) <;>
    first | assumption | exact okm_of_ok _ (by rfl) (by rfl) | (have := okm_ownedIn ha; simp_all; done) | (cases md <;> simp_all [okm, mut_wk, mut_ok])

theorem mut_zip_fst {ps : List Param} {l2 : List CTy} {l3 : List Expr} {a : (CTy × CTy) × Expr}
    (hps : ∀ q ∈ ps, W4.tyW4 q.ty = true) (h : a ∈ ((ps.map fun prm => CTy.of prm.ty).zip l2).zip l3) :
    mut_ok a.1.1 = true := by
  obtain ⟨⟨t1, t2⟩, e⟩ := a
  have h1 := (List.of_mem_zip (List.of_mem_zip h).1).1
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
  exact mut_of_tyW4 (hps q hq)

theorem mut_zip_snd {l1 l2 : List CTy} {l3 : List Expr} {a : (CTy × CTy) × Expr}
    (h2 : ∀ t ∈ l2, okm md t = true) (h : a ∈ (l1.zip l2).zip l3) : okm md a.1.2 = true :=
  h2 _ (List.of_mem_zip (List.of_mem_zip h).1).2

theorem mut_ctx_clause {c : Ctx} {cl : ClauseCtx} (hc : mut_ctx md c) (h : c.clause = some cl) :
    mut_ok cl.withTy = true := (hc.2.1.2 cl h).1

/-- What `resume` returns outside a clause: `finally`'s resume type, or `()`. -/
theorem mut_resume_getD {c : Ctx} (hc : mut_ctx md c) : mut_ok (c.resumeTy.getD .unit) = true := by
  cases h : c.resumeTy with
  | none => rfl
  | some t => exact hc.2.2.1 t h

macro_rules | `(tactic| mut_side) => `(tactic| exact mut_resume_getD ‹_›)
macro_rules | `(tactic| mut_side) => `(tactic| (refine okm_of_ok _ ?_ ?_ <;> mut_side))

macro_rules | `(tactic| mut_side) => `(tactic| exact mut_ctx_clause ‹_› ‹_›)
macro_rules
  | `(tactic| mut_mod) => `(tactic| (apply mut_modify; intro _ hs; exact ⟨hs.prog, hs.known, hs.reached, hs.locals, hs.clause, hs.hint, fun _t _ht => (List.mem_append.1 _ht).elim (hs.abortTys _t) (fun _h => by rw [List.mem_singleton.1 _h]; intro _he; first | assumption | exact mut_abort_ok (‹mut_ctx _ _›).2 ‹_› ‹_› _he)⟩))
macro_rules
  | `(tactic| mut_mod) => `(tactic| (apply mut_modify; intro _ hs; exact ⟨hs.prog, hs.known, hs.reached, hs.locals, hs.clause, hs.hint, fun _t _ht => hs.abortTys _t (List.mem_of_mem_take _ht)⟩))
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_zip_snd ‹_› ‹_›)
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_zip_fst (mut_fnDecl ‹_› ‹_›).2.1 ‹_›)
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_zip_fst (mut_opDecl ‹_› ‹_›).1 ‹_›)
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_of_retW4 (mut_fnDecl ‹_› ‹_›).2.2)
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_of_retW4 (mut_opDecl ‹_› ‹_›).2)
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_join ‹_› ‹_› ‹_›)
macro_rules | `(tactic| mut_side) => `(tactic| exact mut_of_tyW2 (by simpa using ‹Option.all W2.tyW2 (some _) = true›))

theorem mut_saveUnit : PS p md saveUnit fun v => mut_ctx md v.ctx := by
  unfold saveUnit
  exact mut_bind mut_get fun s hs => mut_pure (mut_ctx_of hs)
mut_register mut_saveUnit

theorem mut_restoreUnit {v : Saved} (h : mut_ctx md v.ctx) : PS p md (restoreUnit v) fun _ => True := by
  unfold restoreUnit
  exact mut_modify fun s hs => ⟨hs.prog, hs.known, hs.reached, h.1, h.2, hs.hint, hs.abortTys⟩
atom_register ps mut_restoreUnit

/-- Leaving a clause body that borrows (`cl`) for the mode it was entered from. -/
theorem mut_restoreUnit_x {md' : Md} {v : Saved} (h : mut_ctx md' v.ctx)
    (hh : md'.hinted = false → md.hinted = false) : PSX p md md' (restoreUnit v) fun _ => True := by
  unfold restoreUnit
  exact psx_modify fun s hs => ⟨hs.prog, hs.known, hs.reached, h.1, h.2,
    ⟨hs.hint.1, fun e => hs.hint.2 (hh e)⟩, hs.abortTys⟩

/-- Entering handler-local code, in mode `md'`: a fresh context in clause `cl`, whose scope binds
capabilities only; its answer node, which no name binds, has the `with` type (decision 3662),
`R` in `clauseWithTy`'s probe (`okl`). The clause's fields are its handler's (`mut_hd`). -/
theorem mut_enterHandlerLocal_x {md' : Md} {cl : ClauseCtx} (lv i o r) (hmd : md' ≠ .weak)
    (ha : md'.isArm = false) (hh : md.hinted = true → md'.hinted = true)
    (h : mut_ok cl.withTy = true) (hf : FieldsW4 cl := by exact FieldsW4.of ‹_› rfl) :
    PSX p md md' (enterHandlerLocal lv cl i o r) fun _ => True := by
  unfold enterHandlerLocal
  refine psx_bind (psx_modify fun s hs => ⟨hs.prog, hs.known, hs.reached,
    ⟨fun l hl => (by simp at hl), fun _ _ hsc => (by simp at hsc)⟩, ?_,
    ⟨hs.hint.1, fun e => hs.hint.2 ?_⟩, hs.abortTys⟩) fun _ _ => PS.x ?_
  · exact ⟨⟨fun e => absurd e hmd, fun c hc => (by cases hc; exact ⟨h, hf⟩)⟩, fun _ h => (by cases h),
      fun _ h => (by cases h), ScpOK_empty ha⟩
  · cases hm : md.hinted
    · rfl
    · rw [hh hm] at e; cases e
  refine mut_bind (mut_newLocal _ _ (okm_of_ok _ rfl rfl)) fun _ _ => ?_
  refine mut_bind (mut_newLocal _ _ (okm_of_ok _ rfl rfl)) fun _ _ => ?_
  refine mut_bind (by mut_tac) fun _ _ => ?_
  dsimp only
  refine mut_bind (mut_forIn (fun r : List (Nat × Nat) × List (String × Binding) => noLoc r.2 = true)
    ?_ rfl) fun r hr => ?_
  · intro x _ acc hacc
    mut_tac
    all_goals first | exact (noLoc_snoc_cap _ _ _).trans hacc | exact hacc
  · have hnv : LKind.referent ≠ LKind.var := by intro e; cases e
    refine mut_bind (by mut_tac) fun _ _ => ?_
    split
    · refine mut_bind (mut_newLocal _ _ (okm_of_ok _ rfl rfl)) fun _ _ => ?_
      refine mut_bind_true (mut_pushScope _ ha ?_ ?_) fun _ => ?_
      · exact fun _ => (noLoc_snoc_cap _ _ _).trans hr
      · exact fun _ => noLoc_not_mem ((noLoc_snoc_cap _ _ _).trans hr)
      refine mut_bind_true (mut_newLocal' _ _ (.inr ⟨hnv, h⟩)) fun _ => ?_
      mut_tac
    · refine mut_bind_true (mut_pushScope _ ha (fun _ => hr) fun _ => noLoc_not_mem hr) fun _ => ?_
      refine mut_bind_true (mut_newLocal' _ _ (.inr ⟨hnv, h⟩)) fun _ => ?_
      mut_tac

theorem mut_enterHandlerLocal {cl : ClauseCtx} (lv i o r) (hmd : md.strict = true) (h : mut_ok cl.withTy = true)
    (hf : FieldsW4 cl) :
    PS p md (enterHandlerLocal lv cl i o r) fun _ => True :=
  mut_enterHandlerLocal_x lv i o r (fun e => by subst e; simp [Md.strict] at hmd)
    (by cases md <;> simp_all [Md.strict, Md.isArm]) id h hf

theorem mut_join_getD {a b : CTy} (ha : okm md a = true) (hb : okm md b = true) :
    okm md ((a.join b).getD a) = true := by
  cases hj : a.join b with
  | none => exact ha
  | some j =>
    simp only [Option.getD_some]
    unfold CTy.join at hj
    split at hj <;> (try split at hj) <;> (try cases hj) <;>
      first | assumption | exact okm_of_ok _ (by rfl) (by rfl) | (have := okm_ownedIn ha; simp_all; done) | (cases md <;> simp_all [okm, mut_wk, mut_ok])

theorem mut_answerCheck {hi : HandlerIface} {b : CTy} (h l)
    (hh : ∀ t, hi.answer = .fixed t → mut_ok t = true ∧ t.isAnswer = false)
    (hb : okm md b = true) : PS p md (answerCheck hi h b l) fun t => okm md t = true := by
  unfold answerCheck
  refine mut_bind mut_prog fun _ _ => ?_
  dsimp only
  mut_tac
  all_goals first | exact mut_join_getD hb (okm_of_ok _ (hh _ ‹_›).1 (hh _ ‹_›).2) | skip
atom_register ps mut_answerCheck
atom_register ps mut_enterHandlerLocal
macro_rules | `(tactic| mut_side) => `(tactic| exact FieldsW4.of ‹_› rfl)

theorem mut_bindCaps (c sg) : PS p md (bindCaps c sg) fun _ => True := by unfold bindCaps; mut_tac
mut_register mut_bindCaps

end

end KW.Refine
