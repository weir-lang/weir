/-
What weir reports at a use of a local whose origins hold a dead frame node (decision 1722): a
`raise` clause's borrow parameter points into the perform site's frame, which `chkClause` creates
unowned, so `valueDeps` (R-Escape) reports every use (`qs_checkDeps_stale`). `Flow.reach` keeps
what it starts from (`Flow.reach_start`). The statement every
entry point of the expression checker keeps (`NStAt`): a quiet run of W₂ code names no such
local (`NoStale`); its cases are in `NStCases.lean`, `NStCall.lean` and `NStWith.lean`. A value
handed out of a clause that reaches its frame node or a local it binds is reported too, by
`handedValue` (R-HandOut, `HandOK.not_frame`, decisions 2482, 3750).
-/
module

public import KW.Refine.SimCommon

@[expose] public section

namespace KW.Refine
open KW.Check (St Flow Local Binding)

/-- `isDead` reads the flow and the locals only. -/
theorem qs_isDead {o : Nat} {s : St} {P : Bool → St → Prop}
    (h : P (!(s.flow.get o) && ((s.ctx.locals.getD o default).kind.isNode ||
      !Check.isCopy s.prog (s.ctx.locals.getD o default).ty)) s) :
    QS (Check.isDead o) s P := by
  unfold Check.isDead
  qs_tac
  exact h

/-- A loop that reports at `o` and otherwise continues, state unchanged, over a list holding `o`,
is not quiet. -/
theorem qs_forIn_report {β : Type} {B : Nat → β → Check.M (ForInStep β)} {s : St} {o : Nat}
    (hfr : ∀ a b, Fr (B a b))
    (hB : ∀ a b, QS (B a b) s (fun r s' => s' = s ∧ ∃ b', r = .yield b') ∨
      QS (B a b) s (fun _ _ => False))
    (ho : ∀ b, QS (B o b) s (fun _ _ => False)) :
    ∀ (L : List Nat) (b : β), o ∈ L → QS (forIn L b B) s (fun _ _ => False)
  | [], _, h => nomatch h
  | a :: L, b, h => by
    rw [List.forIn_cons]
    have hk : ∀ r : ForInStep β, Fr (match r with
        | .done b => pure b
        | .yield b => forIn L b B) := fun r => by
      cases r with
      | done => exact fr_pure _
      | yield => exact fr_forIn fun a b => hfr a b
    by_cases e : a = o
    · subst e
      exact qs_bind (hfr a b) hk (qs_mono (ho b) fun _ _ h => h.elim)
    · have hL : o ∈ L := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      rcases hB a b with h1 | h1
      · refine qs_bind (hfr a b) hk (qs_mono h1 fun r s' ⟨hs', b', hr⟩ _ => ?_)
        subst hs' hr
        exact qs_forIn_report hfr hB ho L b' hL
      · exact qs_bind (hfr a b) hk (qs_mono h1 fun _ _ h => h.elim)

/-- A loop whose every step continues, state unchanged, with `Q` of its item, keeps the state and
gives `Q` of every item when quiet. -/
theorem qs_forIn_all {β : Type} {B : Nat → β → Check.M (ForInStep β)} {s : St} {Q : Nat → Prop}
    (hfr : ∀ a b, Fr (B a b))
    (hB : ∀ a b, QS (B a b) s (fun r s' => s' = s ∧ Q a ∧ ∃ b', r = .yield b')) :
    ∀ (L : List Nat) (b : β), QS (forIn L b B) s (fun _ s' => s' = s ∧ ∀ a ∈ L, Q a)
  | [], _ => qs_pure ⟨rfl, fun _ h => nomatch h⟩
  | a :: L, b => by
    rw [List.forIn_cons]
    have hk : ∀ r : ForInStep β, Fr (match r with
        | .done b => pure b
        | .yield b => forIn L b B) := fun r => by
      cases r with
      | done => exact fr_pure _
      | yield => exact fr_forIn fun a b => hfr a b
    refine qs_bind (hfr a b) hk (qs_mono (hB a b) fun r s' ⟨hs', hq, b', hr⟩ _ => ?_)
    subst hs' hr
    exact qs_mono (qs_forIn_all hfr hB L b') fun _ _ ⟨h1, h2⟩ =>
      ⟨h1, fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hq) (h2 x)⟩

set_option maxHeartbeats 4000000 in
/-- R-Escape at a use: `valueDeps` reports when a node `os` reaches, other than `self_`, is dead
(`DeadF`: an unowned node, or an unowned value of a type that is not copy). -/
theorem qs_valueDeps_deadF {os : List Nat} {self_ : Option Nat} {line : Nat} {s : St} {o : Nat}
    {P : Unit → St → Prop} (hm : s.mute = 0) (ho : o ∈ s.flow.reach os) (hs : some o ≠ self_)
    (hd : DeadF s.prog s s.flow o = true) :
    QS (Check.valueDeps os self_ line) s P := by
  have hr : o ∈ (s.flow.reach os).filter (some · != self_) :=
    List.mem_filter.mpr ⟨ho, by simpa using hs⟩
  unfold Check.valueDeps
  qs_bindc
  apply qs_reach
  intro _ _
  dsimp only
  refine qs_bind (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_forIn_report (fun _ _ => by fr_tac) (fun a b => ?_) (fun b => ?_) _ _ hr)
      fun _ _ h => h.elim)
  · by_cases hda : (!(s.flow.get a) && ((s.ctx.locals.getD a default).kind.isNode ||
        !Check.isCopy s.prog (s.ctx.locals.getD a default).ty)) = true
    · refine .inr (qs_bind' (fr_isDead a) (fun _ => by fr_tac) (qs_isDead fun _ _ => ?_))
      rw [ite_eq_left hda]
      exact qs_bind (fr_lossErr _ _) (fun _ => fr_pure _) (qs_lossErr hm)
    · refine .inl (qs_bind' (fr_isDead a) (fun _ => by fr_tac) (qs_isDead fun _ _ => ?_))
      rw [ite_eq_right hda]
      exact qs_pure ⟨rfl, _, rfl⟩
  · refine qs_bind' (fr_isDead o) (fun _ => by fr_tac) (qs_isDead fun _ _ => ?_)
    unfold DeadF at hd; rw [ite_eq_left hd]
    exact qs_bind (fr_lossErr _ _) (fun _ => fr_pure _) (qs_lossErr hm)

/-- R-Escape at a use: `valueDeps` reports when a node `os` reaches, other than `self_`, is an
unowned dependency node. -/
theorem qs_valueDeps_dead {os : List Nat} {self_ : Option Nat} {line : Nat} {s : St} {o : Nat}
    {P : Unit → St → Prop} (hm : s.mute = 0) (ho : o ∈ s.flow.reach os) (hs : some o ≠ self_)
    (hd : s.flow.get o = false) (hn : (s.ctx.locals.getD o default).kind.isNode = true) :
    QS (Check.valueDeps os self_ line) s P :=
  qs_valueDeps_deadF hm ho hs (by unfold DeadF; rw [hd, hn]; rfl)

set_option maxHeartbeats 4000000 in
/-- A quiet `valueDeps` changes nothing, and no node `os` reaches, other than `self_`, is dead
(S1b: what `check₂`'s `alive` reads, `corr_alive`). -/
theorem qs_valueDeps_ok {os : List Nat} {self_ : Option Nat} {line : Nat} {s : St}
    (hm : s.mute = 0) :
    QS (Check.valueDeps os self_ line) s fun _ s' => s' = s ∧
      ∀ o ∈ s.flow.reach os, some o ≠ self_ → DeadF s.prog s s.flow o = false := by
  unfold Check.valueDeps
  qs_bindc
  apply qs_reach
  intro _ _
  dsimp only
  refine qs_bind (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_forIn_all (Q := fun a => DeadF s.prog s s.flow a = false)
      (fun _ _ => by fr_tac) (fun a b => ?_) _ _) fun r s1 ⟨hs1, hq⟩ _ => ?_)
  · refine qs_bind' (fr_isDead a) (fun _ => by fr_tac) (qs_isDead fun _ _ => ?_)
    by_cases hda : DeadF s.prog s s.flow a = true <;> unfold DeadF at hda
    · rw [ite_eq_left hda]
      exact qs_bind (fr_lossErr _ _) (fun _ => fr_pure _) (qs_lossErr hm)
    · rw [ite_eq_right hda]
      exact qs_pure ⟨rfl, by unfold DeadF; simpa using hda, _, rfl⟩
  · 
    have hq' : ∀ o ∈ s.flow.reach os, some o ≠ self_ → DeadF s.prog s s.flow o = false :=
      fun o ho hs => hq o (List.mem_filter.mpr ⟨ho, by simpa using hs⟩)
    split <;> exact qs_pure ⟨hs1, hq'⟩

/-- A quiet `checkDeps id` changes nothing, and no node `id`'s origins reach, other than `id`, is
dead (S1b). -/
theorem qs_checkDeps_ok {id line : Nat} {s : St} (hm : s.mute = 0) :
    QS (Check.checkDeps id line) s fun _ s' => s' = s ∧
      ∀ o ∈ s.flow.reach (s.flow.orig id), o ≠ id → DeadF s.prog s s.flow o = false := by
  unfold Check.checkDeps
  qs_bindc
  apply qs_origins
  intro _ _
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_valueDeps_ok hm) fun _ _ ⟨h1, h2⟩ _ _ => ?_)
  subst h1
  -- the regions its type names: reports only (`noop_regionDeps`)
  exact qs_noop (by no_tac) ⟨rfl, fun o ho hne => h2 o ho fun e => hne (Option.some.inj e)⟩

/-- What `handedValue` lets a value it hands out from `s` reach (R-HandOut): a loan marker or a
shape node, `self`'s dependencies, the answer or a Δ_inst state, where `st` and `fr` allow, the
handler's state or the perform site's frame, a borrow parameter's referent included (decisions
3661, 3662), and in a program with `&mut`, all `*self` reaches (decision 7144). -/
def HandOK (s : St) (st fr : Bool) (x : Nat) : Prop :=
  s.ctx.loanMarker x = true ∨ ((Check.shapeNode x).run s).1 = true ∨
    (some x == s.ctx.selfDeps || some x == s.ctx.answer || s.ctx.instStates.contains x) = true ∨
    (st && some x == s.ctx.selfState) = true ∨
    (fr && (some x == s.ctx.frame || s.ctx.clauseRefs.contains x)) = true ∨
    (Check.usesMut s.prog && (s.flow.reach s.ctx.selfDeps.toList).contains x) = true

/-- `HandOK` only widens with its state flag: a judgement that allows the state on fewer values
(R-HandOut clause 8) lets through a subset of what allowing it always does. -/
theorem HandOK.state_true {s : St} {st fr : Bool} {x : Nat} (h : HandOK s st fr x) :
    HandOK s true fr x := by
  cases st
  · unfold HandOK at h ⊢
    rcases h with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · simp at h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact h

/-- A quiet `handedValue` changes nothing, and every node the value reaches is one it may hand
out (`HandOK`, decision 3661). -/
theorem qs_handedValue_ok {t : Check.CTy} {os : List Nat} {allow : Check.OpRes} {l : Nat} {s : St}
    (hm : s.mute = 0) :
    QS (Check.handedValue t os allow l) s fun _ s' => s' = s ∧
      ∀ x ∈ s.flow.reach os, HandOK s allow.state allow.frame x := by
  unfold Check.handedValue
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_reach; intro _ _
  qs_bindc; qs_noopc; intro _ _
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_getFlow; intro _ _
  refine qs_bind (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_forIn_all (Q := HandOK s allow.state allow.frame)
      (fun _ _ => by fr_tac) (fun a b => ?_) _ _) fun r s1 ⟨hs1, hq⟩ _ => ?_)
  · refine qs_ite (fun h => qs_pure ⟨rfl, .inl h, _, rfl⟩) fun _ => ?_
    qs_bindc; qs_noopc; intro _ _
    refine qs_ite (fun h => qs_pure ⟨rfl, .inr (.inl h), _, rfl⟩) fun _ => ?_
    refine qs_ite (fun h => qs_pure ⟨rfl, .inr (.inr (.inl h)), _, rfl⟩) fun _ => ?_
    refine qs_ite (fun h => qs_pure ⟨rfl, .inr (.inr (.inr (.inl h))), _, rfl⟩) fun _ => ?_
    refine qs_ite (fun h => qs_pure ⟨rfl, .inr (.inr (.inr (.inr (.inl h)))), _, rfl⟩) fun _ => ?_
    refine qs_ite (fun h => qs_pure ⟨rfl, .inr (.inr (.inr (.inr (.inr ?_)))), _, rfl⟩) fun _ => ?_
    · split at h <;> simp_all
    qs_bindc; exact qs_err hm
  · subst hs1; exact qs_pure ⟨rfl, hq⟩

/-- What no allowance lets a value handed out reach (R-HandOut): weir's clause frame node `f`, or a
variable newer than it (a local the clause binds, decision 3750): `f` is no loan, shape, `self`
or Δ_inst node, and every one of those, the answer and every loan generation is older than `f`
or of another kind (`FrameNode`); a program without `&mut` skips nothing `*self` reaches. -/
theorem HandOK.not_frame {s : St} {f x : Nat} (hn : FrameNode s.ctx f)
    (hp : Check.usesMut s.prog = false)
    (hx : x = f ∨ (f < x ∧ (s.ctx.locals.getD x default).kind = .var)) :
    ¬ HandOK s false false x := by
  obtain ⟨hk, -, hsd, hin, hel, -, -, hsd', -, hin', hgk, han⟩ := hn
  have hel' : s.ctx.endedLoan x = none := by
    rcases hx with rfl | ⟨-, hv⟩
    · exact hel
    · cases he : s.ctx.endedLoan x with
      | none => rfl
      | some _ =>
        exfalso
        unfold Check.Ctx.endedLoan at he
        obtain ⟨g, hgf, -⟩ := Option.map_eq_some_iff.mp he
        have hgj : g.2 = x := by simpa using List.find?_some hgf
        have := (hgk g (List.mem_of_find?_eq_some hgf)).2
        rw [hgj, hv] at this
        cases this
  have hkx : (s.ctx.locals.getD x default).kind = .frame ∨
      (s.ctx.locals.getD x default).kind = .var := by
    rcases hx with rfl | ⟨-, h⟩
    · exact .inl hk
    · exact .inr h
  rintro (h | h | h | h | h | h)
  · simp only [Check.Ctx.loanMarker, hel', Option.isSome_none, Bool.or_false] at h
    rcases hkx with hk' | hk' <;> rw [hk'] at h <;> exact absurd h (by decide)
  · rcases hkx with hk' | hk' <;>
    · simp only [Check.shapeNode, Check.local_, Check.getCtx, StateT.run, bind, StateT.bind,
        get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, hk'] at h
      cases h
  · simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases hx with rfl | ⟨hlt, -⟩
    · rcases h with (h | h) | h
      · exact hsd h.symm
      · have := han x h.symm; omega
      · exact hin h
    · rcases h with (h | h) | h
      · have := hsd' x h.symm; omega
      · have := han x h.symm; omega
      · have := hin' x h; omega
  · simp at h
  · simp at h
  · simp [hp] at h

/-! ## A local whose origins hold the dead frame node -/

/-- Local `x` resolves to `id`, whose origins hold the clause's frame node `f`, dead on every path
(a `raise` clause's borrow parameter, decision 1722). -/
def DeadSt (s : St) (x : String) (id f : Nat) : Prop :=
  x ≠ "self" ∧ ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) ∧
    s.ctx.frame = some f ∧ f ≠ id ∧ f < s.ctx.locals.size ∧
    (s.ctx.locals.getD f default).kind = .frame ∧ id < s.ctx.locals.size ∧ StaleAll s f id

/-- No name of `N` is such a local at `s`. -/
def NoStale (s : St) (N : List String) : Prop := ∀ x ∈ N, ∀ id f, ¬ DeadSt s x id f

/-- A local of the dead frame node stays one across a run that keeps the frame and the scopes
(`Ctl`) and what older locals' origins hold of the dead frame node (`StaleK`). -/
theorem DeadSt.stk {p : Program} {s s' : St} {x : String} {id f : Nat} (hc : Ctl p s s')
    (hst : StaleK s s') (h : DeadSt s x id f) : DeadSt s' x id f := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, ?_, by rw [hc.frame]; exact h3, h4, Nat.lt_of_lt_of_le h5 hc.locals.size,
    by rw [LocExt.getD hc.locals h5]; exact h6, Nat.lt_of_lt_of_le h7 hc.locals.size,
    hst f id h3 h7 h8⟩
  unfold binds; rw [hc.scopes]; exact h2

theorem NoStale.stk {p : Program} {s s' : St} {N : List String} (hc : Ctl p s s')
    (hst : StaleK s s') (h : NoStale s' N) : NoStale s N :=
  fun x hx id f hd => h x hx id f (hd.stk hc hst)

theorem NoStale.append {s : St} {A B : List String} (ha : NoStale s A) (hb : NoStale s B) :
    NoStale s (A ++ B) := fun x hx => (List.mem_append.mp hx).elim (ha x) (hb x)

theorem NoStale.nil (s : St) : NoStale s [] := fun _ h => nomatch h

theorem NoStale.sub {s : St} {A B : List String} (h : NoStale s A) (hs : ∀ x ∈ B, x ∈ A) :
    NoStale s B := fun x hx => h x (hs x hx)

/-- Every use of such a local reports (R-Escape). -/
theorem DeadSt.report {s : St} {x : String} {id f l : Nat} {P : Unit → St → Prop} (hm : s.mute = 0)
    (h : DeadSt s x id f) : QS (Check.checkDeps id l) s P := by
  obtain ⟨-, -, -, h4, -, h6, -, h8⟩ := h
  unfold Check.checkDeps
  qs_bindc
  apply qs_origins
  intro _ _
  exact qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_valueDeps_dead hm (Flow.reach_start h8.1.2)
    (fun e => h4 (Option.some.inj e)) h8.1.1 (by rw [h6]; rfl))

/-- Programs whose handlers' effects are declared (`chkWith` never stops silently). -/
def HEffs (p : Program) : Prop := ∀ h ∈ p.handlers, (W2.findEffect p h.effect).isSome = true

/-- A quiet run of `e` names no local of a dead frame node (decision 1722), where `e` assigns
nothing (a `raise` clause's body, `DeclW3.raiseBody`): an assignment may replace such a local's
origins, and weir reads the local quietly after (S1a). -/
def NStAt (p : Program) (run : Expr → Check.M Check.Info) (e : Expr) : Prop :=
  ∀ s, HEffs p → codeS1 e = true → asgs e = [] → WInv p s → GuardsQ s → GSyn s e →
    QS (run e) s fun _ _ => NoStale s (W2.fv e)

def NStE (p : Program) (n : Nat) : Prop := ∀ e, 3 * wd e < n → NStAt p (Check.chkExpr n) e
def NStK (p : Program) (n : Nat) : Prop := ∀ e, 3 * wd e < n + 1 → NStAt p (Check.chkKind n) e
def NStB (p : Program) (n : Nat) : Prop := ∀ e, 3 * wd e + 1 < n → NStAt p (Check.chkBlock n) e
def NStC (p : Program) (n : Nat) : Prop :=
  ∀ e blk, 3 * wd e + 1 < n → NStAt p (Check.chkChain n blk) e
def NStA (p : Program) (n : Nat) : Prop :=
  ∀ ts args extra line s, HEffs p → 3 * wdL args + 1 < n → codesS1 args = true →
    asgsL args = [] → WInv p s → GuardsQ s → GSynL s args →
    QS (Check.chkArgs n ts args extra line) s fun _ _ => NoStale s (W2.fvs args)

end KW.Refine
