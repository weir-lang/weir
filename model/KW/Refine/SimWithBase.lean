/-
Helpers for the `with` case and the handler body instance: runs of clauses and `finally` restore
the unit they were checked from (`Inert`), a forward `do`-block walk (`WP`), and `chkArgs` of no
operand.
-/
module

public import Lean
public import KW.Refine.SimWithInert

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

section
variable {α β : Type}

/-- What a run of `m` from `s` ends with. -/
def WP (m : Check.M α) (s : St) (Q : α → St → Prop) : Prop := Q (m.run s).1 (m.run s).2

theorem wp_bind {x : Check.M α} {f : α → Check.M β} {s : St} {Q : β → St → Prop}
    (h : WP x s fun a s1 => WP (f a) s1 Q) : WP (x >>= f) s Q := h

theorem wp_skip {x : Check.M α} {f : α → Check.M β} {s : St} {Q : β → St → Prop}
    (h : ∀ a s1, WP (f a) s1 Q) : WP (x >>= f) s Q := h _ _

theorem wp_pure {a : α} {s : St} {Q : α → St → Prop} (h : Q a s) : WP (pure a : Check.M α) s Q := h

theorem wp_restore {v : Check.Saved} {f : Unit → Check.M β} {s : St} {Q : β → St → Prop}
    (h : WP (f ()) { s with ctx := v.ctx, flow := v.flow, aborted := v.aborted } Q) :
    WP (Check.restoreUnit v >>= f) s Q := h

theorem wp_prog {f : Program → Check.M β} {s : St} {Q : β → St → Prop}
    (h : WP (f s.prog) s Q) : WP (Check.prog >>= f) s Q := h

theorem wp_save {f : Check.Saved → Check.M β} {s : St} {Q : β → St → Prop}
    (h : WP (f ⟨s.ctx, s.flow, s.aborted⟩) s Q) : WP (Check.saveUnit >>= f) s Q := h

end

section
variable {α β γ : Type}

/-- A join point of a `do` block: proved once, used where the branches meet. -/
theorem wp_jp {J : γ → Check.M α} {B : (γ → Check.M α) → Check.M α} {s : St} {Q : α → St → Prop}
    (hJ : ∀ x s1, WP (J x) s1 Q) (hB : ∀ jp : γ → Check.M α, (∀ x s1, WP (jp x) s1 Q) → WP (B jp) s Q) :
    WP (have jp := J; B jp) s Q := hB J hJ

theorem wp_have {v : γ} {B : γ → Check.M α} {s : St} {Q : α → St → Prop} (h : WP (B v) s Q) :
    WP (have x := v; B x) s Q := h

theorem wp_ite {c : Prop} [Decidable c] {x y : Check.M α} {s : St} {Q : α → St → Prop}
    (hx : c → WP x s Q) (hy : ¬ c → WP y s Q) : WP (if c then x else y) s Q := by
  by_cases h : c
  · rw [if_pos h]; exact hx h
  · rw [if_neg h]; exact hy h

/-- `wp_ite` keeping no condition: a `¬ c` hypothesis would let `apply_assumption` loop on `c`. -/
theorem wp_ite' {c : Prop} [Decidable c] {x y : Check.M α} {s : St} {Q : α → St → Prop}
    (hx : WP x s Q) (hy : WP y s Q) : WP (if c then x else y) s Q := wp_ite (fun _ => hx) (fun _ => hy)

end

open Lean Meta Elab Tactic in
/-- A `have` at the head of a `WP` goal's action: a join point (a function into `M`) becomes an
abstract continuation with its own goal; any other value is substituted. -/
elab "wp_let" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData.headBeta
    unless tgt.isAppOfArity ``WP 4 do throwError "wp_let: not WP"
    match (tgt.getAppArgs[1]!).headBeta with
    | .letE n t v b _ =>
      let B := Expr.lam n t b .default
      let isJp := (← whnfR t).isForall
      let e ← if isJp then mkAppOptM ``wp_jp #[none, none, some v, some B]
        else mkAppOptM ``wp_have #[none, none, some v, some B]
      let gs ← g.apply e
      replaceMainGoal gs
    | e => throwError "wp_let: no have {e.ctorName} {e}"

/-- Walks a `do` block that ends by restoring the unit it saved. -/
macro "wp_tac" : tactic => `(tactic| repeat' (first | (with_reducible apply wp_restore) | wp_let | (with_reducible apply wp_skip) | (with_reducible apply wp_pure) | (with_reducible refine wp_ite' ?_ ?_) | (intro _) | (with_reducible apply_assumption) | split))

set_option maxHeartbeats 400000 in
theorem with_restore_clause (n : Nat) (h : HandlerDecl) (cl : Clause) (op : OpDecl)
    (i : List (String × CapInfo)) (w : CTy) (r : Check.Eff) (o : Option Check.Eff) (s : St) :
    WP (Check.chkClause n h cl op i w r o) s fun _ s' =>
      s'.ctx = s.ctx ∧ s'.flow = s.flow ∧ s'.aborted = s.aborted := by
  cases n with
  | zero => rw [Check.chkClause]; exact wp_pure ⟨rfl, rfl, rfl⟩
  | succ n =>
    rw [Check.chkClause]
    apply wp_save
    wp_tac
    all_goals first | exact ⟨rfl, rfl, rfl⟩ | simp

set_option maxHeartbeats 400000 in
theorem with_restore_finally (n : Nat) (h : HandlerDecl) (fb : Expr) (info : CapInfo)
    (i : List (String × CapInfo)) (w : CTy) (r : Check.Eff) (s : St) :
    WP (Check.chkFinally n h fb info i w r) s fun _ s' =>
      s'.ctx = s.ctx ∧ s'.flow = s.flow ∧ s'.aborted = s.aborted := by
  cases n with
  | zero => rw [Check.chkFinally]; exact wp_pure ⟨rfl, rfl, rfl⟩
  | succ n =>
    rw [Check.chkFinally]
    apply wp_prog
    apply wp_save
    wp_tac
    all_goals first | exact ⟨rfl, rfl, rfl⟩ | simp

theorem inert_of_wp {α} {m : Check.M α} (hf : Fr m)
    (h : ∀ s, WP m s fun _ s' => s'.ctx = s.ctx ∧ s'.flow = s.flow ∧ s'.aborted = s.aborted) :
    Inert m := fun s => ⟨hf s, (h s).1, (h s).2.1, (h s).2.2⟩

theorem inert_chkClause (n h cl op i w r o) : Inert (Check.chkClause n h cl op i w r o) :=
  inert_of_wp ((fr_chk n).2.2.2.2.2.2.2.1 h cl op i w r o) fun s => with_restore_clause n h cl op i w r o s
in_register inert_chkClause

theorem inert_chkFinally (n h fb info i w r) : Inert (Check.chkFinally n h fb info i w r) :=
  inert_of_wp ((fr_chk n).2.2.2.2.2.2.2.2.1 h fb info i w r) fun s => with_restore_finally n h fb info i w r s
in_register inert_chkFinally

theorem inert_withMute {α} {m : Check.M α} (h : Inert m) : Inert (Check.withMute m) := by
  intro s
  have k := h { s with mute := s.mute + 1 }
  refine ⟨(fr_withMute h.fr) s, k.ctx, k.flow, k.aborted⟩
in_register inert_withMute

theorem inert_precheck (n h i sg) : Inert (Check.precheck n h i sg) := by
  cases n with
  | zero => rw [Check.precheck]; exact inert_pure _
  | succ n => rw [Check.precheck]; in_tac
in_register inert_precheck

/-! ## The levels an effect aborts to only grow by `join` -/

theorem site_addLevel_mem {x : Int} : ∀ {xs : List (Int × Option Nat)} {l : Int} {s : Option Nat},
    x ∈ xs.map (·.1) → x ∈ (Check.addLevel xs l s).map (·.1) := by
  intro xs l s hx
  unfold Check.addLevel
  cases hf : xs.find? (·.1 == l) with
  | none => simp only [List.map_append, List.mem_append]; exact .inl hx
  | some y =>
    obtain ⟨y1, y2⟩ := y
    cases y2 with
    | none =>
      dsimp only
      simp only [List.map_map]
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      refine List.mem_map.mpr ⟨z, hz, ?_⟩
      simp only [Function.comp_apply]
      split
      · rename_i h; exact (by simpa using h : z.1 = l).symm
      · rfl
    | some v => exact hx

theorem site_foldl_mem {x : Int} : ∀ (ys acc : List (Int × Option Nat)), x ∈ acc.map (·.1) →
    x ∈ (ys.foldl (fun acc (l, s) => Check.addLevel acc l s) acc).map (·.1)
  | [], _, h => h
  | (_, _) :: ys, _, h => site_foldl_mem ys _ (site_addLevel_mem h)

theorem site_join_l {x : Int} {e o : Check.Eff} (h : x ∈ e.aborts.map (·.1)) :
    x ∈ (e.join o).aborts.map (·.1) := site_foldl_mem o.aborts e.aborts h

/-! ## Walking a `do` block forward, recording each step -/

section
variable {α β γ : Type}

theorem wp_qs {m : Check.M α} {s : St} {P : α → St → Prop}
    (h : WP m s fun a s' => Quiet s s' → P a s') : QS m s P := h

/-- One step: its run and that it keeps `Keeps`' fields. -/
theorem wpk_bind {x : Check.M α} {f : α → Check.M β} {s : St} {Q : β → St → Prop} (hx : Fr x)
    (h : ∀ a s1, x.run s = (a, s1) → Keeps s s1 → WP (f a) s1 Q) : WP (x >>= f) s Q :=
  h _ _ rfl (hx s)

/-- Taking what a handler's clauses may store within (`takeWithin`), then its summary: a run that
reports nothing had reported nothing before. -/
theorem wpk_takeWithin {p : Program} {f : List (Option (String × Nat)) → β} {s t : St}
    {P : β → Prop} (h : ∀ w, Quiet s t → P (f w)) :
    WP (Check.takeWithin p >>= fun w => pure (f w)) t fun a s' => Quiet s s' → P a := by
  refine wpk_bind (fr_takeWithin _) fun w t' hw _ => wp_pure fun hq => h w ?_
  have hd : t'.diags = t.diags := by
    have e : t' = ((Check.takeWithin p).run t).2 := by rw [hw]
    rw [e]; unfold Check.takeWithin; split <;> rfl
  exact hd.symm.trans hq

/-- One step that leaves the unit as it was. -/
theorem wpi_bind {x : Check.M α} {f : α → Check.M β} {s : St} {Q : β → St → Prop} (hx : Inert x)
    (h : ∀ a s1, x.run s = (a, s1) → Same s s1 → WP (f a) s1 Q) : WP (x >>= f) s Q :=
  h _ _ rfl (hx s)

/-- One step that leaves this state's unit as it was but for grown origins (`sameJ_entryCheck`). -/
theorem wps_bind {x : Check.M α} {f : α → Check.M β} {s : St} {Q : β → St → Prop}
    (hx : SameJ s (x.run s).2)
    (h : ∀ a s1, x.run s = (a, s1) → SameJ s s1 → WP (f a) s1 Q) : WP (x >>= f) s Q :=
  h _ _ rfl hx

theorem wp_get {f : St → Check.M β} {s : St} {Q : β → St → Prop}
    (h : WP (f s) s Q) : WP (get >>= f) s Q := h

theorem wp_getCtx {f : Check.Ctx → Check.M β} {s : St} {Q : β → St → Prop}
    (h : WP (f s.ctx) s Q) : WP (Check.getCtx >>= f) s Q := h

theorem wp_getFlow {f : Flow → Check.M β} {s : St} {Q : β → St → Prop}
    (h : WP (f s.flow) s Q) : WP (Check.getFlow >>= f) s Q := h

theorem wp_lookup {x : String} {f : Option Binding → Check.M β} {s : St} {Q : β → St → Prop}
    (h : WP (f (((binds s.ctx).find? (·.1 == x)).map (·.2))) s Q) : WP (Check.lookup x >>= f) s Q := by
  unfold WP at *
  change Q ((f ((Check.lookup x).run s).1).run ((Check.lookup x).run s).2).1
    ((f ((Check.lookup x).run s).1).run ((Check.lookup x).run s).2).2
  rw [run_lookup]; exact h

theorem wp_modify {g : St → St} {f : Unit → Check.M β} {s : St} {Q : β → St → Prop}
    (h : WP (f ()) (g s) Q) : WP (modify g >>= f) s Q := h

theorem wp_modifyCtx {g : Check.Ctx → Check.Ctx} {f : Unit → Check.M β} {s : St} {Q : β → St → Prop}
    (h : WP (f ()) { s with ctx := g s.ctx } Q) : WP (Check.modifyCtx g >>= f) s Q := h

/-- A join point with an invariant at its calls. -/
theorem wp_jpI {J : γ → Check.M α} {B : (γ → Check.M α) → Check.M α} {s : St} {Q : α → St → Prop}
    (I : γ → St → Prop) (hJ : ∀ x s1, I x s1 → WP (J x) s1 Q)
    (hB : ∀ jp : γ → Check.M α, (∀ x s1, I x s1 → WP (jp x) s1 Q) → WP (B jp) s Q) :
    WP (have jp := J; B jp) s Q := hB J hJ

theorem quiet_of_len {a b : St} (hk : Keeps a b) (hd : b.diags.length ≤ a.diags.length) : Quiet a b :=
  (hk.diags.eq_of_length (Nat.le_antisymm hk.diags.length_le hd)).symm

theorem Quiet.len {a b : St} (h : Quiet a b) : b.diags.length = a.diags.length := by rw [h]

theorem Keeps.len {a b : St} (h : Keeps a b) : a.diags.length ≤ b.diags.length :=
  h.diags.length_le

end

section
variable {α β γ : Type}

theorem wp_set {s' : St} {f : PUnit → Check.M β} {s : St} {Q : β → St → Prop}
    (h : WP (f ⟨⟩) s' Q) : WP (set s' >>= f) s Q := h

theorem wp_mono {m : Check.M α} {s : St} {Q R : α → St → Prop} (h : WP m s Q)
    (hqr : ∀ a s', Q a s' → R a s') : WP m s R := hqr _ _ h

end

/-- `handlerSummary`'s value: the known summary of the handler's body instance, else the top. -/
def with_ifaceOf (s : St) (h : HandlerDecl) : Check.Summary :=
  if (s.known.lookup (.handler h.name)).isSome then (s.known.lookup (.handler h.name)).getD {}
  else { bounds := Check.startBounds s.prog h.caps,
         handler := some ⟨.open_ Check.ANSWER_TOP, Check.ResumeEnv.top, {}⟩ }

theorem with_instSummary (u : Check.Inst) (s : St) :
    WP (Check.instSummary u) s fun a s' => a = (s.known.lookup u).getD {} ∧ Same s s' := by
  unfold Check.instSummary
  apply wp_get
  try dsimp only
  refine wp_ite (fun hc => ?_) (fun hc => ?_)
  · apply wp_set; apply wp_get; apply wp_pure
    exact ⟨rfl, ⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_append _ _⟩, rfl, rfl, rfl⟩
  · apply wp_get; apply wp_pure; exact ⟨rfl, Same.refl s⟩

theorem with_handlerSummary (h : HandlerDecl) (s : St) :
    WP (Check.handlerSummary h) s fun a s' => a = with_ifaceOf s h ∧ Same s s' := by
  unfold Check.handlerSummary
  apply wp_bind
  refine wp_mono (with_instSummary _ s) fun a s1 ⟨ha, hs⟩ => ?_
  apply wp_get
  have hk : s1.known = s.known := hs.keeps.known
  have hp : s1.prog = s.prog := hs.keeps.prog
  try dsimp only
  refine wp_ite (fun hc => ?_) (fun hc => ?_)
  · apply wp_pure
    refine ⟨?_, hs⟩
    rw [hk] at hc
    simp only [with_ifaceOf, hc, ite_true, ha]
  · apply wp_prog; apply wp_pure
    refine ⟨?_, hs⟩
    rw [hk] at hc
    simp only [with_ifaceOf, hc, hp]; rfl

section
variable {α β γ δ : Type}

theorem wp_jpI2 {J : γ → δ → Check.M α} {B : (γ → δ → Check.M α) → Check.M α} {s : St}
    {Q : α → St → Prop} (I : γ → δ → St → Prop) (hJ : ∀ x y s1, I x y s1 → WP (J x y) s1 Q)
    (hB : ∀ jp : γ → δ → Check.M α, (∀ x y s1, I x y s1 → WP (jp x y) s1 Q) → WP (B jp) s Q) :
    WP (have jp := J; B jp) s Q := hB J hJ

theorem run_newLocal (l : Local) (o : Bool) (os : List Nat) (s : St) : (Check.newLocal l o os).run s =
    (s.ctx.locals.size, { s with ctx := { s.ctx with locals := s.ctx.locals.push l }, flow := (s.flow.set s.ctx.locals.size o).setOrig s.ctx.locals.size os }) := rfl

theorem wp_newLocal {l : Local} {o : Bool} {os : List Nat} {f : Nat → Check.M β} {s : St}
    {Q : β → St → Prop}
    (h : WP (f s.ctx.locals.size) { s with ctx := { s.ctx with locals := s.ctx.locals.push l }, flow := (s.flow.set s.ctx.locals.size o).setOrig s.ctx.locals.size os } Q) :
    WP (Check.newLocal l o os >>= f) s Q := h

theorem wp_pushScope {sc : List (String × Binding)} {f : Unit → Check.M β} {s : St} {Q : β → St → Prop}
    (h : WP (f ()) { s with ctx := { s.ctx with scopes := sc :: s.ctx.scopes } } Q) :
    WP (Check.pushScope sc >>= f) s Q := h

theorem err_len {r : String} {l : Nat} {s : St} (hm : s.mute = 0) :
    ((Check.err r l).run s).2.diags.length = s.diags.length + 1 := by
  change (if s.mute == 0 then _ else s).diags.length = _
  simp [hm]

theorem errBlamed_len {r : String} {l : Nat} {m : String} {b : Check.Blame} {s : St} (hm : s.mute = 0) :
    ((Check.errBlamed r l m b).run s).2.diags.length = s.diags.length + 1 := by
  change (if s.mute == 0 then _ else s).diags.length = _
  simp [hm]

end

open Lean Meta Elab Tactic in
/-- A join point at the head of a `WP` goal's action, with the invariant `I` at its calls. -/
elab "wp_jpi " t:term : tactic => do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData.headBeta
    unless tgt.isAppOfArity ``WP 4 do throwError "wp_jpi: not WP"
    match (tgt.getAppArgs[1]!).headBeta with
    | .letE n ty v b _ =>
      let B := Lean.Expr.lam n ty b .default
      let ar ← forallTelescope ty fun xs _ => pure xs.size
      let Ity ← forallTelescope ty fun xs _ => do
        mkForallFVars xs (← mkArrow (mkConst ``KW.Check.St) (mkSort levelZero))
      let I ← Term.elabTermEnsuringType t Ity
      let I ← instantiateMVars I
      let (lem, nImpl) ← match ar with
        | 1 => pure (``wp_jpI, 2)
        | 2 => pure (``wp_jpI2, 3)
        | _ => throwError "wp_jpi: a join point of {ar} arguments"
      let args : Array (Option Lean.Expr) := (Array.replicate nImpl none) ++ #[some v, some B, some tgt.getAppArgs[2]!, some tgt.getAppArgs[3]!, some I]
      let e ← mkAppOptM lem args
      let gs ← g.apply e
      replaceMainGoal gs
    | _ => throwError "wp_jpi: no have"

theorem wp_forIn_nil_bind {β γ δ : Type} {b : δ} {g : γ → δ → Check.M (ForInStep δ)}
    {f : δ → Check.M β} {s : St} {Q : β → St → Prop}
    (h : WP (f b) s Q) : WP (forIn ([] : List γ) b g >>= f) s Q := h

theorem wp_haveEq {γ β : Type} {v : γ} {B : γ → Check.M β} {s : St} {Q : β → St → Prop}
    (h : ∀ x, x = v → WP (B x) s Q) : WP (have x := v; B x) s Q := h v rfl

open Lean Meta Elab Tactic in
/-- A `have` at the head of a `WP` goal's action, kept as a variable with its equation. -/
elab "wp_leq" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData.headBeta
    unless tgt.isAppOfArity ``WP 4 do throwError "wp_leq: not WP"
    match (tgt.getAppArgs[1]!).headBeta with
    | .letE n t v b _ =>
      let B := Lean.Expr.lam n t b .default
      let e ← mkAppOptM ``wp_haveEq #[none, none, some v, some B]
      let gs ← g.apply e
      replaceMainGoal gs
    | e => throwError "wp_leq: no have {e.ctorName}"

open Lean Meta Elab Tactic in
/-- Adds the length facts of every `Keeps`/`Same`/`Quiet` hypothesis, for `omega`. -/
elab "len_facts" : tactic => withMainContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let pfs ← if ty.isAppOfArity ``Keeps 2 then
        pure [← mkAppM ``Keeps.len #[d.toExpr], ← mkAppM ``Keeps.mute #[d.toExpr]]
      else if ty.isAppOfArity ``Same 2 then do
        let k ← mkAppM ``Same.keeps #[d.toExpr]
        pure [← mkAppM ``Keeps.len #[k], ← mkAppM ``Keeps.mute #[k]]
      else if ty.isAppOfArity ``SameJ 2 then do
        let k ← mkAppM ``SameJ.keeps #[d.toExpr]
        pure [← mkAppM ``Keeps.len #[k], ← mkAppM ``Keeps.mute #[k]]
      else if ty.isAppOfArity ``Quiet 2 then pure [← mkAppM ``Quiet.len #[d.toExpr]]
      else pure []
    for pf in pfs do
      let g ← getMainGoal
      let g' ← g.assert `hlen (← inferType pf) pf
      let (_, g'') ← g'.intro1
      replaceMainGoal [g'']

end KW.Refine
