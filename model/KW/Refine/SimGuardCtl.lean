/-
The frame (`ctlK_*`) and `Good` (`goodK_*`) statements of `x on_abort { g }` and `abort(v)`.
-/
module

public import KW.Refine.SimGuardLemmas
public import KW.Refine.SimCallLater
public import KW.Refine.GuardCross

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy Eff)

/-- The state after `g`, its flow and abort paths restored. -/
def guardRes (s s1 : St) : St := { s1 with flow := s.flow, aborted := s.aborted }

/-- `on_abort` sets `inGuard` around its guard's check (decision 3664): a context field no
invariant reads. -/
def inGSt (s : St) (b : Bool) : St := { s with ctx := { s.ctx with inGuard := b } }

theorem ctl_inGSt {p : Program} (s : St) (b : Bool) : Ctl p s (inGSt s b) :=
  ⟨keeps_triv rfl rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨Nat.le_refl _, fun _ _ h => h⟩, fun _ _ => rfl, AbExt.of_eq rfl, rfl, rfl,
    fun _ _ _ _ _ h => OrigOn.of_eq h rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem winv_inGSt {p : Program} {s : St} (b : Bool) (hw : WInv p s) : WInv p (inGSt s b) :=
  ⟨⟨hw.prog, hw.mute, hw.abKeys, hw.withsLt, hw.pendLe, hw.pendSz, hw.pendFresh, hw.pendNG,
    hw.abPend, hw.guardIds, hw.flowSz, hw.bindSz, hw.bindLe, hw.guardLe, hw.abSz, hw.outer,
    hw.capsLe, hw.frame, hw.selfIds, hw.ownW, MutFree.of_ctx hw.mutFree, hw.kb, hw.loanK, hw.varK,
    hw.genU⟩,
    hw.stack.lex rfl rfl rfl rfl (Int.le_refl _) ⟨Nat.le_refl _, fun _ _ h => h⟩ rfl rfl⟩

/-- `Keep` reads no `inGuard`. -/
theorem keep_inGSt {N : List String} {s s1 : St} (b b1 : Bool) (h : Keep N (inGSt s b) s1) :
    Keep N s (inGSt s1 b1) :=
  ⟨h.flow, h.paths, h.old⟩

/-- The ids `g` consumed: owned before it, not after. -/
def guardCons (before after : Flow) : List Nat :=
  (List.range before.owned.size).filter fun id => before.get id && !after.get id

/-- The state `x` is checked from: `g`'s context, the flow and abort paths from before `g`, the
guard frame pushed. -/
def guardSt (s s1 : St) (tch : List Nat) (g : Expr) : St :=
  let f : Check.GuardFrame :=
    { level := s1.ctx.level, consumed := guardCons s.flow s1.flow, touched := tch,
      depth := s1.ctx.scopes.length, body := g, withs := s1.ctx.withs.length,
      pending := s1.ctx.pending.length, later := s1.ctx.later, block := s1.ctx.block,
      keepBlock := s1.ctx.keepBlock }
  { s1 with flow := s.flow, aborted := s.aborted, ctx := { s1.ctx with guards := f :: s1.ctx.guards } }

theorem guard_mem_cons {before after : Flow} {id : Nat} :
    id ∈ guardCons before after ↔ id < before.owned.size ∧ before.get id = true ∧ after.get id = false := by
  simp [guardCons, List.mem_filter, List.mem_range]

theorem guard_guarded_st {s s1 : St} {tch : List Nat} {kp : Expr} {id : Nat} :
    Guarded (guardSt s s1 tch kp) id ↔ id ∈ guardCons s.flow s1.flow ∨ Guarded s1 id := by
  simp [Guarded, guardSt]

/-- Where `on_abort` installs its guard (`guardSt`), the state `x` starts in is inside it. -/
theorem guardAt_st (s s1 : St) (tch : List Nat) (kp : Expr) {g : Check.GuardFrame}
    (hkb : s1.ctx.keepBlock = false)
    (hg : (guardSt s s1 tch kp).ctx.guards.head? = some g) : GuardAt s1 g (guardSt s s1 tch kp) := by
  simp only [guardSt, List.head?_cons, Option.some.injEq] at hg
  subst hg
  exact ⟨rfl, by simp [guardSt], by simp [guardSt], fun _ ht _ => ht, by simp [guardSt],
    ⟨Nat.le_refl _, fun _ _ h => h⟩, rfl, rfl, rfl, rfl, rfl, Int.le_refl _, hkb⟩


/-- The state `x` is checked from keeps the frame invariant; with no guard in force at the
install, its stack is the guard pushed (`synOK`'s nested-guard clause). -/
theorem guard_winv_st {p : Program} {s s1 : St} (tch : List Nat) {kp : Expr} (hw : WInv p s) (hc : Ctl p s s1)
    (hw1 : WInv p s1) (hg0 : s.ctx.guards = []) (hsy : synOK kp = true) (hex : codeS1 kp = true) :
    WInv p (guardSt s s1 tch kp) := by
  have hpf : ∀ id ∈ s.ctx.pending, id ∉ guardCons s.flow s1.flow := fun id hid hc' => by
    have := (guard_mem_cons.1 hc').2
    rw [hc.pend id hid] at this
    simp_all
  refine ⟨⟨hw1.prog, hw1.mute, ?_, hw1.withsLt, hw1.pendLe, hw1.pendSz, hw1.pendFresh, ?_,
    ?_, ?_, ?_, hw1.bindSz, hw1.bindLe, ?_, ?_, ?_, ?_, hw1.frame, hw1.selfIds, hw1.ownW,
    MutFree.of_ctx hw1.mutFree, hw1.kb, hw1.loanK, hw1.varK, fun j hj hk => by
      refine ⟨(hw1.genU j hj hk).1, ?_⟩
      by_cases hs : j < s.ctx.locals.size
      · exact (hw.genU j hs ((congrArg (·.kind) (hc.locals.getD hs)).symm.trans hk)).2
      · exact ⟨Flow.get_ge (by show s.flow.owned.size ≤ j; have := hw.flowSz; omega),
          fun u F hF => Flow.get_ge (by have := hw.abSz u F hF; omega)⟩⟩,
    .inr ⟨_, s1, ?_, hw1.toWInv0, hc.guards.trans hg0, guardAt_st s s1 tch kp hw1.kb rfl, hsy, hex, ?_⟩⟩
  · intro u F hF; rw [show (guardSt s s1 tch kp).ctx.withs = s.ctx.withs from hc.withs]
    exact hw.abKeys u F hF
  · intro id hid h
    rcases guard_guarded_st.1 h with h | h
    · exact hpf id (hc.pending ▸ hid) h
    · exact hw1.pendNG id hid h
  · intro u F hF id hid hl
    have hid' : id ∈ s.ctx.pending := hc.pending ▸ hid
    have e : lvlOf (guardSt s s1 tch kp) id = lvlOf s id := LocExt.lvl hc.locals (hw.pendSz id hid')
    rw [e] at hl
    exact hw.abPend u F hF id hid' hl
  · intro g hg id hid
    simp only [guardSt, List.mem_cons] at hg
    rcases hg with rfl | hg
    · have := (guard_mem_cons.1 hid).1
      exact Nat.lt_of_lt_of_le this (Nat.le_trans hw.flowSz hc.locals.size)
    · exact hw1.guardIds g hg id hid
  · exact Nat.le_trans hw.flowSz hc.locals.size
  · intro g hg
    simp only [guardSt, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact Int.le_refl _
    · exact hw1.guardLe g hg
  · intro u F hF
    exact Nat.le_trans (hw.abSz u F hF) hc.locals.size
  · exact hw1.outer
  · exact hw1.capsLe.of_ctx rfl rfl
  · simp only [guardSt, hc.guards, hg0]
  · intro id h; simp [guardSt] at h

/-- The state after `x` with the guard frame popped. -/
def guardPop (s3 : St) : St := { s3 with ctx := { s3.ctx with guards := s3.ctx.guards.drop 1 } }

theorem guard_ctl_pop {p : Program} {s s1 s3 : St} {tch : List Nat} {kp : Expr}
    (hc : Ctl p s s1) (hc3 : Ctl p (guardSt s s1 tch kp) s3) : Ctl p s (guardPop s3) := by
  have hk : Keeps s (guardSt s s1 tch kp) := hc.keeps.trans (keeps_triv rfl rfl rfl rfl rfl rfl rfl)
  refine ⟨hk.trans (hc3.keeps.trans (keeps_triv rfl rfl rfl rfl rfl rfl rfl)), ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hc3.scopes.trans hc.scopes
  · exact hc3.level.trans hc.level
  · exact hc3.withs.trans hc.withs
  · show s3.ctx.guards.drop 1 = _
    rw [hc3.guards]; exact hc.guards
  · exact hc3.pending.trans hc.pending
  · exact hc3.clause.trans hc.clause
  · exact hc.locals.trans ⟨hc3.locals.1, hc3.locals.2⟩
  · intro id hid
    exact hc3.pend id (hc.pending.symm ▸ hid)
  · exact (AbExt.of_eq (s := s) (s' := guardSt s s1 tch kp) rfl).trans hc3.ab ⟨hc.locals.1, hc.locals.2⟩
  · exact hc3.frame.trans hc.frame
  · exact hc3.resumeTy.trans hc.resumeTy
  · intro f id hf hid hu ho
    have o1 : OrigOn s (guardSt s s1 tch kp) f id := OrigOn.of_eq ho rfl
    exact o1.trans (hc3.forig f id (by show s1.ctx.frame = some f; rw [hc.frame]; exact hf)
      (Nat.lt_of_lt_of_le hid hc.locals.size) (Unbound.of_scopes hc.scopes hu) ho) hc3.ab
  · exact HdrEq.trans hc.hdr (HdrEq.trans (⟨rfl, rfl, rfl, rfl⟩ : HdrEq s1.ctx (guardSt s s1 tch kp).ctx)
      (HdrEq.trans hc3.hdr ⟨rfl, rfl, rfl, rfl⟩))

/-- The dead frame node across the guard's install, `x`'s run and the pop: `x` starts on the flow
and abort paths from before `g` (`guardSt`). -/
theorem guard_stk_pop {p : Program} {s s1 s3 : St} {tch : List Nat} {kp : Expr}
    (hc : Ctl p s s1) (hst3 : StaleK (guardSt s s1 tch kp) s3) : StaleK s (guardPop s3) :=
  fun f id hf hid hs => hst3 f id (by show s1.ctx.frame = some f; rw [hc.frame]; exact hf)
    (Nat.lt_of_lt_of_le hid hc.locals.size) (StaleAll.of_eq rfl rfl hs)

theorem guard_winv_pop {p : Program} {s3 : St} (hw : WInv p s3) : WInv p (guardPop s3) := by
  have hg : ∀ id, Guarded (guardPop s3) id → Guarded s3 id := fun id ⟨g, hg, h⟩ =>
    ⟨g, List.mem_of_mem_drop hg, h⟩
  refine ⟨⟨hw.prog, hw.mute, hw.abKeys, hw.withsLt, hw.pendLe, hw.pendSz, hw.pendFresh,
    fun id hid h => hw.pendNG id hid (hg id h), hw.abPend,
    fun g h id hid => hw.guardIds g (List.mem_of_mem_drop h) id hid, hw.flowSz, hw.bindSz, hw.bindLe,
    fun g h => hw.guardLe g (List.mem_of_mem_drop h), hw.abSz, hw.outer, hw.capsLe.of_ctx rfl rfl,
    hw.frame, hw.selfIds, hw.ownW, MutFree.of_ctx hw.mutFree, hw.kb, hw.loanK, hw.varK, hw.genU⟩,
    .inl ?_⟩
  show s3.ctx.guards.drop 1 = []
  rcases hw.stack with h | ⟨_, _, h, -⟩ <;> rw [h] <;> rfl

theorem guard_binds_ctl {p : Program} {s s1 : St} (hc : Ctl p s s1) : binds s1.ctx = binds s.ctx := by
  unfold binds; rw [hc.scopes]

theorem guard_crossed_st {p : Program} {s s1 : St} {tch : List Nat} {kp : Expr} (hc : Ctl p s s1)
    {u : Int} {id : Nat} (hn : id ∉ guardCons s.flow s1.flow) (hu : Unnamed s (W2.fv kp) id)
    (h : ¬ Crossed s.ctx u id) : ¬ Crossed (guardSt s s1 tch kp).ctx u id := by
  have hs : (guardSt s s1 tch kp).ctx.scopes = s.ctx.scopes := hc.scopes
  rintro ⟨g, hg, hlt, hid⟩
  simp only [guardSt, List.mem_cons] at hg
  rcases hg with rfl | hg
  · rcases hid with hid | hid | ⟨x, hx, hb⟩
    · exact hn hid
    · simp [innerIds, guardSt] at hid
    · simp only [siteBinds, guardSt, Nat.sub_self, List.drop_zero] at hb
      rw [hc.scopes] at hb
      exact hu x hx hb
  · refine h ⟨g, hc.guards ▸ hg, hlt, ?_⟩
    unfold innerIds siteBinds at hid
    rw [hs] at hid
    exact hid

/-- A bound local `g` does not name is not consumed by its guard frame. -/
theorem guard_not_cons {s s1 : St} {ng : List String} (hk : Keep ng s s1) {id : Nat}
    (hid : id ∈ locIds (binds s.ctx)) (hu : Unnamed s ng id) : id ∉ guardCons s.flow s1.flow := by
  intro h
  obtain ⟨_, h1, h2⟩ := guard_mem_cons.1 h
  rw [hk.flow id hid hu h1] at h2; cases h2

theorem guard_keep_pop {p : Program} {s s1 s3 : St} {tch : List Nat} {kp : Expr} {nx ng : List String}
    (hw : WInv p s) (hc : Ctl p s s1) (hk1 : Keep ng s s1) (hk : Keep nx (guardSt s s1 tch kp) s3)
    (hng : ∀ x ∈ W2.fv kp, x ∈ ng) :
    Keep (nx ++ ng) s (guardPop s3) := by
  have hb : binds (guardSt s s1 tch kp).ctx = binds s.ctx := by have := guard_binds_ctl hc; exact this
  have hun : ∀ id, Unnamed s (nx ++ ng) id → Unnamed (guardSt s s1 tch kp) nx id := fun id h x hx => by
    rw [hb]; exact h x (List.mem_append_left _ hx)
  have hug : ∀ id, Unnamed s (nx ++ ng) id → Unnamed s ng id := fun id h x hx =>
    h x (List.mem_append_right _ hx)
  have hgk : ∀ id, Unnamed s (nx ++ ng) id → Unnamed s (W2.fv kp) id := fun id h x hx =>
    hug id h x (hng x hx)
  have hlv : ∀ id, id ∈ locIds (binds s.ctx) → lvlOf (guardSt s s1 tch kp) id = lvlOf s id := fun id hid =>
    LocExt.lvl hc.locals (hw.bindSz id hid)
  refine ⟨fun id hid hu ho => hk.flow id (hb ▸ hid) (hun id hu) ho,
    fun u F hF hn id hid hl hu hcr ho => hk.paths u F hF hn id (hb ▸ hid) (by rw [hlv id hid]; exact hl)
      (hun id hu) (guard_crossed_st hc (guard_not_cons hk1 hid (hug id hu)) (hgk id hu) hcr) ho,
    fun u F F' hF hF' id hid hl hu hcr ho hFo => hk.old u F F' hF hF' id (hb ▸ hid)
      (by rw [hlv id hid]; exact hl) (hun id hu)
      (guard_crossed_st hc (guard_not_cons hk1 hid (hug id hu)) (hgk id hu) hcr)
      ho hFo⟩

mutual
/-- Code that borrows nothing (`bfree`: no `match &x`, S2) takes no payload borrow. -/
theorem guard_takes_w2 : ∀ (e : Expr), bfree e = true → Check.takesPayload.go e = false
  | .let_ _ _ _ a b, h | .seq _ a b, h | .bin _ _ a b, h | .onAbort _ a b, h => by
    simp only [bfree, Bool.and_eq_true] at h
    simp only [Check.takesPayload.go, guard_takes_w2 a h.1, guard_takes_w2 b h.2, Bool.or_false]
  | .if_ _ c t e, h => by
    simp only [bfree, Bool.and_eq_true] at h
    simp only [Check.takesPayload.go, guard_takes_w2 c h.1.1, guard_takes_w2 t h.1.2,
      guard_takes_w2 e h.2, Bool.or_false]
  | .assign _ _ e, h | .abort _ e, h | .event _ e, h | .resume _ _ e, h | .project _ e _, h
  | .new _ _ e, h => by
    simp only [bfree] at h
    simp only [Check.takesPayload.go, guard_takes_w2 e h]
  | .call _ _ _ _ as, h | .perform _ _ _ as, h | .variant _ _ _ as, h | .fieldLit _ _ _ as, h => by
    simp only [bfree] at h
    simp only [Check.takesPayload.go, guard_takesL_w2 as h]
  | .with_ _ _ _ _ as b, h => by
    simp only [bfree, Bool.and_eq_true] at h
    simp only [Check.takesPayload.go, guard_takesL_w2 as h.1, guard_takes_w2 b h.2, Bool.or_false]
  | .match_ _ none x _ bodies, h => by
    simp only [bfree, Bool.and_eq_true] at h
    simp only [Check.takesPayload.go, Option.isSome_none, guard_takes_w2 x h.1,
      guard_takesL_w2 bodies h.2, Bool.or_false]
  | .match_ _ (some _) .., h => by simp [bfree] at h
  | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .coin _, _ | .read .., _ | .structLit .., _
  | .destroy .., _ | .discard .., _ | .forget .., _ | .destroyCaps .., _ | .borrow .., _
  | .cancel .., _ | .queue .., _ | .push .., _ | .pop .., _ | .borrowMut .., _
  | .dropEmpty .., _ | .arena .., _ => by
    simp [Check.takesPayload.go]
  | .activate .., h | .allocRef .., h => by simp [bfree] at h
theorem guard_takesL_w2 : ∀ (es : List Expr), bfreeL es = true →
    Check.takesPayload.goList es = false
  | [], _ => rfl
  | e :: es, h => by
    simp only [bfreeL, Bool.and_eq_true] at h
    simp only [Check.takesPayload.goList, guard_takes_w2 e h.1, guard_takesL_w2 es h.2, Bool.or_false]
end

theorem guard_takes {x : Expr} (h : bfree x = true) : Check.takesPayload x = false :=
  guard_takes_w2 x h

/-- Code taking no payload borrow runs no `shapeNodes` before it (`takesPayload`). -/
theorem guard_shapeNodesFor {x : Expr} (h : Check.takesPayload x = false) :
    Check.shapeNodesFor x = pure () := by
  simp [Check.shapeNodesFor, h]

theorem placeVars_deref : ∀ {q : Place}, derefVar q = true → Check.placeVars q = [W2.placeName q]
  | .var _, _ => rfl
  | .deref q, h => by
    simp only [derefVar] at h
    simp only [Check.placeVars, W2.placeName, placeVars_deref h]
  | .selfField _, h | .field .., h | .gen .., h => by simp [derefVar] at h

mutual
/-- Every local the check takes an S1 expression to name, `check₂` does (`W2.fv`). -/
theorem freeVars_fv : ∀ e : Expr, codeS1 e = true → ∀ y ∈ Check.freeVars e, y ∈ W2.fv e
  | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .coin _, _ | .structLit .., _ => by
    simp [Check.freeVars]
  | .read _ (.var _), _ | .read _ (.selfField _), _ | .borrow _ (.var _), _ | .destroy .., _
  | .discard .., _ | .forget .., _ => by
    simp [Check.freeVars, Check.placeVars, W2.fv, W2.placeName]
  | .read _ (.deref q), h => by
    simp only [codeS1] at h
    have hq : Check.placeVars (.deref q) = [W2.placeName (.deref q)] := placeVars_deref h
    simp only [Check.freeVars, W2.fv, hq]
    exact fun _ hy => hy
  | .assign _ (.var x) e, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    intro y hy
    simp only [Check.freeVars, Check.placeVars, List.mem_append, List.mem_singleton] at hy
    simp only [W2.fv, W2.placeName, List.mem_cons]
    exact hy.imp id (freeVars_fv e h.1.1.2 y)
  | .let_ _ x _ a b, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    intro y hy
    simp only [Check.freeVars, List.mem_append, List.mem_filter] at hy
    simp only [W2.fv, List.mem_append, List.mem_filter]
    exact hy.imp (freeVars_fv a h.1.1.2 y) fun ⟨h1, h2⟩ => ⟨freeVars_fv b h.1.2 y h1, h2⟩
  | .seq _ a b, h | .bin _ _ a b, h | .onAbort _ a b, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    intro y hy
    simp only [Check.freeVars, List.mem_append] at hy
    simp only [W2.fv, List.mem_append]
    exact hy.imp (freeVars_fv a h.1.1 y) (freeVars_fv b h.1.2 y)
  | .if_ _ c t e, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    intro y hy
    simp only [Check.freeVars, List.mem_append] at hy
    simp only [W2.fv, List.mem_append]
    exact hy.imp (Or.imp (freeVars_fv c h.1.1.1 y) (freeVars_fv t h.1.1.2 y)) (freeVars_fv e h.1.2 y)
  | .event _ e, h | .abort _ e, h => by
    simp only [codeS1] at h
    simp only [Check.freeVars, W2.fv]
    exact freeVars_fv e h
  | .call _ _ _ _ args, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    simp only [Check.freeVars, W2.fv]
    exact freeVarsList_fv args h.1.2
  | .perform _ _ _ args, h | .variant _ _ _ args, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    simp only [Check.freeVars, W2.fv]
    exact freeVarsList_fv args h.1
  | .with_ _ c _ _ args body, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    intro y hy
    simp only [Check.freeVars, List.mem_append, List.mem_filter] at hy
    simp only [W2.fv, List.mem_append, List.mem_filter]
    exact hy.imp (freeVarsList_fv args h.1.1.1.1 y) fun ⟨h1, h2⟩ => ⟨freeVars_fv body h.1.2 y h1, h2⟩
  | .match_ _ none x pats bodies, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    intro y hy
    simp only [Check.freeVars, List.mem_append] at hy
    simp only [W2.fv, List.mem_append]
    exact hy.imp (freeVars_fv x h.1.1.2 y) (freeVarsArms_fv pats bodies h.1.2 y)
  | .match_ _ (some _) x pats bodies, h => by
    obtain ⟨-, _, _, hx, -, -, hb, -⟩ := codeS1_matchSome h
    intro y hy
    simp only [Check.freeVars, List.mem_append] at hy
    simp only [W2.fv, List.mem_append]
    exact hy.imp (freeVars_fv x (by rw [hx]; rfl) y) (freeVarsArms_fv pats bodies hb y)
  | .read _ (.field ..), h | .read _ (.gen ..), h | .borrow _ (.selfField _), h
  | .borrow _ (.deref _), h | .borrow _ (.field ..), h | .borrow _ (.gen ..), h
  | .assign _ (.selfField _) _, h | .assign _ (.deref _) _, h | .assign _ (.field ..) _, h
  | .assign _ (.gen ..) _, h | .borrowMut .., h | .destroyCaps .., h | .fieldLit .., h
  | .resume .., h | .cancel .., h | .queue _, h | .push .., h | .pop .., h | .dropEmpty .., h
  | .project .., h | .new .., h | .arena .., h | .activate .., h | .allocRef .., h | .tracked .., h
  | .pool .., h | .genNew .., h | .genGet .., h | .genSet .., h | .genFree .., h | .genLive .., h => by
    simp [codeS1] at h
theorem freeVarsList_fv : ∀ es : List Expr, codesS1 es = true → ∀ y ∈ Check.freeVarsList es, y ∈ W2.fvs es
  | [], _ => by simp [Check.freeVarsList]
  | e :: es, h => by
    simp only [codesS1, Bool.and_eq_true] at h
    intro y hy
    simp only [Check.freeVarsList, List.mem_append] at hy
    simp only [W2.fvs, List.mem_append]
    exact hy.imp (freeVars_fv e h.1 y) (freeVarsList_fv es h.2 y)
theorem freeVarsArms_fv : ∀ (ps : List Pat) (es : List Expr), codesS1 es = true →
    ∀ y ∈ Check.freeVarsArms ps es, y ∈ W2.armsFv ps es
  | [], _, _ | _ :: _, [], _ => by simp [Check.freeVarsArms]
  | p :: ps, e :: es, h => by
    simp only [codesS1, Bool.and_eq_true] at h
    intro y hy
    simp only [Check.freeVarsArms, List.mem_append, List.mem_filter] at hy
    simp only [W2.armsFv, List.mem_append, List.mem_filter]
    exact hy.imp (fun ⟨h1, h2⟩ => ⟨freeVars_fv e h.1 y h1, by simp [h2]⟩) (freeVarsArms_fv ps es h.2 y)
end

/-- Where the refinement speaks, a guard's names are none of its guarded expression's (`synOK`):
the guard's check where it is written always counts (`heldStart`). -/
theorem guard_apart {l : Nat} {x g : Expr} (hs : synOK (.onAbort l x g) = true)
    (hx : codeS1 x = true) (hg : codeS1 g = true) : Check.sharesLocal x g = false := by
  simp only [synOK, Bool.and_eq_true, List.all_eq_true] at hs
  simp only [Check.sharesLocal, List.any_eq_false, List.contains_iff_mem]
  intro y hy hyg
  have := hs.2 y (freeVars_fv x hx y hy)
  simp [freeVars_fv g hg y hyg] at this

/-- An `on_abort` a frame statement covers is checked with no guard in force, its guard `synOK`. -/
theorem GSyn.oa {s : St} {l : Nat} {x g : Expr} (h : GSyn s (.onAbort l x g)) :
    s.ctx.guards = [] ∧ synOK g = true :=
  ⟨h.nest.resolve_right (by simp [noGuard]), by
    have := h.syn; simp only [synOK, Bool.and_eq_true] at this; exact this.1.1.2⟩

/-- The guarded expression of a frame statement's `on_abort` is checked with its guard in force,
over code with no `on_abort` of its own (`synOK`'s nested-guard clause). -/
theorem guard_gsyn_x {s s1 : St} {l : Nat} {x g kp : Expr} {tch : List Nat}
    (hgs : GSyn s (.onAbort l x g)) : GSyn (guardSt s s1 tch kp) x := by
  have hs := hgs.syn; simp only [synOK, Bool.and_eq_true] at hs
  exact ⟨hs.1.1.1, .inr hs.1.2⟩

set_option maxHeartbeats 4000000 in
theorem ctlK_onAbort {p : Program} {n : Nat} (hB : CtlB p n) (hE : CtlE p n) :
    ∀ l x g, CtlAt p (Check.chkKind (n + 1)) (.onAbort l x g) := by
  intro l x g s hw2 hw hgs
  have hm0 := hw.mute
  simp only [codeT, codeS1, guardSide, Bool.and_eq_true] at hw2
  simp only [Check.chkKind, guard_apart hgs.syn hw2.1.1 hw2.1.2, Check.heldStart_apart, bind_assoc, pure_bind]
  qs_bindc; apply qs_prog; intro _ _
  rw [guard_shapeNodesFor (by simpa using hw2.2.1.1.2), pure_bind]
  qs_bindc; apply qs_getFlow; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_get; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_modifyCtx; intro _ _
  show QS _ (inGSt s true) _
  refine qs_bind' (fr_chkBlock n g) (fun _ => by fr_tac) (qs_mono (hB g _ (codeT_of_code _ hw2.1.2)
    (winv_inGSt true hw) (hgs.sub rfl (by gpart) (by gpart)))
    fun gi s1 ⟨hc1, hw1, hk1, _⟩ hm1 _ => ?_)
  qs_bindc; apply qs_modifyCtx; intro _ _
  show QS _ (inGSt s1 s.ctx.inGuard) _
  replace hc1 := ((ctl_inGSt s true).trans hc1).trans (ctl_inGSt s1 s.ctx.inGuard)
  replace hw1 := winv_inGSt s.ctx.inGuard hw1
  replace hk1 := keep_inGSt true s.ctx.inGuard hk1
  replace hm1 : (inGSt s1 s.ctx.inGuard).mute = s.mute := hm1
  generalize inGSt s1 s.ctx.inGuard = s1 at hc1 hw1 hk1 hm1 ⊢
  have hm0' : (guardRes s s1).mute = 0 := by rw [← hm0, ← hm1]; rfl
  qs_bindc; apply qs_getFlow; intro _ _
  qs_bindc; apply qs_modifyFlow; intro _ _
  qs_bindc; apply qs_modify; intro _ _
  change QS _ (guardRes s s1) _
  qs_bindc
  refine qs_mono (qs_guardBlockCheck hm0') fun _ s' ⟨hs', _, _⟩ _ _ => ?_
  subst hs'
  qs_bindc; qs_noopc; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; qs_noopc; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_modifyCtx; intro _ _
  change QS _ (guardSt s s1 _ g) _
  refine qs_bind' (fr_withLater _ (fr_chkExpr' n x)) (fun _ => by fr_tac)
    (qs_mono (call_later_ctl (fr_chkExpr' n x) (hE x) hw2.1.1
      (guard_winv_st _ hw hc1 hw1 hgs.oa.1 hgs.oa.2 hw2.1.2)
      (guard_gsyn_x hgs))
      fun i s3 ⟨hc3, hw3, hk3, hst3⟩ _ _ => ?_)
  qs_bindc; apply qs_modifyCtx; intro _ _
  change QS _ (guardPop s3) _
  qs_bindc; qs_noopc; intro _ _
  apply qs_pure
  exact ⟨guard_ctl_pop hc1 hc3, guard_winv_pop hw3, guard_keep_pop hw hc1 hk1 hk3 fun _ h => h,
    fun ha _ => by
      simp only [asgs, List.append_eq_nil_iff] at ha
      refine guard_stk_pop hc1 (hst3 ha.1 fun g' hg' => ?_)
      simp only [guardSt, List.mem_cons] at hg'
      rcases hg' with rfl | hg'
      · exact ha.2
      · rw [hc1.guards, hgs.oa.1] at hg'; cases hg'⟩

/-! ## `abort(v)` -/

/-! ## `abort(v)` -/

theorem guard_noop_handedValue (t : CTy) (os : List Nat) (allow : Check.OpRes) (line : Nat) :
    NoOp (Check.handedValue t os allow line) := by
  unfold Check.handedValue; no_tac
no_register guard_noop_handedValue

theorem guard_with_same {α} {s1 s : St} {m : Check.M α} {P : α → St → Prop} (hs : Same s1 s)
    (h : Same s1 s → QS m s P) : QS m s P := h hs

set_option maxHeartbeats 4000000 in
theorem ctlK_abort {p : Program} {n : Nat} (hE : CtlE p n) (hB : CtlB p n) :
    ∀ l v, CtlAt p (Check.chkKind (n + 1)) (.abort l v) := by
  intro l v s hw2 hw hgs
  have hm0 := hw.mute
  simp only [codeT, codeS1] at hw2
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  split
  rotate_left
  · qs_bindc; exact qs_err hm0
  rename_i cl _
  split
  · qs_bindc; exact qs_err hm0
  refine qs_bind' (fr_chkExpr' n v) (fun _ => by fr_tac) (qs_mono (hE v s (w2T hw2) hw
    (hgs.sub rfl (by gpart) (by gpart)))
    fun i s1 ⟨hc1, hw1, hk1, hst1⟩ hm1 _ => ?_)
  have hm1' : s1.mute = 0 := hm1.trans hm0
  -- the regions the abort's scopes own: S6 R5 only (`handedRegions_free`)
  have hprog : Check.usesMut s1.prog = false := hw1.prog ▸ hw1.mutFree.prog
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; qs_noopc; intro _ _
  simp only [Check.handedRegions_free hprog, pure_bind, Bool.false_eq_true, ↓reduceIte]
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac) (qs_mono (qs_expectTy_eq hm1')
    fun _ s2 hs2 _ _ => ?_)
  subst s2
  split
  · qs_bindc; apply qs_modify; intro _ _
    qs_bindc; qs_noopc; intro _ _
    qs_bindc; qs_noopc; intro _ _
    qs_bindc; apply qs_modify; intro _ _
    refine guard_with_same (s1 := s1) (same_triv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) fun hs => ?_
    have hc2 := hc1.trans (Ctl.of_same hs)
    refine qs_bind' (fr_pointCheck _ (fr_chkBlock n) _ _ _) (fun _ => by fr_tac)
      (qs_mono (qs_and (qs_pointCheck_ctl hB (WInv.of_same hw1 hs)) (qs_pointCheck_stkQ hB (WInv.of_same hw1 hs)))
      fun _ s3 ⟨⟨hc3, hw3, hk3, _⟩, hst3⟩ _ _ => ?_)
    · apply qs_pure
      refine ⟨hc2.trans hc3, hw3, ?_, fun ha hq => ?_⟩
      · exact (hk1.trans (Keep.of_same hs) hc1 hw).trans (hk3.mono (by simp)) hc2 hw
      · exact ((hst1 (by simpa [asgs] using ha) hq).trans hc1 (StaleK.of_sameJ hs.sameJ)).trans hc2
          (hst3 (hq.ctl hc2))
  · apply qs_pure
    exact ⟨hc1, hw1, hk1, fun ha hq => hst1 (by simpa [asgs] using ha) hq⟩

/-! ## `Good` -/

theorem guard_wd_onAbort {n l : Nat} {x g : Expr} (h : 3 * wd (.onAbort l x g) < n + 2) :
    3 * wd x < n ∧ 3 * wd g + 1 < n := by
  rw [wd] at h; omega

theorem guard_wd_abort {n l : Nat} {v : Expr} (h : 3 * wd (.abort l v) < n + 2) :
    3 * wd v < n := by
  rw [wd] at h; omega

set_option maxHeartbeats 4000000 in
theorem goodK_onAbort {p : Program} {C : W2.Cert} {n : Nat} (hGB : GoodB p C n) (hGE : GoodE p C n)
    (hB : CtlB p n) :
    ∀ l x g, 3 * wd (.onAbort l x g) < n + 2 → GoodAt p C (Check.chkKind (n + 1)) (.onAbort l x g) := by
  intro l x g hd s sc hw2 hsyn hw hgs hgl hcs hbt
  obtain ⟨hdx, hdg⟩ := guard_wd_onAbort hd
  have hm0 := hw.mute
  simp only [codeS1, guardSide, Bool.and_eq_true] at hw2
  simp only [synOK, Bool.and_eq_true] at hsyn
  simp only [Check.chkKind, guard_apart hgs.syn hw2.1.1 hw2.1.2, Check.heldStart_apart, bind_assoc, pure_bind]
  qs_bindc; apply qs_prog; intro _ _
  rw [guard_shapeNodesFor (by simpa using hw2.2.1.1.2), pure_bind]
  qs_bindc; apply qs_getFlow; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_get; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_modifyCtx; intro _ _
  show QS _ (inGSt s true) _
  have hgl0 : Glob p C (inGSt s true) :=
    { hgl with known := hgl.known, answers := hgl.answers, cert := hgl.cert }
  refine qs_bind' (fr_chkBlock n g) (fun _ => by fr_tac)
    (qs_mono (qs_and (hB g _ (codeT_of_code _ hw2.1.2) (winv_inGSt true hw)
        (hgs.sub rfl (by gpart) (by gpart)))
      (hGB g hdg _ sc hw2.1.2 hsyn.1.1.2 (winv_inGSt true hw) (hgs.sub rfl (by gpart) (by gpart))
        hgl0 (hcs.ctl (ctl_inGSt s true)) (hbt.ctl hw (ctl_inGSt s true))))
      fun gi s1 ⟨⟨hc1, hw1, _⟩, _⟩ hm1 hk1 => ?_)
  qs_bindc; apply qs_modifyCtx; intro _ _
  show QS _ (inGSt s1 s.ctx.inGuard) _
  replace hc1 := ((ctl_inGSt s true).trans hc1).trans (ctl_inGSt s1 s.ctx.inGuard)
  replace hw1 := winv_inGSt s.ctx.inGuard hw1
  have hkn : (inGSt s1 s.ctx.inGuard).known = s.known := hk1.known
  replace hm1 : (inGSt s1 s.ctx.inGuard).mute = s.mute := hm1
  generalize inGSt s1 s.ctx.inGuard = s1 at hc1 hw1 hkn hm1 ⊢
  have hm0' : (guardRes s s1).mute = 0 := by rw [← hm0, ← hm1]; rfl
  qs_bindc; apply qs_getFlow; intro _ _
  qs_bindc; apply qs_modifyFlow; intro _ _
  qs_bindc; apply qs_modify; intro _ _
  change QS _ (guardRes s s1) _
  qs_bindc
  refine qs_mono (qs_guardBlockCheck hm0') fun _ s' ⟨hs', _, _⟩ _ _ => ?_
  subst hs'
  qs_bindc; qs_noopc; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; qs_noopc; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_modifyCtx; intro _ _
  change QS _ (guardSt s s1 _ g) _
  have hb1 : binds s1.ctx = binds s.ctx := guard_binds_ctl hc1
  refine qs_bind' (fr_withLater _ (fr_chkExpr' n x)) (fun _ => by fr_tac)
    (qs_mono (call_later_good (fr_chkExpr' n x) (hGE x hdx) hw2.1.1 hsyn.1.1.1
      (guard_winv_st _ hw hc1 hw1 hgs.oa.1 hgs.oa.2 hw2.1.2)
      (guard_gsyn_x hgs)
      { hgl with known := by show KnownOK p C s1.known; rw [hkn]; exact hgl.known,
                 answers := by show AnswersOK s1.known; rw [hkn]; exact hgl.answers,
                 cert := by show CertOK p C s1.known; rw [hkn]; exact hgl.cert }
      (by have := hcs.ctl hc1; exact this) (by have := hbt.ctl hw hc1; exact this))
      fun i s3 hi _ _ => ?_)
  qs_bindc; apply qs_modifyCtx; intro _ _
  qs_bindc; qs_noopc; intro _ _
  exact qs_pure hi

set_option maxHeartbeats 4000000 in
theorem goodK_abort {p : Program} {C : W2.Cert} {n : Nat} (hGE : GoodE p C n) :
    ∀ l v, 3 * wd (.abort l v) < n + 2 → GoodAt p C (Check.chkKind (n + 1)) (.abort l v) := by
  intro l v hd s sc hw2 hsyn hw hgs hgl hcs hbt
  have hdv := guard_wd_abort hd
  have hm0 := hw.mute
  simp only [codeS1] at hw2
  simp only [synOK] at hsyn
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  split
  rotate_left
  · qs_bindc; exact qs_err hm0
  split
  · qs_bindc; exact qs_err hm0
  refine qs_bind' (fr_chkExpr' n v) (fun _ => by fr_tac)
    (qs_mono (hGE v hdv s sc hw2 hsyn hw (hgs.sub rfl (by gpart) (by gpart)) hgl hcs hbt)
      fun i s1 _ hm1 hk1 => ?_)
  -- the regions the abort's scopes own: S6 R5 only (`handedRegions_free`)
  have hprog : Check.usesMut s1.prog = false := by
    rw [hk1.prog]; exact hw.prog ▸ hw.mutFree.prog
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; qs_noopc; intro _ _
  simp only [Check.handedRegions_free hprog, pure_bind, Bool.false_eq_true, ↓reduceIte]
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac) (qs_mono (qs_expectTy_eq (hm1.trans hm0))
    fun _ s2 hs2 _ _ => ?_)
  subst s2
  split
  · qs_bindc; apply qs_modify; intro _ _
    qs_bindc; qs_noopc; intro _ _
    qs_bindc; qs_noopc; intro _ _
    qs_bindc; apply qs_modify; intro _ _
    exact qs_bind' (fr_pointCheck _ (fr_chkBlock n) _ _ _) (fun _ => by fr_tac) (qs_of fun _ _ => qs_pure rfl)
  · exact qs_pure rfl

end KW.Refine
