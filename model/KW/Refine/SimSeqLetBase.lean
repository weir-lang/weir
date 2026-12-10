/-
The steps of `let x = init; body` after `init`: the declared local, the body in its scope, and the
scope's end (`endScope`), as quiet specs over explicit states (`seqDecl`).
-/
module

public import KW.Refine.SimSeqOps
public import KW.Refine.EdgeSpec
public import KW.Refine.Stale

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- The state after `pushScope []; declare x t l` and recording the value's origins and owner. -/
def seqDecl (s : St) (x : String) (t : CTy) (l : Nat) (os : List Nat) (o : Check.Owner) : St :=
  { s with
    ctx := { s.ctx with
      locals := s.ctx.locals.push ⟨x, .var, t, s.ctx.level, l⟩
      scopes := [(x, .loc s.ctx.locals.size)] :: s.ctx.scopes }
    flow := (((((s.flow.set s.ctx.locals.size true).setOrig s.ctx.locals.size []).recordStores
      s.ctx.locals.size os l true).setOrig s.ctx.locals.size os).setOwner s.ctx.locals.size o) }

/-- The state after `endScope` of the scope `[(x, .loc id)]` over `rest`. -/
def seqEnd (s : St) (rest : List (List (String × Binding))) (id : Nat) : St :=
  { s with ctx := { s.ctx with scopes := rest }, flow := s.flow.set id false }

/-! ## Combinators for the branches the `do` notation duplicates -/

theorem seq_qs_ifDead {c : Prop} [Decidable c] {T : Check.M Check.Info} {s : St}
    {P : Check.Info → St → Prop} (hT : Fr T) (h : ∀ s', (c ∧ s' = seqDead s) ∨ (¬ c ∧ s' = s) → QS T s' P) :
    QS (if c then Check.modifyFlow (fun f => { f with dead := true }) >>= (fun _ => T) else T) s P := by
  split
  · exact qs_bind' (fr_modifyFlow _) (fun _ => hT) (qs_modifyFlow fun _ _ => h _ (Or.inl ⟨‹_›, rfl⟩))
  · exact h _ (Or.inr ⟨‹_›, rfl⟩)

theorem seq_qs_ifErr {α} {c : Prop} [Decidable c] {r : String} {l : Nat} {T1 T2 : Check.M α}
    {s : St} {P : α → St → Prop} (hm : s.mute = 0) (hT : Fr T1) (h : ¬ c → QS T2 s P) :
    QS (if c then Check.err r l >>= (fun _ => T1) else T2) s P := by
  split
  · exact qs_err_bind hm fun _ => hT
  · exact h ‹_›

/-! ## The declaration -/

theorem seq_qs_pushDecl {x : String} {t : CTy} {l : Nat} {os : List Nat} {o : Check.Owner} {s : St}
    {K : Nat → Check.M Check.Info} {P : Check.Info → St → Prop} (_hK : ∀ id, Fr (K id))
    (h : QS (K s.ctx.locals.size) (seqDecl s x t l os o) P) :
    QS (Check.pushScope [] >>= fun _ => Check.declare x t l >>= fun id =>
      Check.modifyFlow (fun f => ((f.recordStores id os l true).setOrig id os).setOwner id o) >>=
        fun _ => K id) s P := by
  exact h

theorem seq_qs_popScope {sc : List (String × Binding)} {rest : List (List (String × Binding))}
    {s : St} (hsc : s.ctx.scopes = sc :: rest) :
    QS Check.popScope s fun r s' => r = sc ∧ s' = { s with ctx := { s.ctx with scopes := rest } } := by
  unfold Check.popScope
  qs_bindc; apply qs_getCtx; intro _ _
  rw [hsc]
  dsimp only
  qs_bindc; apply qs_modifyCtx; intro _ _
  exact qs_pure ⟨rfl, rfl⟩

theorem seq_qs_endScope {x : String} {id : Nat} {rest : List (List (String × Binding))} {s : St}
    (hm : s.mute = 0) (hsc : s.ctx.scopes = [(x, .loc id)] :: rest) :
    QS Check.endScope s fun _ s' => s' = seqEnd s rest id ∧
      (s.flow.dead = false → s.flow.get id = true →
        Check.mustDestroy s.prog (s.ctx.locals.getD id default).ty = false) := by
  unfold Check.endScope
  refine qs_bind' fr_popScope (fun _ => by fr_tac)
    (qs_mono (seq_qs_popScope hsc) fun r s1 h _ _ => ?_)
  obtain ⟨rfl, rfl⟩ := h
  qs_bindc; apply qs_prog; intro _ _
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.forIn_cons, List.forIn_nil]
  qs_tac
  all_goals refine ⟨rfl, fun hd ho => ?_⟩
  · exact Bool.eq_false_iff.mpr ‹_›
  · exfalso
    apply ‹¬_›
    change (!s.flow.dead && s.flow.get id) = true
    rw [hd, ho]; rfl


/-- With no `&mut` parameter in force the scope end only reports (decisions 2460, 3664): quiet, no
local in scope outside the block `blk` holds `id` directly (R-Escape, S1b). -/
theorem qs_scopeEndEscape_ok {ib : Bool} {blk : List Nat} {id line : Nat} {s : St}
    (hm : s.mute = 0) :
    QS (Check.scopeEndEscape [] ib blk id line) s fun _ s' => s' = s ∧
      ∀ h ∈ scopeIds s.ctx, blk.contains h = false → id ∉ s.flow.orig h := by
  unfold Check.scopeEndEscape
  simp only [List.any_nil, Bool.and_false, Bool.not_false, Bool.and_true, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  refine qs_bind' fr_inScope (fun _ => by fr_tac) (qs_noop noop_inScope fun _ _ => ?_)
  have hsc : (Check.inScope.run s).1 = scopeIds s.ctx := rfl
  rw [hsc]
  refine qs_bind (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_forIn_all (Q := fun h => blk.contains h = false → id ∉ s.flow.orig h)
      (fun _ _ => by fr_tac) (fun a b => ?_) _ _) fun _ s' ⟨hs', hq⟩ _ => ?_)
  · qs_bindc; apply qs_origins; intro _ _
    split
    · qs_tac
    · rename_i hc
      refine qs_pure ⟨rfl, fun hb ho => hc ?_, _, rfl⟩
      rw [hb]; simpa using ho
  subst hs'
  split
  · qs_bindc; apply qs_getFlow; intro _ _
    qs_bindc
    refine qs_referentEnd_nil ?_
    intro _ _
    refine qs_modifyCtx ?_
    exact ⟨by rw [List.append_nil], fun h hh hb => hq h hh hb⟩
  · exact qs_pure ⟨rfl, fun h hh hb => hq h hh hb⟩

/-- Everything of `let x = init; body` after the declared type `t` of `x` is known; a quiet run
returns the body's origins (decision 2482), which hold not `x`'s local, and no local in scope outside
the block `blk` of the body holds it (R-Escape, S1b). -/
theorem seq_qs_letRestQ {n : Nat} {x : String} {l : Nat} {b : Expr} {ia : Check.Info} {t : CTy}
    {s : St} {P : Check.Info → St → Prop} (hm : s.mute = 0) (hmf : s.ctx.muts = [])
    (h : ∀ s3, (t = .never ∧ s3 = seqDead s) ∨ (t ≠ .never ∧ s3 = s) →
      QS (Check.chkChain n (s3.ctx.block ++ [s3.ctx.locals.size]) b) (seqDecl s3 x t l ia.origins ia.owner)
        fun bi s7 => s7.ctx.scopes = (seqDecl s3 x t l ia.origins ia.owner).ctx.scopes ∧
          ∀ s8, (bi.ty = .never ∧ s8 = seqDead s7) ∨ (bi.ty ≠ .never ∧ s8 = s7) →
            (s8.flow.dead = false → s8.flow.get s3.ctx.locals.size = true →
              Check.mustDestroy s8.prog (s8.ctx.locals.getD s3.ctx.locals.size default).ty = false) →
            s3.ctx.locals.size ∉ bi.origins →
            (∀ h ∈ scopeIds s8.ctx, (s3.ctx.block ++ [s3.ctx.locals.size]).contains h = false →
              s3.ctx.locals.size ∉ s8.flow.orig h) →
            P ⟨if s8.flow.dead = true then .never else bi.ty, ia.eff.join bi.eff, bi.origins, bi.owner⟩
              (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size)) :
    QS (do
      if t == .never then Check.modifyFlow fun f => { f with dead := true }
      Check.pushScope []
      let id ← Check.declare x t l
      Check.modifyFlow fun f => ((f.recordStores id ia.origins l true).setOrig id ia.origins).setOwner id ia.owner
      let c ← Check.getCtx
      let blk := c.block ++ [id]
      let bi ← Check.chkChain n blk b
      if bi.ty == .never then Check.modifyFlow fun f => { f with dead := true }
      let mut os := bi.origins
      if os.contains id then
        Check.err "R-Escape" (Check.tailLine b)
        os := []
      Check.scopeEndEscape c.muts (c.bodyLets.contains (x, l)) blk id (Check.closeLine b)
      Check.endScope
      let dead := (← Check.getFlow).dead
      return ({ ty := if dead then .never else bi.ty, eff := ia.eff.join bi.eff, origins := os,
                owner := bi.owner } : Check.Info)) s P := by
  refine seq_qs_ifDead (by fr_tac) fun s3 hs3 => ?_
  have hs3' : (t = .never ∧ s3 = seqDead s) ∨ (t ≠ .never ∧ s3 = s) := by
    rcases hs3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by simpa using h1, h2⟩
    · exact Or.inr ⟨by simpa using h1, h2⟩
  have hm3 : s3.mute = 0 := by rcases hs3' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hm
  refine seq_qs_pushDecl (fun _ => by fr_tac) ?_
  qs_bindc; apply qs_getCtx; intro _ _
  have hmf3 : (seqDecl s3 x t l ia.origins ia.owner).ctx.muts = [] := by
    rcases hs3' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hmf
  rw [hmf3]
  refine qs_bind' (fr_chkChain' _ _ _) (fun _ => by fr_tac)
    (qs_mono (h s3 hs3') fun bi s7 ⟨hsc, hk⟩ hm7 _ => ?_)
  refine seq_qs_ifDead (by fr_tac) fun s8 hs8 => ?_
  have hs8' : (bi.ty = .never ∧ s8 = seqDead s7) ∨ (bi.ty ≠ .never ∧ s8 = s7) := by
    rcases hs8 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by simpa using h1, h2⟩
    · exact Or.inr ⟨by simpa using h1, h2⟩
  have hm8 : s8.mute = 0 := by
    rcases hs8' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hm7.trans hm3
  have hsc8 : s8.ctx.scopes = [(x, .loc s3.ctx.locals.size)] :: s3.ctx.scopes := by
    rcases hs8' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hsc
  refine seq_qs_ifErr hm8 (by fr_tac) fun hnc => ?_
  have hno : s3.ctx.locals.size ∉ bi.origins := fun h' => hnc (by simpa using h')
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_scopeEndEscape_ok hm8) fun _ s9 ⟨hs9, hq⟩ _ _ => ?_)
  subst s9
  refine qs_bind' fr_endScope (fun _ => by fr_tac)
    (qs_mono (seq_qs_endScope hm8 hsc8) fun _ s9 ⟨hs9, hmd⟩ _ _ => ?_)
  subst hs9
  qs_bindc; apply qs_getFlow; intro _ _
  exact qs_pure (hk s8 hs8' hmd hno hq)

/-- `seq_qs_letRestQ` without the R-Escape facts. -/
theorem seq_qs_letRest {n : Nat} {x : String} {l : Nat} {b : Expr} {ia : Check.Info} {t : CTy}
    {s : St} {P : Check.Info → St → Prop} (hm : s.mute = 0) (hmf : s.ctx.muts = [])
    (h : ∀ s3, (t = .never ∧ s3 = seqDead s) ∨ (t ≠ .never ∧ s3 = s) →
      QS (Check.chkChain n (s3.ctx.block ++ [s3.ctx.locals.size]) b) (seqDecl s3 x t l ia.origins ia.owner)
        fun bi s7 => s7.ctx.scopes = (seqDecl s3 x t l ia.origins ia.owner).ctx.scopes ∧
          ∀ s8, (bi.ty = .never ∧ s8 = seqDead s7) ∨ (bi.ty ≠ .never ∧ s8 = s7) →
            (s8.flow.dead = false → s8.flow.get s3.ctx.locals.size = true →
              Check.mustDestroy s8.prog (s8.ctx.locals.getD s3.ctx.locals.size default).ty = false) →
            P ⟨if s8.flow.dead = true then .never else bi.ty, ia.eff.join bi.eff, bi.origins, bi.owner⟩
              (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size)) :
    QS (do
      if t == .never then Check.modifyFlow fun f => { f with dead := true }
      Check.pushScope []
      let id ← Check.declare x t l
      Check.modifyFlow fun f => ((f.recordStores id ia.origins l true).setOrig id ia.origins).setOwner id ia.owner
      let c ← Check.getCtx
      let blk := c.block ++ [id]
      let bi ← Check.chkChain n blk b
      if bi.ty == .never then Check.modifyFlow fun f => { f with dead := true }
      let mut os := bi.origins
      if os.contains id then
        Check.err "R-Escape" (Check.tailLine b)
        os := []
      Check.scopeEndEscape c.muts (c.bodyLets.contains (x, l)) blk id (Check.closeLine b)
      Check.endScope
      let dead := (← Check.getFlow).dead
      return ({ ty := if dead then .never else bi.ty, eff := ia.eff.join bi.eff, origins := os,
                owner := bi.owner } : Check.Info)) s P :=
  seq_qs_letRestQ hm hmf fun s3 hs3 => qs_mono (h s3 hs3) fun _ _ ⟨hsc, hk⟩ =>
    ⟨hsc, fun s8 hs8 hmd _ _ => hk s8 hs8 hmd⟩

end KW.Refine
