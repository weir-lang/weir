/-
One clause in its handler's body instance: a walk of `chkClause`'s `do` block (`site_walk`)
gathers the facts `site_leaf` needs; then the loop of `chkClauses` (`with_site_clauses`).
-/
module

public import KW.Refine.SimWithSiteSusp

@[expose] public section

set_option linter.deprecated false
namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy Summary)

section
variable {α β : Type}
theorem site_wp_gen {m : Check.M α} {s : St} {Q : α → St → Prop} (h : ∀ s', s' = s → WP m s' Q) :
    WP m s Q := h s rfl

/-- A step whose quiet spec is known, under a walk that checks quietness at its end. -/
theorem site_wq_bind {x : Check.M α} {f : α → Check.M β} {s : St} {Q : β → St → Prop}
    {P : α → St → Prop} (hx : Fr x) (hq : QS x s P)
    (h : ∀ a s1, x.run s = (a, s1) → Keeps s s1 → (Quiet s s1 → P a s1) → WP (f a) s1 Q) :
    WP (x >>= f) s Q := h _ _ rfl (hx s) hq

theorem site_wp_reach {os : List Nat} {f : List Nat → Check.M β} {s : St} {Q : β → St → Prop}
    (h : WP (f (s.flow.reach os)) s Q) : WP (Check.reach os >>= f) s Q := h

theorem site_wp_owned {i : Nat} {f : Bool → Check.M β} {s : St} {Q : β → St → Prop}
    (h : WP (f (s.flow.get i)) s Q) : WP (Check.owned i >>= f) s Q := h

theorem site_qs_discard {m : Check.M α} {s : St} {R : St → Prop}
    (h : QS m s fun _ s' => R s') : QS (discard m) s fun _ s' => R s' := h
end

/-- An error leaves a state no quiet run passes through. -/
theorem site_nq {a b c d : St} (k1 : Keeps a b) (hlt : b.diags.length < c.diags.length)
    (k2 : Keeps c d) : ¬ Quiet a d := fun hq => by
  have := k1.len; have := k2.len; have := hq.len; omega

theorem site_q {s a b c : St} (h1 : Keeps s a) (h2 : Keeps a b) (h3 : Keeps b c) (hq : Quiet s c) :
    Quiet a b := by
  have := h1.len; have := h2.len; have := h3.len; have := hq.len
  exact quiet_of_len h2 (by omega)

/-- An action that only reports (`NoOp`): a quiet path continues from the same state. -/
theorem site_wp_noop {x : Check.M α} {f : α → Check.M β} {s0 s : St} {P : β → St → Prop}
    (hn : NoOp x) (hf : ∀ a, Fr (f a)) (k0 : Keeps s0 s)
    (h : ∀ a, WP (f a) s fun r s' => Quiet s0 s' → P r s') :
    WP (x >>= f) s fun r s' => Quiet s0 s' → P r s' := by
  unfold WP
  intro hq
  have hrun : (x >>= f).run s = (f (x.run s).1).run (x.run s).2 := rfl
  rw [hrun] at hq ⊢
  by_cases h1 : Quiet s (x.run s).2
  · have e := (hn s).2 h1
    have := h (x.run s).1
    unfold WP at this
    rw [e] at hq ⊢
    exact this hq
  · exact absurd (site_q k0 ((hn s).1 s) (hf _ _) hq) h1

/-- `site_wp_noop` with a fact `R` a quiet run of the action gives. -/
theorem site_wp_noopR {x : Check.M α} {f : α → Check.M β} {s0 s : St} {P : β → St → Prop}
    {R : Prop} (hn : NoOp x) (hR : QS x s fun _ _ => R) (hf : ∀ a, Fr (f a)) (k0 : Keeps s0 s)
    (h : ∀ a, R → WP (f a) s fun r s' => Quiet s0 s' → P r s') :
    WP (x >>= f) s fun r s' => Quiet s0 s' → P r s' := by
  unfold WP
  intro hq
  have hrun : (x >>= f).run s = (f (x.run s).1).run (x.run s).2 := rfl
  rw [hrun] at hq ⊢
  by_cases h1 : Quiet s (x.run s).2
  · have e := (hn s).2 h1
    have := h (x.run s).1 (hR h1)
    unfold WP at this
    rw [e] at hq ⊢
    exact this hq
  · exact absurd (site_q k0 ((hn s).1 s) (hf _ _) hq) h1

theorem site_wp_errBlamed {β} {r : String} {l : Nat} {m : String} {b : Check.Blame} {s : St}
    {f : Unit → Check.M β} {Q : β → St → Prop} (hm : s.mute = 0)
    (h : ∀ s1, Keeps s s1 → s.diags.length < s1.diags.length → WP (f ()) s1 Q) :
    WP (Check.errBlamed r l m b >>= f) s Q :=
  wpk_bind (fr_errBlamed _ _ _ _) fun _ s1 he k => h s1 k (by
    have := errBlamed_len (r := r) (l := l) (m := m) (b := b) hm; rw [he] at this; dsimp only at this
    omega)

theorem site_wp_err {β} {r : String} {l : Nat} {s : St} {f : Unit → Check.M β}
    {Q : β → St → Prop} (hm : s.mute = 0)
    (h : ∀ s1, Keeps s s1 → s.diags.length < s1.diags.length → WP (f ()) s1 Q) :
    WP (Check.err r l >>= f) s Q := site_wp_errBlamed hm h

theorem site_wp_errMsg {β} {r : String} {l : Nat} {m : String} {s : St} {f : Unit → Check.M β}
    {Q : β → St → Prop} (hm : s.mute = 0)
    (h : ∀ s1, Keeps s s1 → s.diags.length < s1.diags.length → WP (f ()) s1 Q) :
    WP (Check.errMsg r l m >>= f) s Q := site_wp_errBlamed hm h

theorem site_not_not {b : Bool} (h : ¬ (!b) = true) : b = true := by cases b <;> simp_all

/-- The kind checks a quiet clause passes. -/
def SiteKF (cl : Clause) (op : OpDecl) (withTy : CTy) (bi : Check.Info) (eff : Check.Eff) : Prop :=
  (cl.kind = .tail ∨ cl.kind = .fallible → bi.ty = .never ∨ bi.ty = .fresh ∨
    (CTy.of op.ret).hasErr = true ∨ bi.ty.hasErr = true ∨ (CTy.of op.ret).same bi.ty = true) ∧
  (cl.kind = .terminal → eff.aborts.isEmpty = true ∧ (bi.ty == .never || bi.ty == .err) = true) ∧
  (cl.kind = .raise → bi.ty = .never ∨ bi.ty = .fresh ∨ withTy.hasErr = true ∨
    bi.ty.hasErr = true ∨ withTy.same bi.ty = true) ∧
  (W2.kindS cl.kind = true → bi.ty = .never ∨ bi.ty = .fresh ∨ withTy.hasErr = true ∨
    bi.ty.hasErr = true ∨ withTy.same bi.ty = true)

/-- What `chkClause` does after the parameters: nothing, or (a clause with a `cont k` binder)
declare `k` and mark it a continuation the clause owns. -/
def SiteCont (cl : Clause) (op : OpDecl) (s4 s2 : St) : Prop :=
  (cl.cont = none → s2 = s4) ∧
  ∀ k, cl.cont = some k → ∃ id sd, (Check.declare k (if Check.suspends cl.kind then
    CTy.cont (CTy.of op.ret) cl.kind else .err) cl.line).run s4 = (id, sd) ∧
      s2 = { sd with flow := sd.flow.setOwner id .ownCont }

theorem site_sinv_nil {s1 : St} {sc : List (String × Binding)} {lv : Int}
    (hsc : s1.ctx.scopes = [] :: [sc]) (hlv : s1.ctx.level = lv) : SInv s1 sc lv [] s1 :=
  ⟨[], hsc, UnitGrow.refl _, .nil, fun _ h => by simp [locIds] at h, List.nodup_nil, hlv,
    fun _ h => by simp at h, rfl, fun _ h => by simp [locIds] at h⟩

/-- The parameter loop's accumulator (`chkClause`'s `params`) names the locals of the clause's
scope, in order. -/
def SIds (sc : List (String × Binding)) (prs : List (Nat × Option Nat)) (st : St) : Prop :=
  ∀ ps, st.ctx.scopes = ps :: [sc] → prs.map (·.1) = locIds ps

theorem site_ids_step {sc ps : List (String × Binding)} {prs : List (Nat × Option Nat)}
    {st S : St} {x : String} (r : Option Nat) (hids : SIds sc prs st)
    (hps : st.ctx.scopes = ps :: [sc])
    (hS : S.ctx.scopes = (ps ++ [(x, .loc st.ctx.locals.size)]) :: [sc]) :
    SIds sc (prs ++ [(st.ctx.locals.size, r)]) S := by
  intro ps' h
  rw [hS] at h
  injection h with h
  subst h
  rw [List.map_append, hids ps hps, unit_locIds_append]
  rfl

set_option maxHeartbeats 4000000 in
/-- A walk of `chkClause`'s run: quiet, it establishes `ClauseAt` of its effect (a suspending
clause's body by `TailB`). -/
theorem site_walk {p : Program} {C : W2.Cert} {m : Nat} {h : HandlerDecl} {ed : EffectDecl}
    {inst : List CapInfo} {sigs : List W2.Sig} {withTy : CTy} {rE : Check.Eff}
    {own : Option Check.Eff} {cl : Clause} {op : OpDecl} {s : St}
    (hall : All p C m) (htail : TailB p C m) (hside : W3.W3Side p) (hg : Glob p C s)
    (hp : s.prog = p) (hm : s.mute = 0)
    (hh : Check.handlerDecl p h.name = some h) (hed : Check.effectDecl p h.effect = some ed)
    (hsigs : SigsRel p sigs inst) (hU : ∀ sg ∈ sigs, sg ∈ SigU p C)
    (hlen : h.caps.length = inst.length)
    (hci : ∀ ci ∈ inst, CapOK p ci.sig ∧ ci.level ≤ s.ctx.level) (hci0 : ∀ ci ∈ inst, 0 ≤ ci.level)
    (hwt : withTy.hasErr = false)
    (hwn : withTy ≠ .never)
    (hcl : cl ∈ h.clauses) (hop : ed.ops.find? (·.name == cl.op) = some op)
    (hsyn : synOK cl.body = true) (hwd : 3 * wd cl.body + 1 < m)
    (hout : Check.OUTER ≤ s.ctx.level) (hesc : ∀ ci ∈ inst, ci.escapes = []) :
    WP (Check.chkClause (m + 1) h cl op ((h.caps.map (·.name)).zip inst) withTy rE own) s
      fun r s' => Quiet s s' → ClauseAt p C h sigs inst withTy r.eff cl := by
  have hum : Check.usesMut s.prog = false := hp ▸ usesMut_false hg.frag hg.decl
  have hhm : h ∈ p.handlers := List.mem_of_find?_eq_some hh
  have hpq := hg.decl.clauseSig h hhm cl hcl
  obtain ⟨hoty, -⟩ := site_opSig hg.decl hed hop
  rw [Check.chkClause]
  apply wp_save
  wp_let
  apply wp_get
  wp_let
  wp_let
  refine site_wq_bind (fr_enterHandlerLocal _ _ _ _ _)
    (site_qs_and (site_qs_and (fin_qs_enterHL _ _ _ _ _ _) (site_qs_enterHL_rt _ _ _ _ _ _))
      (site_qs_and (site_qs_and (fin_qs_enterHL_kb _ _ _ _ _ _) (fin_qs_enterHL_ng _ _ _ _ _ _))
        (fin_qs_enterHL_hdr _ _ _ _ _ _))) ?_
  intro _ sE _ kE fE
  apply wp_newLocal
  apply wp_modifyCtx
  apply wp_pushScope
  -- `self`'s fields received in `*self`: nothing without `&mut` (`receiveSelf_free`)
  simp -zeta only [Check.receiveSelf_free hum, pure_bind]
  refine site_wp_gen fun s3 e3 => ?_
  -- the frame node, set before the clause's scope is pushed
  obtain ⟨sR, hsR⟩ : ∃ sR : St, sR = { unitPush sE ⟨cl.op, .frame, .unit, Check.OUTER, 0⟩ (cl.kind != .raise) [] with
      ctx := { (unitPush sE ⟨cl.op, .frame, .unit, Check.OUTER, 0⟩ (cl.kind != .raise) []).ctx with
        frame := some sE.ctx.locals.size } } := ⟨_, rfl⟩
  have gR := unitGrow_push sE ⟨cl.op, .frame, .unit, Check.OUTER, 0⟩ (cl.kind != .raise) []
  have kR : Keeps sE sR := by subst hsR; exact keeps_triv rfl rfl rfl rfl rfl rfl rfl
  have g3 : UnitGrow sR s3 := by
    subst e3 hsR
    exact fin_grow_ctx _ _ rfl rfl rfl rfl rfl rfl rfl
  have sc3 : s3.ctx.scopes = [] :: sE.ctx.scopes := by subst e3; rfl
  have r3 : s3.ctx.resumeTy = sE.ctx.resumeTy := by subst e3 hsR; rfl
  have hm3 : s3.mute = 0 := g3.keeps.mute.trans (kR.mute.trans (kE.mute.trans hm))
  clear e3
  wp_jpi (fun _ s1 => Keeps s3 s1 ∧ (Quiet s3 s1 → s1 = s3 ∧ cl.params.length = op.params.length))
  rotate_left
  · intro jp hjp
    refine wp_ite (fun hc => ?_) (fun hc => ?_)
    · apply wpk_bind (fr_err _ _); intro _ s1 he k1
      have h1 : s1.diags.length = s3.diags.length + 1 := by
        have := err_len (r := "W-Arity") (l := cl.line) hm3; rw [he] at this; exact this
      exact hjp _ _ ⟨k1, fun hq => absurd hq (site_nq (Keeps.refl _) (by omega) (Keeps.refl _))⟩
    · exact hjp _ _ ⟨Keeps.refl _, fun _ => ⟨rfl, by simpa using hc⟩⟩
  intro _ s1 ⟨k1, q1⟩
  wp_let
  wp_let
  simp -zeta only [hum, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Check.brandOwner_free hum, Check.clauseExit_free hum, Check.capsThrough_free hum,
    Check.noteWithin_free hum,
    Check.resultLoans_free hum, pure_bind]
  refine site_wq_bind (fr_forIn fun _ _ => by fr_tac)
    (P := fun prs s4 => ∀ sc, s1.ctx.level = s.ctx.level + 1 → s1.ctx.scopes = [] :: [sc] →
      s1.ctx.frame = some sE.ctx.locals.size →
      SInv s1 sc (s.ctx.level + 1) (cl.params.zip op.params) s4 ∧ SIds sc prs s4)
    (fun hq sc hlv hsc hfr1 => unit_qs_forIn (cl.params.zip op.params)
      (fun done (prs : List (Nat × Option Nat)) st =>
        SInv s1 sc (s.ctx.level + 1) done st ∧ SIds sc prs st) (fun _ _ => by fr_tac) ?_
      _ [] rfl [] s1 ⟨site_sinv_nil hsc hlv, fun ps h => by
        rw [hsc] at h; injection h with h; subst h; rfl⟩ hq) ?_
  · intro done a rest b st hL ⟨hI, hids⟩
    obtain ⟨prm, d⟩ := a
    have hmem : (prm, d) ∈ cl.params.zip op.params := by rw [← hL]; simp
    obtain ⟨ps, hps, hgst, -, -, -, -, -⟩ := id hI
    have hmst : st.mute = 0 := hgst.keeps.mute.trans (k1.mute.trans hm3)
    have hstp : st.prog = p :=
      hgst.keeps.prog.trans (k1.prog.trans (g3.keeps.prog.trans (kR.prog.trans (kE.prog.trans hp))))
    dsimp only
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_expectTy hmst)
      fun _ s1' ⟨e1, hx⟩ _ _ => ?_)
    subst e1
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (unit_qs_declare hps fun _ _ => ?_)
    have hq := hpq prm (List.of_mem_zip hmem).1
    have hdty := hoty d (List.of_mem_zip hmem).2
    cases hr : W2.isRefTy prm.ty
    · have hcb := frag_carries hg.frag (tyW2_of_tyW4 hq hr)
      simp only [hp, hcb, Bool.false_eq_true, ↓reduceIte]
      exact qs_pure ⟨_, rfl, site_sinv_val cl.line hq (unit_expect4 hdty hq hx) hI hps
        (by rw [hstp]; exact hcb), site_ids_step _ hids hps rfl⟩
    · -- a borrow parameter points into the perform site's frame
      simp only [hp, carries_of_ref hr, ↓reduceIte]
      qs_bindc; apply qs_modifyFlow; intro _ _
      exact qs_pure ⟨_, rfl, site_sinv_ref cl.line hq (unit_expect4 hdty hq hx) hI hps
        (hgst.frame.trans hfr1), site_ids_step _ hids hps rfl⟩
  intro prs s4 _ k4 fL
  wp_jpi (fun _ s' => s' = s4)
  rotate_left
  · intro jp hjp; exact hjp _ _ rfl
  intro _ s' e; subst s'
  wp_jpi (fun _ s2 => Keeps s4 s2 ∧ SiteCont cl op s4 s2)
  rotate_left
  · intro jp hjp
    split
    · rename_i k heq
      try wp_let
      apply wpk_bind (fr_declare _ _ _); intro id sd hd kd
      unfold Check.modifyFlow
      apply wp_modify
      refine hjp _ _ ⟨kd.trans (keeps_triv rfl rfl rfl rfl rfl rfl rfl), fun hn => ?_, fun k' hk' => ?_⟩
      · rw [hn] at heq; cases heq
      · rw [hk'] at heq; cases heq
        exact ⟨id, sd, hd, rfl⟩
    · rename_i hn
      exact hjp _ _ ⟨Keeps.refl _, fun _ => rfl, fun k' hk' => absurd hk' (hn k')⟩
  intro _ s2 ⟨k2, c2⟩
  apply wp_modify
  refine site_wp_gen fun s4' e4 => ?_
  have g4 : UnitGrow s2 s4' := by
    subst e4
    exact ⟨⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩, rfl, rfl,
      rfl, rfl, rfl, ⟨Nat.le_refl _, fun _ _ h => h⟩, rfl, rfl, id, fun _ _ => rfl, rfl, rfl,
      fun _ h => MutFree.of_ctx h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
  have sc4 : s4'.ctx.scopes = s2.ctx.scopes := by subst e4; rfl
  have r4 : s4'.ctx.resumeTy = s2.ctx.resumeTy := by subst e4; rfl
  have o4 : s4'.flow = s2.flow := by subst e4; rfl
  clear e4
  apply wpk_bind (fr_chkBlock _ _); intro bi s5 hB k5
  apply wp_get
  wp_let
  apply wp_modify
  refine site_wp_gen fun s6 e6 => ?_
  have e6c : s6.ctx = s5.ctx := by subst e6; rfl
  have e6f : s6.flow = s5.flow := by subst e6; rfl
  have k6 : Keeps s5 s6 := by
    subst e6; exact ⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩
  clear e6
  have hm6 : s6.mute = 0 := by rw [k6.mute, k5.mute, g4.keeps.mute, k2.mute, k4.mute, k1.mute, hm3]
  apply wp_getCtx
  apply site_wp_reach
  wp_let
  apply wp_getFlow
  -- R-HandOut clause 2: a live value is judged by `handedValue` (decision 3661)
  wp_jpi (fun _ s7 => Keeps s6 s7 ∧ (Quiet s6 s7 → s7 = s6 ∧ (s6.flow.dead = false →
    Check.isTailLike cl.kind = true → ∀ x ∈ s6.flow.reach bi.origins, HandOK s6 true true x)))
  rotate_left
  · intro jp hjp
    refine wp_ite (fun c1 => ?_) (fun c1 => hjp _ _ ⟨Keeps.refl _, fun _ =>
      ⟨rfl, fun hd => absurd hd (by simpa using c1)⟩⟩)
    wp_let
    refine site_wq_bind (fr_discard (fr_handedValue _ _ _ _))
      (site_qs_discard (qs_handedValue_ok hm6)) fun _ s7 _ k7 f7 => ?_
    refine hjp _ _ ⟨k7, fun q => ⟨(f7 q).1, fun _ ht x hx => ?_⟩⟩
    have := HandOK.state_true ((f7 q).2 x hx)
    simpa [ht] using this
  intro _ s7 ⟨k7, q7⟩
  have hm7 : s7.mute = 0 := by rw [k7.mute, hm6]
  wp_let
  wp_let
  wp_jpi (fun _ _ s' => s' = s7)
  rotate_left
  · intro jp hjp; exact hjp _ _ _ rfl
  intro _ _ s' e; subst s'
  wp_let
  apply wpk_bind fr_endScope; intro _ s8 hEnd k8
  have hm8 : s8.mute = 0 := by rw [k8.mute, hm7]
  wp_jpi (fun _ s9 => Keeps s8 s9 ∧ (Quiet s8 s9 → s9 = s8))
  rotate_left
  · intro jp hjp
    refine wp_ite (fun _ => ?_) (fun _ => hjp _ _ ⟨Keeps.refl _, fun _ => rfl⟩)
    exact site_wq_bind (fr_ownedOut _ _ _) (fun hq => (noop_ownedOut _ _ _ _).2 hq) fun _ s9 _ k9 f9 =>
      hjp _ _ ⟨k9, f9⟩
  intro _ s9 ⟨k9, q9⟩
  have hm9 : s9.mute = 0 := by rw [k9.mute, hm8]
  wp_jpi (fun _ s10 => Keeps s9 s10 ∧ (Quiet s9 s10 → SiteKF cl op withTy bi (siteEff own cl.kind cl.body bi.eff)))
  rotate_left
  · intro jp hjp
    split
    · rename_i heq
      exact site_wq_bind (fr_expectTy _ _ _) (qs_expectTy hm9) fun _ s10 _ k10 f10 =>
        hjp _ _ ⟨k10, fun q => ⟨fun _ => (f10 q).2, (fun hk => by rw [heq] at hk; cases hk),
          (fun hk => by rw [heq] at hk; cases hk), (fun hk => by rw [heq] at hk; cases hk)⟩⟩
    · rename_i heq
      exact site_wq_bind (fr_expectTy _ _ _) (qs_expectTy hm9) fun _ s10 _ k10 f10 =>
        hjp _ _ ⟨k10, fun q => ⟨fun _ => (f10 q).2, (fun hk => by rw [heq] at hk; cases hk),
          (fun hk => by rw [heq] at hk; cases hk), (fun hk => by rw [heq] at hk; cases hk)⟩⟩
    · rename_i heq
      wp_jpi (fun _ s10 => Keeps s9 s10 ∧ (Quiet s9 s10 →
        (siteEff own cl.kind cl.body bi.eff).aborts.isEmpty = true ∧ (bi.ty == .never || bi.ty == .err) = true))
      rotate_left
      · intro jp2 hjp2
        refine wp_ite (fun _ => site_wp_errBlamed hm9 fun s1 k hl => hjp2 _ _ ⟨k, fun hq => absurd hq
          (site_nq (Keeps.refl _) hl (Keeps.refl _))⟩) (fun c => ?_)
        refine wp_ite (fun _ => site_wp_errMsg hm9 fun s1 k hl => hjp2 _ _ ⟨k, fun hq => absurd hq
          (site_nq (Keeps.refl _) hl (Keeps.refl _))⟩)
          (fun c' => hjp2 _ _ ⟨Keeps.refl _, fun _ => ⟨site_not_not c, site_not_not c'⟩⟩)
      intro _ s10 ⟨k10, q10⟩
      have hm10 : s10.mute = 0 := by rw [k10.mute, hm9]
      refine wp_ite (fun _ => site_wp_errBlamed hm10 fun s1 k hl => hjp _ _ ⟨k10.trans k, fun hq =>
        absurd hq (site_nq k10 hl (Keeps.refl _))⟩) (fun _ => hjp _ _ ⟨k10, fun q =>
          ⟨(fun hk => by rw [heq] at hk; rcases hk with hk | hk <;> cases hk), fun _ => q10 q,
            (fun hk => by rw [heq] at hk; cases hk), (fun hk => by rw [heq] at hk; cases hk)⟩⟩)
    · rename_i hn1 hn2 hn3
      exact site_wq_bind (fr_expectTy _ _ _) (qs_expectTy hm9) fun _ s10 _ k10 f10 =>
        hjp _ _ ⟨k10, fun q => ⟨(fun hk => by rcases hk with hk | hk <;> simp_all),
          (fun hk => by simp_all), fun _ => (f10 q).2, fun _ => (f10 q).2⟩⟩
  intro _ s10 ⟨k10, q10⟩
  have hm10 : s10.mute = 0 := by rw [k10.mute, hm9]
  wp_let
  wp_let
  wp_let
  wp_jpi (fun _ s11 => Keeps s10 s11 ∧ (Quiet s10 s11 →
    (Check.Edges.mk ((siteEff own cl.kind cl.body bi.eff).edges.a && cl.kind != .terminal)
      (siteEff own cl.kind cl.body bi.eff).edges.s).subset
        (Check.kindEdges cl.kind) = true))
  rotate_left
  · intro jp hjp
    refine wp_ite (fun _ => ?_) (fun c => hjp _ _ ⟨Keeps.refl _, fun _ => site_not_not c⟩)
    wp_let
    exact site_wp_errBlamed hm10 fun s1 k hl => hjp _ _ ⟨k, fun hq => absurd hq
      (site_nq (Keeps.refl _) hl (Keeps.refl _))⟩
  intro _ s11 ⟨k11, q11⟩
  apply wp_get
  wp_let
  apply wp_modify
  apply wp_restore
  refine site_wp_gen fun sF eF => ?_
  have kF : Keeps s11 sF := by
    subst eF; exact ⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩
  clear eF
  apply wp_pure
  intro hq
  have S10 := k11.trans kF
  have S9 := k10.trans S10
  have S8 := k9.trans S9
  have S7 := k8.trans S8
  have S6 := k7.trans S7
  have S5 := k6.trans S6
  have S4' := k5.trans S5
  have S2 := g4.keeps.trans S4'
  have S4 := k2.trans S2
  have S1 := k4.trans S4
  have S3 := k1.trans S1
  have SE := kR.trans (g3.keeps.trans S3)
  have P3 : Keeps s s3 := (kE.trans kR).trans g3.keeps
  have P1 := P3.trans k1
  have P4 := P1.trans k4
  have P2 := P4.trans k2
  have P4' := P2.trans g4.keeps
  have P5 := P4'.trans k5
  have P6 := P5.trans k6
  have P7 := P6.trans k7
  have P8 := P7.trans k8
  have P9 := P8.trans k9
  have P10 := P9.trans k10
  have qB := site_q P4' k5 S5 hq
  have qEnd := site_q P7 k8 S8 hq
  have kf := q10 (site_q P9 k10 S10 hq)
  have hsub := q11 (site_q P10 k11 kF hq)
  obtain ⟨⟨⟨-, lE, cE, wE, gE, pE, aE, dE, zE, -, oE, mE, nE, sc, scE, hcE⟩, rtE⟩, ⟨⟨bE, lnE, vnE⟩, ngE⟩,
    yE⟩ := fE (site_q (Keeps.refl s) kE SE hq)
  have ngR : ∀ j < sR.ctx.locals.size, (sR.ctx.locals.getD j default).kind ≠ .generation := by
    subst hsR
    intro j hj
    by_cases h : j < sE.ctx.locals.size
    · exact fun hk => ngE j h ((congrArg (·.kind) (gR.locals.getD h)).symm.trans hk)
    · exact gR.newK j (Nat.not_lt.mp h) hj
  have mE' := mE p (usesMut_false hg.frag hg.decl)
  obtain ⟨e1, har⟩ := q1 (site_q P3 k1 S1 hq)
  obtain ⟨hL, hids⟩ := fL (site_q P1 k4 S4 hq) sc (by rw [e1, g3.level]; subst hsR; exact lE)
    (by rw [e1, sc3, scE]) (by rw [e1, g3.frame, hsR])
  rw [e1] at hL
  obtain ⟨_, _, gL, _⟩ := id hL
  obtain ⟨e7, hsh⟩ := q7 (site_q P6 k7 S7 hq)
  rw [e7] at hEnd
  subst hsR
  cases hkS : W2.kindS cl.kind with
  | false =>
    have e2 := c2.1 (hg.ops.cont_none hhm hcl hkS)
    subst e2
    exact ClauseAt.mono (effLe_ite_join _ _ _) (site_leaf hall hg hp hm hh hed hsigs hU hlen hci hwt
      hcl hkS hop hsyn hwd hout (kE.trans kR) lE cE wE gE pE aE dE (gR.flowSz zE)
      (fun f hf => by
        simp at hf; subst hf
        exact ⟨by simp [unitPush], nE.frameNode (l := ⟨cl.op, .frame, .unit, Check.OUTER, 0⟩) wE rfl
          rfl (cl.kind != .raise) []⟩)
      ⟨_, rfl, by simp [unitPush], fun hk => by simp [unitPush, hk, Flow.get_setOrig, Flow.get_set],
        fun hk => by simp [unitPush, Flow.get_setOrig, Flow.get_set, bne_iff_ne, hk]⟩
      oE (MutFree.of_ctx mE') yE (by simpa using hcE) g3 hL har g4 sc4 o4
      (g4.keepBlock.trans (gL.keepBlock.trans (g3.keepBlock.trans bE)))
      (g4.loans.trans (gL.loans.trans (g3.loans.trans lnE)))
      (g4.variants.trans (gL.variants.trans (g3.variants.trans vnE)))
      hB qB e6c e6f k6 hEnd (e7 ▸ qEnd)
      (fun hd hk x hx => hsh (by rw [e6f]; exact hd)
        (by rcases hk with hk | hk <;> simp [Check.isTailLike, hk]) x (by rw [e6f]; exact hx))
      kf.1 kf.2.1 kf.2.2.1 hsub hesc ngR)
  | true =>
    obtain ⟨k, hk⟩ : ∃ k, cl.cont = some k := by
      have := ((hg.ops h hhm).2 cl hcl).2
      rw [hkS] at this
      cases hc : cl.cont with
      | none => rw [hc] at this; cases this
      | some k => exact ⟨k, rfl⟩
    obtain ⟨id, sd, hd, e2⟩ := c2.2 k hk
    have hsus : Check.suspends cl.kind = true := by
      revert hkS; cases cl.kind <;> simp [W2.kindS, Check.suspends]
    rw [hsus, if_pos rfl] at hd
    have kd : Keeps s4 sd := by
      have := fr_declare k (CTy.cont (CTy.of op.ret) cl.kind) cl.line s4
      rw [hd] at this
      exact this
    subst e2
    have qd := site_q P4 kd ((unitGrow_setOwner sd id .ownCont).keeps.trans S2) hq
    exact site_leaf_susp htail hside.2 hg hp hm hh hed hsigs hU hlen hci hci0 hwt hwn hcl hkS hk
      hop hsyn hwd hout (kE.trans kR) lE cE wE gE pE aE dE (gR.flowSz zE)
      (fun f hf => by
        simp at hf; subst hf
        exact ⟨by simp [unitPush], nE.frameNode (l := ⟨cl.op, .frame, .unit, Check.OUTER, 0⟩) wE rfl
          rfl (cl.kind != .raise) []⟩)
      ⟨_, rfl, fun hk => by simp [unitPush, Flow.get_setOrig, Flow.get_set, bne_iff_ne, hk]⟩
      oE (MutFree.of_ctx mE') bE lnE vnE rtE yE (by simpa using hcE) g3 r3 hL har
      hd qd g4 o4 sc4 r4 hB qB e6c e6f k6 hEnd (e7 ▸ qEnd) (kf.2.2.2 hkS)
      (fun t x h0 hx => esc_why h0 hx fun hc => by
        cases own with
        | none => rfl
        | some o => simp only [Option.isSome_some, Bool.and_true] at hc; simp [hc]) hesc ngR

theorem site_clause {p : Program} {C : W2.Cert} {m : Nat} {h : HandlerDecl} {ed : EffectDecl}
    {inst : List CapInfo} {sigs : List W2.Sig} {withTy : CTy} {rE : Check.Eff}
    {own : Option Check.Eff} {cl : Clause} {op : OpDecl} {s : St}
    (hall : All p C m) (htail : TailB p C m) (hside : W3.W3Side p) (hg : Glob p C s)
    (hp : s.prog = p) (hm : s.mute = 0)
    (hh : Check.handlerDecl p h.name = some h) (hed : Check.effectDecl p h.effect = some ed)
    (hsigs : SigsRel p sigs inst) (hU : ∀ sg ∈ sigs, sg ∈ SigU p C)
    (hlen : h.caps.length = inst.length)
    (hci : ∀ ci ∈ inst, CapOK p ci.sig ∧ ci.level ≤ s.ctx.level) (hci0 : ∀ ci ∈ inst, 0 ≤ ci.level)
    (hwt : withTy.hasErr = false)
    (hwn : withTy ≠ .never)
    (hcl : cl ∈ h.clauses) (hop : ed.ops.find? (·.name == cl.op) = some op)
    (hsyn : synOK cl.body = true) (hwd : 3 * wd cl.body + 1 < m)
    (hout : Check.OUTER ≤ s.ctx.level) (hesc : ∀ ci ∈ inst, ci.escapes = []) :
    QS (Check.chkClause (m + 1) h cl op ((h.caps.map (·.name)).zip inst) withTy rE own) s
      fun r s' => ClauseAt p C h sigs inst withTy r.eff cl ∧ Same s s' := fun hq =>
  ⟨site_walk hall htail hside hg hp hm hh hed hsigs hU hlen hci hci0 hwt hwn hcl hop hsyn hwd hout hesc hq,
    inert_chkClause _ _ _ _ _ _ _ _ s⟩

set_option maxHeartbeats 1000000 in
/-- The clauses at a `with` site: each establishes `ClauseAt` of its own effect, which
`chkClauses` lists at its index. -/
theorem with_site_clauses {p : Program} {C : W2.Cert} {m : Nat} {t : St} {h : HandlerDecl}
    {ed : EffectDecl} {inst : List CapInfo} {sigs : List W2.Sig} {withTy : CTy} {rE : Check.Eff}
    {effs : List (Option Check.Eff)}
    (hall : ∀ m' ≤ m + 1, All p C m') (htail : ∀ m' ≤ m + 1, TailB p C m')
    (hside : W3.W3Side p) (hg : Glob p C t) (hp : t.prog = p) (hm : t.mute = 0)
    (hh : Check.handlerDecl p h.name = some h) (hed : Check.effectDecl p h.effect = some ed)
    (hsigs : SigsRel p sigs inst) (hU : ∀ sg ∈ sigs, sg ∈ SigU p C)
    (hlen : h.caps.length = inst.length)
    (hci : ∀ ci ∈ inst, CapOK p ci.sig ∧ ci.level ≤ t.ctx.level) (hci0 : ∀ ci ∈ inst, 0 ≤ ci.level)
    (hwt : withTy.hasErr = false)
    (hwn : withTy ≠ .never)
    (hwd : ∀ cl ∈ h.clauses, 3 * wd cl.body + 4 < m)
    (hsyn : ∀ cl ∈ h.clauses, synOK cl.body = true)
    (hops : ∀ cl ∈ h.clauses, (W2.findOp p h.effect cl.op).isSome = true)
    (hout : Check.OUTER ≤ t.ctx.level) (hesc : ∀ ci ∈ inst, ci.escapes = []) :
    QS (Check.chkClauses (m + 1) h ed ((h.caps.map (·.name)).zip inst) withTy rE effs) t
      fun r _ => ∀ (k : Nat) cl, h.clauses[k]? = some cl →
        ∃ e, r.2.2.1[k]? = some (some e) ∧ ClauseAt p C h sigs inst withTy e cl := by
  cases m with
  | zero =>
    intro _ k cl hk
    exact absurd (hwd cl (List.mem_of_getElem? hk)) (by omega)
  | succ m =>
  have hall' := hall m (by omega)
  have htail' := htail m (by omega)
  rw [Check.chkClauses]
  refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac) (qs_mono (unit_qs_forIn h.clauses
    (fun done (b : Check.Eff × Check.Eff × List (Option Check.Eff) × Bool × Bool × Nat) st =>
      Same t st ∧ b.2.2.1.length = done.length ∧
      ∀ (k : Nat) cl, done[k]? = some cl →
        ∃ e, b.2.2.1[k]? = some (some e) ∧ ClauseAt p C h sigs inst withTy e cl)
    (fun _ _ => by fr_tac) ?_ h.clauses [] rfl _ t ⟨Same.refl t, rfl, fun _ _ h => nomatch h⟩)
    fun b s1 hI _ _ => qs_pure hI.2.2)
  intro done cl rest b st hL ⟨hst, hlenI, hdone⟩
  have hcl : cl ∈ h.clauses := by rw [← hL]; simp
  obtain ⟨esc, atw, cls, rd, ri, i⟩ := b
  dsimp only at hlenI hdone ⊢
  split
  · rename_i op hop
    have hc := site_clause (own := (effs[i]?).join) (rE := rE) hall' htail' hside
      (site_glob hst.keeps.known hg) (hst.keeps.prog.trans hp) (hst.keeps.mute.trans hm) hh hed
      hsigs hU hlen (fun ci hci' => by rw [hst.ctx]; exact hci ci hci') hci0 hwt hwn hcl hop
      (hsyn cl hcl) (by have := hwd cl hcl; omega) (by rw [hst.ctx]; exact hout)
      hesc
    refine qs_bind' (inert_chkClause _ _ _ _ _ _ _ _).fr (fun _ => by fr_tac) (qs_mono hc
      fun r s2 ⟨hca, hs2⟩ _ _ => ?_)
    have hI : Same t s2 ∧ (cls ++ [some r.eff]).length = (done ++ [cl]).length ∧
        ∀ (k : Nat) c, (done ++ [cl])[k]? = some c →
          ∃ e, (cls ++ [some r.eff])[k]? = some (some e) ∧ ClauseAt p C h sigs inst withTy e c := by
      refine ⟨hst.trans hs2, by simp [hlenI], fun k c hk => ?_⟩
      rcases Nat.lt_or_ge k done.length with hlt | hge
      · rw [List.getElem?_append_left hlt] at hk
        obtain ⟨e, he, hca'⟩ := hdone k c hk
        exact ⟨e, by rw [List.getElem?_append_left (by omega)]; exact he, hca'⟩
      · rw [List.getElem?_append_right hge] at hk
        have hk0 : k - done.length = 0 := by
          rcases Nat.eq_zero_or_pos (k - done.length) with h0 | h0
          · exact h0
          · rw [List.getElem?_eq_none (by simp; omega)] at hk; cases hk
        rw [hk0] at hk; simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
        refine ⟨r.eff, ?_, hca⟩
        rw [List.getElem?_append_right (by omega), hlenI, hk0]; rfl
    split
    · exact qs_pure ⟨_, rfl, hI⟩
    · exact qs_pure ⟨_, rfl, hI⟩
  · rename_i hnone
    exfalso
    have hf := hops cl hcl
    have he : W2.findEffect p h.effect = some ed := hed
    simp only [W2.findOp, he, Option.bind_some, Option.isSome_iff_exists] at hf
    obtain ⟨op, hop⟩ := hf
    exact hnone op hop
end KW.Refine
