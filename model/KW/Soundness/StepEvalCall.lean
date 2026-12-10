/-
Eval-mode steps for calls, performs, variants, guards and `with`.
-/
module

public import KW.Soundness.EvalFacts
public import KW.Soundness.StepBorrow

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert} {g : Ghost}

/-! ## Calls and performs -/

theorem real_find_not_loc {σ : Store} {x : String} :
    ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env → (∀ t o, Γ.find x ≠ some (.loc t o)) →
      (∀ t, Γ.find x ≠ some (.held t)) → (∀ r, Γ.find x ≠ some (.ref r)) →
      ∀ c, lookup env x ≠ some (.cell c)
  | [], [], _, _, _, _, c, h => by simp [lookup] at h
  | (y, e) :: Γ, (y', b) :: env, ⟨hy, he, hr⟩, hn, hh, hrf, c, h => by
    subst hy
    simp only [lookup, List.find?_cons] at h
    by_cases hyx : y = x
    · subst hyx
      simp at h; subst h
      cases e with
      | loc t o => exact hn t o (by simp [Ctx.find])
      | held t => exact hh t (by simp [Ctx.find])
      | ref r => exact hrf r (by simp [Ctx.find])
      | _ => simp only [EntryReal] at he
    · have hb : (y == x) = false := by simpa using hyx
      simp only [hb] at h
      refine real_find_not_loc hr (fun t o h' => hn t o ?_) (fun t h' => hh t ?_)
        (fun r h' => hrf r ?_) c (by simpa [lookup] using h)
      · simp [Ctx.find, hb, h']
      · simp [Ctx.find, hb, h']
      · simp [Ctx.find, hb, h']
  | [], _ :: _, h, _, _, _, _, _ | _ :: _, [], h, _, _, _, _, _ => absurd h id

theorem wp_cap {s : State} {Q : Nat → State → Prop} {env : Env} {c : String} {i : Nat}
    (hl : lookup env c = some (.cap i)) (h : Q i s) : WP (cap env c) s Q := by
  unfold cap; simp only [hl]; exact h

/-- A capability's signature in a realized context is served by the instance its name binds. -/
theorem real_capSig {σ : Store} {Γ : Ctx} {env : Env} {x : String} {sg : Sig}
    (hr : Real p C σ Γ env) (h : Ctx.capSig Γ x = some sg) :
    ∃ i, lookup env x = some (.cap i) ∧ Serves p C σ sg i := by
  unfold Ctx.capSig at h
  split at h
  · rename_i s hf; cases h; exact real_find_cap hr hf
  · rename_i ie hf; cases h; exact real_find_inst hr hf
  · contradiction

/-- A capability argument satisfying its bound: a `.cap` entry's or a capability instance's. -/
theorem capArgSat_spec {Γ : Ctx} {c : String} {b : Sig} (h : capArgSat Γ c b = true) :
    ∃ sg, Ctx.capSig Γ c = some sg ∧ sg.sat b = true := by
  unfold capArgSat at h
  split at h
  · rename_i s hf; exact ⟨s, by simp [Ctx.capSig, hf], h⟩
  · rename_i ie hf; exact ⟨ie.sig, by simp [Ctx.capSig, hf], h⟩
  · contradiction

/-- A call's entry is a use of the capabilities it is given and what they reach. -/
private theorem use_of_callUse {Γ Γ' : Ctx} {f : String} {caps : List String} {hs : List Node}
    (h : callUse p C Γ f caps hs = some Γ') :
    Γ.use p (Γ.entered (caps.filterMap Γ.lvl)) hs = some Γ' := by
  simp only [KW.W2.callUse] at h
  split at h
  · contradiction
  · exact h

/-- A call's entry passed the callee's modes and loan pairs over its capability arguments' levels. -/
private theorem callUse_checks {Γ Γ' : Ctx} {f : String} {caps : List String} {hs : List Node}
    (h : callUse p C Γ f caps hs = some Γ') :
    Γ.modesOk p ((C.modes.lookup f).getD []) (caps.filterMap Γ.lvl) = true ∧
    ∀ ab ∈ (C.loans.lookup f).getD [], Γ.loanBad p none (caps.filterMap Γ.lvl) ab = false := by
  simp only [KW.W2.callUse] at h
  split at h
  · contradiction
  · rename_i hc
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true, 
      List.any_eq_true, not_exists, not_and] at hc
    exact ⟨by simpa using hc.1.1, fun ab hab => by simpa using hc.1.2 ab hab⟩

/-- A call's entry only kills borrows. -/
private theorem le_callUse {Γ Γ' : Ctx} {f : String} {caps : List String} {hs : List Node}
    (h : callUse p C Γ f caps hs = some Γ') : Ctx.Le p Γ Γ' :=
  Ctx.Le.use (use_of_callUse h)

/-- `chk` only consumes: a capability entry stays at its level. -/
theorem Ctx.GLe.ent_cap {Γ Δ : Ctx} (h : Ctx.GLe p Γ Δ) {n : Nat} {s : Sig}
    (he : Δ.ent n = some (.cap s)) : Γ.ent n = some (.cap s) := by
  obtain ⟨a, ha, hab⟩ := (h.toPw.ent).2 _ he
  cases a <;> simp only [Entry.GLe] at hab
  subst hab; exact ha

/-- `chk` only consumes: a capability instance entry stays at its level. -/
theorem Ctx.GLe.ent_inst {Γ Δ : Ctx} (h : Ctx.GLe p Γ Δ) {n : Nat} {ie : InstE}
    (he : Δ.ent n = some (.inst ie)) : Γ.ent n = some (.inst ie) := by
  obtain ⟨a, ha, hab⟩ := (h.toPw.ent).2 _ he
  cases a <;> simp only [Entry.GLe] at hab
  subst hab; exact ha

/-- A name bound to a capability in a realized context: its level binds the instance. -/
theorem real_lvl_cap {σ : Store} {Γ : Ctx} {env : Env} (hr : Real p C σ Γ env) {x : String}
    {e : Entry} {i : Nat} (hf : Γ.find x = some e) (hl : lookup env x = some (.cap i)) :
    ∃ n, Γ.lvl x = some n ∧ Γ.ent n = some e ∧ envAt env n = some (.cap i) := by
  obtain ⟨n, b, h1, h2, h3, h4, -⟩ := real_find_at hr hf
  rw [hl] at h4; cases h4
  exact ⟨n, h1, h2, h3⟩

/-- A use of a capability that is no instance entry enters only it, which is not exclusive: it
kills nothing it needs to (5b-fin). -/
theorem killAt_cap {Γ : Ctx} {l : Nat} {s : Sig} (he : Γ.ent l = some (.cap s)) :
    KillAt p Γ [l] := by
  intro n r m _ _ _ hx
  have hml : m ≠ l := by rintro rfl; simp [Ctx.excl, he] at hx
  simp [Ctx.mayEnter, Ctx.entered, he, Ctx.param, hml]

section
variable {s : State} {env : Env} {Γ Γk : Ctx} {o : Out} {w n : Nat} {l : Nat}
  (hwf : WfState p C s) (hmo : modeObjs s.mode = []) (hreal : RealW p C (s.store g) Γ env w)
  (henv : EnvOK w env) (hw : w ≤ s.cells.length) (hnI : n ≤ s.insts.length)
  (hfb : FinOK Γ env n s.k)
  (hle : o.ty ≠ .never → Ctx.Le p o.ctx Γk)
  (hkty : KTy p C (s.store g) Γk env o.ty o.os o.ab w n s.k)
  (habok : AbOK p C (s.store g) o.arr Γ env w n s.k)
  (hcap : ∀ x ∈ envCaps env, x ∈ modeCaps s.mode) (hsus : SusOK (s.store g) Γ env s.k)
include hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus

omit hwf hmo hreal henv hw hnI hfb hkty habok hcap hsus in
/-- What a call, perform or variant constructor goes on with (`ThenK` of a target that is not a
`with`): from its targets' unwinds and the check's result, whose origins hold what the operands'
reach (decision W4o-1) and, a perform's, what it borrows of its instance (`ThenRes`, 5c-op-c). -/
theorem ThenK.of_tgt {σ : Store} {U : Nat → Ctx → Prop} {t : Then} {Γ' Γu : Ctx} {R : Ty}
    {ab : Bool} {os aos : List Node} (hnw : ∀ h c ids body, t ≠ .with_ h c ids body)
    (hu : Ctx.Le p Γ' Γu) (hkl : ThenKill p C Γu env t)
    (h1 : ∀ t', ThenTgt p C σ t t' → U t' Γu) (h2 : R ≠ .never → o.ty = R ∧ Ctx.Le p Γu o.ctx)
    (h3 : R ≠ .never → tyOs R (Γu.reach aos) ⊆ os) (h4 : R ≠ .never → ThenRes C Γu env R os t) :
    ThenK p C σ U t Γ' env R ab Γk o.ty os aos := by
  have h2' : R ≠ .never → o.ty = R ∧ Ctx.Le p Γu Γk ∧ tyOs R (Γu.reach aos) ⊆ os ∧
      ThenRes C Γu env R os t := fun hR => by
    obtain ⟨e1, e2⟩ := h2 hR
    exact ⟨e1, e2.trans (hle (e1 ▸ hR)), h3 hR, h4 hR⟩
  cases t with
  | with_ h c ids body => exact absurd rfl (hnw h c ids body)
  | _ => exact ⟨Γu, hu, hkl, h1, h2'⟩

omit hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus in
theorem tyOs_sub_append_right (R : Ty) (xs ys : List Node) : tyOs R ys ⊆ tyOs R (xs ++ ys) := by
  unfold tyOs; split
  · exact List.subset_append_right _ _
  · exact List.Subset.refl _

omit hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus in
theorem tyOs_sub_append (R : Ty) (xs ys : List Node) : tyOs R xs ⊆ tyOs R (xs ++ ys) := by
  unfold tyOs; split
  · exact List.subset_append_left _ _
  · exact List.Subset.refl _

omit hle in
/-- Operands checked by `chkArgs` against what `t` expects, then `t` itself, which goes on with
what `hlive` says (`ThenK`) unless an operand ends the check. The operands run in turn, each in the
context the earlier ones leave (`hcc`); after a borrow one they are atomic (`hok`, 5c-res-b). -/
theorem eval_args_then {es : List Expr} {t : Then} {ts : List Ty} {R : Ty}
    {Γ' : Ctx} {arr : List Arr} {dead : Bool} {aos : List Node} (hth : ThenTy p C (s.store g) t ts R)
    (htc : ∀ x ∈ thenCaps t, x ∈ envCaps env) (hts : ThenSus p C (s.store g) s.k t)
    (hes : W4.exprsInW4m (matchOk p) es = true ∧ SelfOK p Γ (W4.finsInM (matchOk p) · es) ∧
      W4.argsIns (W4.sigOf p) es = true) (hok : W4.argsOkTs ts es = true) (hcc : Ctx.Bnd Γ)
    (hargs : chkArgs p C Γ [] ts es = some (Γ', arr, dead, aos)) (hsub : ∀ r ∈ arr, r ∈ o.arr)
    (hlive : dead = false → ThenK p C (s.store g)
      (fun t' Γa => UTy p C (s.store g) t' Γa env w n s.k) t Γ' env R o.ab Γk o.ty o.os aos)
    (hph : ∀ f, s.k.head? = some f → ¬ PendRef f) :
    WP (args es env t (thenDo t · env)) { s with line := l } (Post p C) := by
  have hte : ThenEnv env t := by
    cases t with
    | fn fd ids => exact fun j hj => envCaps_envAt (htc j (by simpa [thenCaps] using hj))
    | with_ h c ids body => exact fun j hj => envCaps_envAt (htc j (by simpa [thenCaps] using hj))
    | perform i op => exact envCaps_envAt (htc i (by simp [thenCaps]))
    | _ => trivial
  refine wp_args _ _ _ _ (fun hnil => ?_) fun e rest hcons => ?_
  · subst hnil
    obtain ⟨rfl, hr⟩ := chkArgs_nil hargs
    cases hr
    refine wp_thenDo (s := s) (s0 := { s with line := l }) (vs := []) hwf hwf.prog hwf.frozen
      hwf.noalias hwf.acts (hwf.nabnd.same rfl (NaFw.of_eq rfl rfl rfl) rfl) rfl
      (inv_step (s := s) (pop := []) (push := [_]) (base := s.k) (by rfl) rfl (by rfl) (by simp)
        (by simp [frameInst])
        (by
          rintro x (hx | ⟨g, hg, hx⟩)
          · simp [modeCaps] at hx
          · simp only [List.mem_singleton] at hg; subst hg
            simp only [frameCaps, List.mem_append] at hx
            exact .inl (hcap x (hx.elim id (htc x))))
        (Kept.of_eq rfl rfl) (by simp) (by simp) hwf.scope)
      (hwf.pend.frames (pop := []) (push := [.args [] [] env t]) rfl rfl (by simp [PendRef]) hph rfl)
      hth rfl
      (by simp) (fun _ _ _ h => by simp at h) hreal henv hw hnI hfb (fun _ _ _ h => by simp at h)
      (hlive rfl) id hkty hts hte
      hsus hcc fun o => ?_
    simp only [heldObjs, hmo]
    simp only [List.flatMap_nil, List.nil_append, List.count_append]
    omega
  · subst hcons
    obtain ⟨hrb, hrs, hra⟩ := hes
    simp only [W4.exprsInW4m, Bool.and_eq_true] at hrb
    simp only [W4.argsIns, Bool.and_eq_true] at hra
    obtain ⟨t1, ts', rfl, oe, hoe, -, hcase⟩ := chkArgs_consA hwf.frag hok hra.1 hcc hargs
    have hsube : ∀ r ∈ oe.arr, r ∈ o.arr := fun r hr => hsub r (by
      rcases hcase with ⟨-, hr'⟩ | ⟨-, -, -, -, Γ2, arr2, d2, os2, -, hr'⟩ |
          ⟨-, -, -, -, Γ2, d2, os2, -, -, hr'⟩ <;>
        cases hr' <;> simp [hr])
    refine post_eval (g := g) hwf hmo rfl rfl rfl rfl rfl rfl rfl (by simp [frameInst])
      (fun _ _ _ h => nomatch h)
      (fun x hx => by simp only [frameCaps, List.mem_append] at hx; exact hx.elim id (htc x)) hcap
      ⟨Γ, oe.ctx, oe, w, n, hreal, henv, hw, hnI, hfb.cons _, hoe, fun _ => Ctx.Le.refl _, ?_,
      abOK_push (fun _ _ h => by rw [UTy]; exact ⟨fun _ hv => absurd hv (by simp), h⟩)
        (abOKw_sub hsube habok), .inl ⟨hrb.1, hrs.mono fun _ h' => by
          simp only [W4.finsInM, Bool.and_eq_true] at h'; exact h'.1, hra.1⟩,
      susOK_push (X := [.args _ _ _ _]) (freshWB_of (by simp)) hsus,
      hcc⟩ hph
    rw [KTy]
    refine ⟨rfl, fun _ => ⟨⟨hrb.2, (hrs.gle (chk_gle e hoe)).mono fun _ h' => by
        simp only [W4.finsInM, Bool.and_eq_true] at h'; exact h'.2, hra.2⟩,
        susOK_gle (chk_gle e hoe) hsus,
      (chk_bnd hwf.frag e hoe hra.1 hcc).1⟩, hts, hte, t1 :: ts', R, [],
      Γk, o.ty, o.os, o.ab, hth, by simp, fun _ _ _ h => by simp at h, fun _ => by simp [anyMd],
      kty_ab hkty fun h => ?_, fun hn => ?_⟩
    · simp only [Bool.or_eq_true] at h
      exact h.elim (Out.ab_of_sub hsube) id
    · rcases hcase with ⟨hn', -⟩ | ⟨-, rfl, hnr', hok', Γ2, arr2, d2, os2, hr, hr'⟩ |
        ⟨-, rfl, hr0, hat', Γ2, d2, os2, hr, hal, hr'⟩
      · exact absurd hn' hn
      · simp only [Prod.mk.injEq] at hr'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hr'
        have hs2 : ∀ r ∈ arr2, r ∈ o.arr := fun r h => hsub r (List.mem_append_right _ h)
        refine ⟨by simp, by simpa using hok', [], fun h => absurd (hnr'.symm.trans h) Bool.false_ne_true,
          fun _ _ _ _ h => by simp at h, fun h => ?_, Γ', arr2, dead, _,
          by simpa using hr,
          fun hne => Out.ab_of_sub (o := ⟨.unit, Γ', arr2, []⟩) hs2 (by
            cases arr2 with
            | nil => exact absurd rfl hne
            | cons => rfl),
          abOKw_gle (chk_gle e hoe) (abOKw_sub hs2 habok), fun hd =>
            ⟨by unfold Ctx.alive Ctx.reach; cases Γ'.length <;> simp [Ctx.reachF],
              by simpa using hlive hd⟩⟩
        rcases h with h | ⟨_, h, _⟩
        · rw [hnr'] at h; cases h
        · simp at h
      · -- a borrow operand: pending while the atomic operands after it run, then popped alive
        simp only [Prod.mk.injEq] at hr'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hr'
        exact ⟨by simp, by simpa using atomsTs_argsOkTs hat', oe.os, fun _ => List.Subset.refl _,
          fun _ _ _ _ h => by simp at h, fun _ => by simpa using hat', Γ', [], dead, os2,
          by simpa using hr, fun hne => absurd rfl hne,
          abOKw_gle (chk_gle e hoe) (abOKw_sub (fun r h => by cases h) habok),
          fun hd => ⟨hal hd, hlive hd⟩⟩

omit hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus in
theorem capSigs_cons_eq (Γ' : Ctx) (x : String) (xs : List String) :
    capSigs Γ' (x :: xs) = (Ctx.capSig Γ' x).bind fun sg => (capSigs Γ' xs).map (sg :: ·) := by
  simp only [capSigs, Ctx.capSig]
  cases Γ'.find x with
  | none => rfl
  | some e => cases e <;> cases capSigs Γ' xs <;> rfl

omit hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus in
/-- `chk` only consumes, so the capabilities' signatures are those of any context above. -/
theorem capSigs_gle {Γ' Δ : Ctx} (hg : Ctx.GLe p Γ' Δ) : ∀ cs, capSigs Γ' cs = capSigs Δ cs
  | [] => rfl
  | x :: xs => by rw [capSigs_cons_eq, capSigs_cons_eq, Ctx.GLe.capSig x hg, capSigs_gle hg xs]

omit hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus in
/-- Capabilities a context resolves are capabilities of the environment realizing it. -/
theorem capSigs_lookup {σ : Store} {Γ' : Ctx} {env' : Env} (hr : Real p C σ Γ' env') :
    ∀ {cs : List String} {sigs : List Sig}, capSigs Γ' cs = some sigs →
      ∀ c ∈ cs, ∃ i, lookup env' c = some (.cap i)
  | [], _, _, _, hc => absurd hc List.not_mem_nil
  | x :: xs, _, h, c, hc => by
    rw [capSigs_cons_eq] at h
    cases hx : Ctx.capSig Γ' x with
    | none => simp [hx] at h
    | some sg =>
      cases hxs : capSigs Γ' xs with
      | none => simp [hx, hxs] at h
      | some ss =>
        rcases List.mem_cons.mp hc with rfl | hc
        · obtain ⟨i, hi, -⟩ := real_capSig hr hx; exact ⟨i, hi⟩
        · exact capSigs_lookup hr hxs c hc

omit hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus in
/-- The operands' abort points come first in a `with`'s: `chkWithTail` after operands `aarr` is the
one after none, with `aarr` prepended. -/
theorem chkWithTail_arr {c : String} {h : HandlerDecl} {caps : List String} {ce : HCert}
    {aarr : List Arr} {Γ0 : Ctx} {body : Expr} :
    chkWithTail p C c h caps ce aarr Γ0 body =
      (chkWithTail p C c h caps ce [] Γ0 body).map fun ow => ⟨ow.ty, ow.ctx, aarr ++ ow.arr, ow.os⟩ := by
  simp only [chkWithTail]
  repeat' split
  all_goals first | rfl | simp_all [List.append_assoc]

/-- `with`: its operands at the handler's field types, in an `args` frame (`eval_args_then`),
then the install (`wp_install` through `wp_thenDo`), which goes on with the rest of `chk`'s
`with` arm (`WithK`). -/
theorem eval_with {ln : Nat} {c hn : String} {caps : List String} {as : List Expr} {body : Expr}
    (hchk : chk p C Γ (.with_ ln c hn caps as body) = some o)
    (hcode : CodeOK p C (s.store g) Γ env s.k (.with_ ln c hn caps as body))
    (hcc : Ctx.Bnd Γ) (hph : ∀ f, s.k.head? = some f → ¬ PendRef f) :
    WP (eval (.with_ ln c hn caps as body) env) { s with line := l } (Post p C) := by
  obtain ⟨hwb, hws, hwA⟩ := codeOK_w4 hcode
    (fun _ => ⟨by simp [W4.tailInW4m], fun _ => by simp [W4.finTailM]⟩)
  simp only [W4.exprInW4m, Bool.and_eq_true] at hwb
  simp only [W4.argsIn, Bool.and_eq_true] at hwA
  have hwa : W4.exprsInW4m (matchOk p) as = true ∧ SelfOK p Γ (W4.finsInM (matchOk p) · as) ∧
      W4.argsIns (W4.sigOf p) as = true :=
    ⟨hwb.1, hws.mono fun _ h' => by simp only [W4.finInM, Bool.and_eq_true] at h'; exact h'.1.2,
      hwA.1⟩
  rw [chk_with_eq] at hchk
  split at hchk
  rotate_left; · contradiction
  rename_i h sigs hfh hcs
  split at hchk
  · contradiction
  rename_i ce hfc
  split at hchk
  rotate_left; · contradiction
  rename_i hcl
  split at hchk
  · contradiction
  rename_i Γ0 aarr adead aos hargs
  have hhn : h.name = hn := findHandler_name hfh
  subst hhn
  have hfh' : findHandler ({ s with line := l } : State).prog h.name = some h := by
    rw [show ({ s with line := l } : State).prog = p from hwf.prog]; exact hfh
  have hΓ0 : Ctx.GLe p Γ0 Γ := chkArgs_gle as hargs
  simp only [eval]
  rw [wp_bind, wp_get]
  simp only [hfh']
  split
  · rw [wp_bind]; exact wp_ill _
  rw [capArgsR_eq (capSigs_lookup hreal.real hcs), wp_bind]
  refine wp_capArgs caps fun ids hlen hids => ?_
  have hth : ThenTy p C (s.store g) (.with_ h c ids body) (h.fields.map (·.ty)) .unit := ⟨hfh, rfl⟩
  have hok : W4.argsOkTs (h.fields.map (·.ty)) as = true :=
    argsOkTs_noRef _ (thenTy_noRef_ne hwf.frag hth (fun _ _ h => by cases h) fun _ _ h => by cases h)
  have htc : ∀ x ∈ thenCaps (.with_ h c ids body), x ∈ envCaps env := fun x hx => by
    simp only [thenCaps] at hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hjc : j < caps.length := by omega
    exact lookup_cap_mem (hids j caps[j] ids[j] (List.getElem?_eq_getElem hjc)
      (List.getElem?_eq_getElem hj))
  split at hchk
  · cases hchk
    exact eval_args_then (hph := hph) hwf hmo hreal henv hw hnI hfb hkty habok hcap hsus hth htc trivial hwa
      hok hcc hargs (fun _ h => h) fun hd => by simp_all
  · rename_i hnd
    rw [chkWithTail_arr] at hchk
    obtain ⟨ow, how, rfl⟩ := Option.map_eq_some_iff.mp hchk
    have hsub : ∀ r ∈ ow.arr, r ∈ aarr ++ ow.arr := fun r hr => List.mem_append_right _ hr
    refine eval_args_then (hph := hph) hwf hmo hreal henv hw hnI hfb hkty habok hcap hsus hth htc trivial hwa
      hok hcc hargs (fun r h => List.mem_append_left _ h) fun _ => ?_
    exact ⟨caps, sigs, ce, ow, hlen, hids, (capSigs_gle hΓ0 caps).trans hcs, hfc, hcl, hwb.2,
      (hws.gle hΓ0).mono fun _ h' => by
        simp only [W4.finInM, Bool.and_eq_true] at h' ⊢; exact ⟨h'.1.1, h'.2⟩,
      hwA.2,
      how,
      fun h => Out.ab_of_sub (o' := ⟨ow.ty, ow.ctx, aarr ++ ow.arr, ow.os⟩) hsub h,
      abOKw_gle hΓ0 (abOKw_sub hsub habok), fun hn => ⟨rfl, hle hn, List.Subset.refl _⟩⟩

omit hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus in
theorem callArrs_mem {caps : List String} {bs : List Sig} {Γ' : Ctx} {c : String} {b sg : Sig}
    (hc : (c, b) ∈ caps.zip bs) (hf : Ctx.capSig Γ' c = some sg) (hab : sg.abOn b = true) :
    (⟨c, Γ', .never, sg.abOps b⟩ : Arr) ∈ callArrs caps bs Γ' := by
  unfold callArrs
  refine List.mem_filterMap.mpr ⟨(c, b), hc, ?_⟩
  unfold Ctx.capSig at hf
  split at hf
  · rename_i s hs; cases hf; simp [hs, hab]
  · rename_i ie hs; cases hf; simp [hs, hab]
  · contradiction

omit hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus in
/-- An abort a callee's bound allows and the supplied capability can do is on an op the bound
lists at an aborting kind and the caller's signature serves at one (R-Call, decision 341). -/
theorem abOn_of_canAb {σ : Store} {s b : Sig} {O : List String} {i : Nat} (hc : CanAb σ b O i)
    (hsat : s.sat b = true) (hs : Serves p C σ s i) : s.abOn b = true := by
  obtain ⟨op, kb, h1, h2, h3, -⟩ := hc
  simp only [Sig.sat, Bool.and_eq_true, List.all_eq_true] at hsat
  have := hsat.2 _ (lookup_mem h1)
  simp only at this
  cases hs' : s.kinds.lookup op with
  | none => simp [hs'] at this
  | some ks =>
    unfold Sig.abOn
    exact List.any_eq_true.mpr ⟨(op, kb), lookup_mem h1, by
      simp [h2, hs', kindAb_of_serves hs hs' h3]⟩

omit hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus in
/-- The op of such an abort is among those the call's abort point is by (`Sig.abOps`). -/
theorem mem_abOps_of_canAb {σ : Store} {s b : Sig} {o : String} {i : Nat} (hc : CanAb σ b [o] i)
    (hsat : s.sat b = true) (hs : Serves p C σ s i) : o ∈ s.abOps b := by
  obtain ⟨op, kb, h1, h2, h3, h4⟩ := hc
  rw [List.mem_singleton] at h4; subst h4
  simp only [Sig.sat, Bool.and_eq_true, List.all_eq_true] at hsat
  have := hsat.2 _ (lookup_mem h1)
  simp only at this
  cases hs' : s.kinds.lookup op with
  | none => simp [hs'] at this
  | some ks =>
    unfold Sig.abOps
    exact List.mem_map.mpr ⟨(op, kb), List.mem_filter.mpr ⟨lookup_mem h1, by
      simp [h2, hs', kindAb_of_serves hs hs' h3]⟩, rfl⟩

theorem eval_call {ln : Nat} {f : String} {ts : List (Ty × Nat)} {caps : List String} {es : List Expr}
    (hchk : chk p C Γ (.call ln f ts caps es) = some o)
    (hcode : CodeOK p C (s.store g) Γ env s.k (.call ln f ts caps es))
    (hcc : Ctx.Bnd Γ) (hph : ∀ f, s.k.head? = some f → ¬ PendRef f) :
    WP (eval (.call ln f ts caps es) env) { s with line := l } (Post p C) := by
  have hcin := codeOK_w4 hcode (fun _ => ⟨by simp [W4.tailInW4m], fun _ => by simp [W4.finTailM]⟩)
  have hcA : W4.argsOkTs ((W4.sigOf p).fn f) es = true ∧ W4.argsIns (W4.sigOf p) es = true := by
    simpa only [W4.argsIn, Bool.and_eq_true] using hcin.2.2
  have hes : W4.exprsInW4m (matchOk p) es = true ∧ SelfOK p Γ (W4.finsInM (matchOk p) · es) ∧
      W4.argsIns (W4.sigOf p) es = true :=
    ⟨by simpa only [W4.exprInW4m] using hcin.1,
      hcin.2.1.mono fun _ h => by simpa only [W4.finInM] using h, hcA.2⟩
  simp only [chk] at hchk
  split at hchk
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  rename_i fd hfn hnl hnh hnr
  split at hchk
  · rename_i hcaps
    obtain ⟨hclen, hcall, hcallN⟩ := hcaps
    split at hchk
    · contradiction
    rename_i Γ' arr dead aos hargs
    have hmem : fd ∈ p.fns := by unfold findFn at hfn; exact List.mem_of_find?_eq_some hfn
    have hslen := (fnOk_spec ((check₂_spec hwf.checked).1 fd hmem)).1
    simp only [eval]
    split
    · rename_i c hc
      exact absurd hc (real_find_not_loc hreal.real (fun t o h => hnl t o h) (fun t h => hnh t h)
        (fun r h => hnr r h) c)
    rw [wp_bind, wp_get]
    have hfn' : findFn ({ s with line := l } : State).prog f = some fd := by
      rw [show ({ s with line := l } : State).prog = p from hwf.prog]; exact hfn
    simp only [hfn']
    -- every capability argument is one the caller holds, so none names a region capability
    have hall : ∀ c ∈ caps, ∃ i, lookup env c = some (.cap i) := fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      have hjb : j < (fnSigs p C fd).length := by omega
      have hz : (caps[j], (fnSigs p C fd)[j]) ∈ caps.zip (fnSigs p C fd) :=
        List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr
          ⟨List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjb⟩)
      obtain ⟨sg, hfind, -⟩ := capArgSat_spec (List.all_eq_true.mp hcall _ hz)
      obtain ⟨i, hi, -⟩ := real_capSig hreal.real hfind
      exact ⟨i, hi⟩
    rw [capArgsR_eq hall, wp_bind]
    refine wp_capArgs caps fun ids hlen hids => ?_
    -- each capability argument is one the caller holds, at a signature satisfying its bound
    have hcj : ∀ (j : Nat) (b : Sig) (i : Nat), (fnSigs p C fd)[j]? = some b → ids[j]? = some i →
        ∃ c sg, Ctx.capSig Γ c = some sg ∧ sg.sat b = true ∧ lookup env c = some (.cap i) := by
      intro j b i hb hi
      obtain ⟨c, hc⟩ : ∃ c, caps[j]? = some c := by
        have := (List.getElem?_eq_some_iff.mp hi).1
        exact ⟨caps[j], List.getElem?_eq_getElem (by omega)⟩
      have hz : (c, b) ∈ caps.zip (fnSigs p C fd) :=
        List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hc, hb⟩)
      obtain ⟨sg, hfind, hsat⟩ := capArgSat_spec (List.all_eq_true.mp hcall _ hz)
      exact ⟨c, sg, hfind, hsat, hids j c i hc hi⟩
    have hth : ThenTy p C (s.store g) (.fn fd ids) (fd.params.map (·.ty)) fd.ret := by
      refine ⟨hmem, rfl, rfl, by omega, hslen, fun j b i hb hi => ?_⟩
      obtain ⟨c, sg, hfind, hsat, hli⟩ := hcj j b i hb hi
      obtain ⟨i', hl', hserv⟩ := real_capSig hreal.real hfind
      rw [lookup_cap_inj hli hl']
      exact serves_sat hserv hsat
    -- the operands after a borrow one are atomic, at the callee's parameter types (5c-res-b)
    have hok : W4.argsOkTs (fd.params.map (·.ty)) es = true := by
      have hsig : (W4.sigOf p).fn f = fd.params.map (·.ty) := by simp [W4.sigOf, hfn]
      rw [← hsig]; exact hcA.1
    have hts : ThenSus p C (s.store g) s.k (.fn fd ids) := fun j b i hb hi => by
      obtain ⟨c, sg, hfind, hsat, hli⟩ := hcj j b i hb hi
      obtain ⟨h1, h2⟩ := hsus c i sg hli hfind
      exact ⟨inBodyS_sat h1 hsat, h2⟩
    have htc : ∀ x ∈ thenCaps (.fn fd ids), x ∈ envCaps env := fun x hx => by
      simp only [thenCaps] at hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have hjc : j < caps.length := by omega
      exact lookup_cap_mem (hids j caps[j] ids[j] (List.getElem?_eq_getElem hjc)
        (List.getElem?_eq_getElem hj))
    split at hchk
    · cases hchk
      exact eval_args_then (hph := hph) hwf hmo hreal henv hw hnI hfb hkty habok hcap hsus hth htc hts hes hok
        hcc hargs (fun _ h => h) fun hd => by simp_all
    split at hchk
    · contradiction
    rename_i Γk hk
    -- the call's entry only kills borrows (R-Loan)
    have hΓk : Ctx.Le p Γ' Γk := le_callUse hk
    have hgk : Ctx.GLe p Γk Γ := (Ctx.GLe.callUse hk).trans (chkArgs_gle es hargs)
    -- each capability argument is bound at a level of the caller's context
    have hlv : ∀ m (hm : m < ids.length), ∃ lv, Γ'.lvl caps[m] = some lv ∧
        envAt env lv = some (.cap ids[m]) := by
      intro m hm
      have hmc : m < caps.length := by omega
      have hmb : m < (fnSigs p C fd).length := by omega
      have hz : (caps[m], (fnSigs p C fd)[m]) ∈ caps.zip (fnSigs p C fd) :=
        List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr
          ⟨List.getElem?_eq_getElem hmc, List.getElem?_eq_getElem hmb⟩)
      obtain ⟨sg, hfind, -⟩ := capArgSat_spec (List.all_eq_true.mp hcall _ hz)
      obtain ⟨e, hfe⟩ : ∃ e, Γ.find caps[m] = some e := by
        unfold Ctx.capSig at hfind
        cases hfc : Γ.find caps[m] with
        | none => simp [hfc] at hfind
        | some e => exact ⟨e, rfl⟩
      obtain ⟨lv, h1, -, h3⟩ := real_lvl_cap hreal.real hfe
        (hids m caps[m] ids[m] (List.getElem?_eq_getElem hmc) (List.getElem?_eq_getElem hm))
      exact ⟨lv, by rw [Ctx.lvl_of_names (Ctx.GLe.names (chkArgs_gle es hargs)), h1], h3⟩
    -- the use killed every borrow of the state of what the capability arguments enter
    have hkill : ThenKill p C Γk env (.fn fd ids) := by
      refine ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
        obtain ⟨lv, h1, h3⟩ := hlv m hm
        refine ⟨lv, h3, KillAt.sub (killAt_use (use_of_callUse hk)) fun y hy => ?_⟩
        rw [List.mem_singleton] at hy; subst hy
        exact List.mem_filterMap.mpr ⟨caps[m], List.getElem_mem (by omega), h1⟩
      have hkeys : ∀ n, Γk.keyAt n = Γ'.keyAt n :=
        Ctx.Pw.keyAt (Ctx.Pw.of_le hΓk) (fun _ _ h => Entry.Le.key h)
      obtain ⟨hmo', hlo'⟩ := callUse_checks hk
      refine ⟨caps.filterMap Γ'.lvl, fun a c hc => ?_, ?_, fun ab hab => ?_,
        finOwned_use (use_of_callUse hk) hΓk⟩
      · have ha : a < ids.length := (List.getElem?_eq_some_iff.mp hc).1
        obtain ⟨lv, h1, h3⟩ := hlv a ha
        rw [List.getElem?_eq_getElem ha] at hc; cases hc
        refine ⟨lv, ?_, h3⟩
        rw [filterMap_getElem?_all (fun y hy => ?_) a, List.getElem?_eq_getElem (by omega)]
        · simpa using h1
        · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hy
          obtain ⟨lv', h1', -⟩ := hlv m (by omega)
          simp [h1']
      · rw [Ctx.modesOk_of_keys hkeys]; exact hmo'
      · rw [Ctx.loanBad_of_keys hkeys]; exact hlo' ab hab
    split at hchk
    rotate_left
    · contradiction
    rename_i hfree
    cases hchk
    refine eval_args_then (hph := hph) hwf hmo hreal henv hw hnI hfb hkty habok hcap hsus hth htc hts hes hok
      hcc
      hargs (fun r h => List.mem_append_left _ h)
      fun _ => ThenK.of_tgt hle (fun _ _ _ _ h => nomatch h) hΓk hkill (fun t' ht' => ?_)
        (fun _ => ⟨rfl, Ctx.Le.refl _⟩) (fun _ => tyOs_sub_append _ _ _) (fun _ hr a c ha hc => by
          -- the result holds the states of what each capability it may borrow enters
          -- (`callBorrows`, 5c-res-c)
          have ham : a < ids.length := (List.getElem?_eq_some_iff.mp hc).1
          obtain ⟨lv, h1, h3⟩ := hlv a ham
          rw [List.getElem?_eq_getElem ham] at hc; cases hc
          refine ⟨lv, h3, fun x hx => ?_⟩
          have hlk : Γk.lvl caps[a] = some lv := by
            rw [Ctx.lvl_of_names (Ctx.GLe.names hgk),
              ← Ctx.lvl_of_names (Ctx.GLe.names (chkArgs_gle es hargs))]
            exact h1
          have hmem : Node.state x ∈ callBorrows C fd.name caps Γk := by
            simp only [callBorrows, List.mem_flatMap]
            refine ⟨a, ha, ?_⟩
            rw [List.getElem?_eq_getElem (by omega : a < caps.length)]
            simp only [Option.bind_some, hlk, List.mem_map]
            exact ⟨x, hx, rfl⟩
          simp only [tyOs, ite_eq_left hr]
          exact List.mem_append_right _ hmem)
    -- the callee aborts through argument `j` only if the caller's signature for it can (R-Call)
    obtain ⟨j, b, c, o, hjb, hjc, hcb, htg⟩ := ht'
    have hj : j < caps.length := by
      have := (List.getElem?_eq_some_iff.mp hjc).1; omega
    have hz : (caps[j], b) ∈ caps.zip (fnCalls p C fd) :=
      List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem hj, hjb⟩)
    obtain ⟨sg, hfind, hsat⟩ := capArgSat_spec (List.all_eq_true.mp hcallN _ hz)
    obtain ⟨i', hl', hserv⟩ := real_capSig hreal.real hfind
    have hlc := hids j caps[j] c (List.getElem?_eq_getElem hj) hjc
    rw [lookup_cap_inj hlc hl'] at hcb htg
    have hcs := canAb_sat hcb hsat hserv
    have hmo := mem_abOps_of_canAb hcb hsat hserv
    have hsub : ∀ x ∈ [o], x ∈ sg.abOps b := fun x hx => by
      rw [List.mem_singleton] at hx; subst hx; exact hmo
    have hm := callArrs_mem hz
      ((Ctx.GLe.capSig _ hgk).trans hfind) (abOn_of_canAb hcb hsat hserv)
    have hr : (⟨caps[j], Γk, .never, sg.abOps b⟩ : Arr) ∈ arr ++ callArrs caps (fnCalls p C fd) Γk :=
      List.mem_append_right _ hm
    have hf := List.all_eq_true.mp hfree _ hm
    exact (habok.2 _ hr).2 Γk hgk (Ctx.Le.refl _) hf t'
      (.inl ⟨i', sg, hl', hfind, hcs.sub hsub, htg.sub fun x hx _ => hsub x hx⟩)
  · contradiction

theorem eval_variant {ln : Nat} {v : String} {bare : Bool} {es : List Expr}
    (hchk : chk p C Γ (.variant ln v bare es) = some o)
    (hcode : CodeOK p C (s.store g) Γ env s.k (.variant ln v bare es))
    (hcc : Ctx.Bnd Γ) (hph : ∀ f, s.k.head? = some f → ¬ PendRef f) :
    WP (eval (.variant ln v bare es) env) { s with line := l } (Post p C) := by
  have hes : W4.exprsInW4m (matchOk p) es = true ∧ SelfOK p Γ (W4.finsInM (matchOk p) · es) ∧
      W4.argsIns (W4.sigOf p) es = true := by
    have := codeOK_w4 hcode (fun _ => ⟨by simp [W4.tailInW4m], fun _ => by simp [W4.finTailM]⟩)
    exact ⟨by simpa only [W4.exprInW4m] using this.1,
      this.2.1.mono fun _ h => by simpa only [W4.finInM] using h,
      by simpa only [W4.argsIn] using this.2.2⟩
  simp only [chk] at hchk
  split at hchk
  · contradiction
  rename_i en vd hvd
  split at hchk
  · contradiction
  split at hchk
  · contradiction
  rename_i Γ' arr dead hargs
  cases hchk
  have hfv : findVariant ({ s with line := l } : State).prog v = some (en, vd) := by
    rw [show ({ s with line := l } : State).prog = p from hwf.prog]; exact hvd
  simp only [eval]
  rw [wp_bind, wp_get]
  simp only [hfv]
  split
  · rw [wp_bind]; exact wp_ill _
  split
  · rw [wp_bind]; exact wp_ill _
  have hth : ThenTy p C (s.store g) (.variant en.name v) vd.payload (.enum en.name) :=
    ⟨en, vd, hvd, rfl, rfl, rfl⟩
  have hok := argsOkTs_noRef es
    (thenTy_noRef_ne hwf.frag hth (fun _ _ h => by cases h) fun _ _ h => by cases h)
  refine eval_args_then (hph := hph) hwf hmo hreal henv hw hnI hfb hkty habok hcap hsus hth
    (fun x hx => by simp [thenCaps] at hx) trivial hes hok hcc hargs (fun _ h => h) fun hd =>
      ThenK.of_tgt hle (fun _ _ _ _ h => nomatch h) (Ctx.Le.refl _) trivial
        (fun t' ht' => by simp [ThenTgt] at ht')
        (fun _ => ⟨by simp [hd], Ctx.Le.refl _⟩) (fun _ => by simp [tyOs, isRefTy]) (fun _ => trivial)

theorem eval_perform {ln : Nat} {c op : String} {es : List Expr}
    (hchk : chk p C Γ (.perform ln c op es) = some o)
    (hcode : CodeOK p C (s.store g) Γ env s.k (.perform ln c op es))
    (hcc : Ctx.Bnd Γ) (hph : ∀ f, s.k.head? = some f → ¬ PendRef f) :
    WP (eval (.perform ln c op es) env) { s with line := l } (Post p C) := by
  have hes : W4.exprsInW4m (matchOk p) es = true ∧ SelfOK p Γ (W4.finsInM (matchOk p) · es) ∧
      W4.argsIns (W4.sigOf p) es = true ∧
      ((W4.sigOf p).op op).all (W4.argsOkTs · es) = true := by
    have := codeOK_w4 hcode (fun _ => ⟨by simp [W4.tailInW4m], fun _ => by simp [W4.finTailM]⟩)
    have hA := this.2.2
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    exact ⟨by simpa only [W4.exprInW4m] using this.1,
      this.2.1.mono fun _ h => by simpa only [W4.finInM] using h, hA.2, hA.1⟩
  have hops := hes.2.2.2
  replace hes : W4.exprsInW4m (matchOk p) es = true ∧ SelfOK p Γ (W4.finsInM (matchOk p) · es) ∧
      W4.argsIns (W4.sigOf p) es = true := ⟨hes.1, hes.2.1, hes.2.2.1⟩
  simp only [chk] at hchk
  split at hchk
  · rename_i sg hfind
    split at hchk
    · rename_i k od hk hod
      split at hchk
      · contradiction
      rename_i Γ' arr dead aos hargs
      obtain ⟨i, hl, hserv⟩ := real_find_cap hreal.real hfind
      have hfind' : Ctx.capSig Γ c = some sg := by simp [Ctx.capSig, hfind]
      simp only [eval]
      rw [wp_bind]
      refine wp_cap hl ?_
      have hth : ThenTy p C (s.store g) (.perform i op) (od.params.map (·.ty)) (opTy k od) :=
        ⟨sg, k, od, hserv, hk, hod, rfl, rfl⟩
      have hok := argsOkTs_of_findOp hod hops
      have htc : ∀ x ∈ thenCaps (.perform i op), x ∈ envCaps env := fun x hx => by
        simp only [thenCaps, List.mem_singleton] at hx; subst hx; exact lookup_cap_mem hl
      -- a suspending op finds its delimiter below: the capability's signature lists it
      have hts : ThenSus p C (s.store g) s.k (.perform i op) := by
        obtain ⟨h1, h2⟩ := hsus c i sg hl hfind'
        cases h1 with
        | mk _ hd => exact ⟨hd op k hk, h2⟩
      -- the perform enters only the capability, which is no instance entry: it kills nothing
      have hkl : ThenKill p C Γ' env (.perform i op) := by
        obtain ⟨lv, -, he, hev⟩ := real_lvl_cap hreal.real hfind hl
        exact ⟨lv, hev, killAt_cap ((chkArgs_gle es hargs).ent_cap he),
          finOwned_cap ((chkArgs_gle es hargs).ent_cap he)⟩
      -- the capability is no instance entry: the perform borrows nothing of handler state
      have hres : ∀ os', ThenRes C Γ' env (opTy k od) os' (.perform i op) := fun os' => by
        obtain ⟨lv, -, he, hev⟩ := real_lvl_cap hreal.real hfind hl
        exact ⟨lv, hev, fun ie' he' => by rw [(chkArgs_gle es hargs).ent_cap he] at he'; cases he'⟩
      split at hchk
      · -- an operand does not complete; the op is never performed
        cases hchk
        exact eval_args_then (hph := hph) hwf hmo hreal henv hw hnI hfb hkty habok hcap hsus hth htc hts hes
          hok hcc hargs (fun _ h => h) fun hd => by simp_all
      split at hchk
      · rename_i hnd hab
        split at hchk
        · rename_i hfree
          cases hchk
          refine eval_args_then (hph := hph) hwf hmo hreal henv hw hnI hfb hkty habok hcap hsus hth htc hts hes
            hok hcc hargs (fun r h => List.mem_append_left _ h)
            fun _ => ThenK.of_tgt hle (fun _ _ _ _ h => nomatch h) (Ctx.Le.refl _) hkl
              (fun t' ht' => ?_)
              (fun _ => ⟨rfl, Ctx.Le.refl _⟩) (fun _ => List.Subset.refl _) (fun _ => hres _)
          exact (habok.2 _ (List.mem_append_right _ (List.mem_singleton_self _))).2 Γ'
            (chkArgs_gle es hargs) (Ctx.Le.refl _) hfree t'
            (.inl ⟨i, sg, hl, hfind', ⟨op, k, hk, hab, ht'.1, List.mem_singleton_self _⟩, ht'.2⟩)
        · contradiction
      · rename_i hnd hab
        cases hchk
        exact eval_args_then (hph := hph) hwf hmo hreal henv hw hnI hfb hkty habok hcap hsus hth htc hts hes
          hok hcc hargs (fun _ h => h) fun _ => ThenK.of_tgt hle (fun _ _ _ _ h => nomatch h)
            (Ctx.Le.refl _) hkl
            (fun _ ht' => absurd (kindAb_of_serves hserv hk ht'.1) hab)
            (fun _ => ⟨rfl, Ctx.Le.refl _⟩) (fun _ => List.Subset.refl _) (fun _ => hres _)
    · contradiction
  · -- a capability instance (W₄): the perform enters it, which only kills borrows (R-Loan)
    rename_i ie hfind
    split at hchk
    · rename_i k od lv hk hod hlv
      split at hchk
      · contradiction
      rename_i Γ' arr dead aos hargs
      obtain ⟨i, hl, hserv⟩ := real_find_inst hreal.real hfind
      have hfind' : Ctx.capSig Γ c = some ie.sig := by simp [Ctx.capSig, hfind]
      simp only [eval]
      rw [wp_bind]
      refine wp_cap hl ?_
      have hth : ThenTy p C (s.store g) (.perform i op) (od.params.map (·.ty)) (opTy k od) :=
        ⟨ie.sig, k, od, hserv, hk, hod, rfl, rfl⟩
      have hok := argsOkTs_of_findOp hod hops
      have htc : ∀ x ∈ thenCaps (.perform i op), x ∈ envCaps env := fun x hx => by
        simp only [thenCaps, List.mem_singleton] at hx; subst hx; exact lookup_cap_mem hl
      have hts : ThenSus p C (s.store g) s.k (.perform i op) := by
        obtain ⟨h1, h2⟩ := hsus c i ie.sig hl hfind'
        cases h1 with
        | mk _ hd => exact ⟨hd op k hk, h2⟩
      split at hchk
      · cases hchk
        exact eval_args_then (hph := hph) hwf hmo hreal henv hw hnI hfb hkty habok hcap hsus hth htc hts hes
          hok hcc hargs (fun _ h => h) fun hd => by simp_all
      rename_i hnd
      split at hchk
      · contradiction
      rename_i Γk hu
      have hΓk : Ctx.Le p Γ' Γk := Ctx.Le.use hu
      -- the perform's use killed the borrows of the state of what the instance enters
      have hkl : ThenKill p C Γk env (.perform i op) := by
        obtain ⟨lv', h1, -, hev⟩ := real_lvl_cap hreal.real hfind hl
        rw [hlv] at h1; cases h1
        exact ⟨lv, hev, killAt_use hu, finOwned_use hu hΓk⟩
      -- what the result borrows of the instance's state: its `opOrigins`, held by the result
      have hres : ThenRes C Γk env (opTy k od)
          (tyOs (opTy k od) (Γk.reach aos ++ opOrigins Γk ie lv op k)) (.perform i op) := by
        obtain ⟨lv', h1, he0, hev⟩ := real_lvl_cap hreal.real hfind hl
        rw [hlv] at h1; cases h1
        refine ⟨lv, hev, fun ie' he' => ?_⟩
        rw [((Ctx.GLe.use hu).trans (chkArgs_gle es hargs)).ent_inst he0] at he'
        cases he'
        exact ⟨k, hk, tyOs_sub_append_right _ _ _⟩
      split at hchk
      · rename_i hab
        split at hchk
        · rename_i hfree
          cases hchk
          refine eval_args_then (hph := hph) hwf hmo hreal henv hw hnI hfb hkty habok hcap hsus hth htc hts
            hes hok hcc hargs (fun r h => List.mem_append_left _ h)
            fun _ => ThenK.of_tgt hle (fun _ _ _ _ h => nomatch h) hΓk hkl (fun t' ht' => ?_)
              (fun _ => ⟨rfl, Ctx.Le.refl _⟩) (fun _ => tyOs_sub_append _ _ _) (fun _ => hres)
          exact (habok.2 _ (List.mem_append_right _ (List.mem_singleton_self _))).2 Γk
            ((Ctx.GLe.use hu).trans (chkArgs_gle es hargs)) (Ctx.Le.refl _) hfree t'
            (.inl ⟨i, ie.sig, hl, hfind', ⟨op, k, hk, hab, ht'.1, List.mem_singleton_self _⟩, ht'.2⟩)
        · contradiction
      · rename_i hab
        cases hchk
        exact eval_args_then (hph := hph) hwf hmo hreal henv hw hnI hfb hkty habok hcap hsus hth htc hts hes
          hok hcc hargs (fun _ h => h) fun _ => ThenK.of_tgt hle (fun _ _ _ _ h => nomatch h)
            hΓk hkl
            (fun _ ht' => absurd (kindAb_of_serves hserv hk ht'.1) hab)
            (fun _ => ⟨rfl, Ctx.Le.refl _⟩) (fun _ => tyOs_sub_append _ _ _) (fun _ => hres)
    · contradiction
  · contradiction

omit hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus in
/-- Holding locals binds the same `finally` `self`s. -/
theorem SelfOK.hold {Γ : Ctx} {b : Bool → Bool} (H : List String) (h : SelfOK p Γ b) :
    SelfOK p (Γ.hold H) b := fun y hn fs hm hsh => by
  obtain ⟨⟨y', e⟩, hm', he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  have : e = .selfS hn (some fs) := by
    split at he
    · cases e with
      | loc t o => cases o <;> simp [Entry.hold] at he
      | ref r => simp [Entry.hold] at he
      | selfS _ _ => simpa [Entry.hold] using he
      | _ => simp [Entry.hold] at he
    · exact he
  subst this
  exact h _ hn fs hm' hsh

/-- `x on_abort { g }`: `x` runs with the locals the guard names held, above a `guard` frame whose
abort path runs `g` on the abort's own context with those locals owned again (W-GuardMoved,
R-OnAbort, decision 333) and then goes on with what the guard leaves. -/
theorem eval_onAbort {ln : Nat} {x gd : Expr} (hchk : chk p C Γ (.onAbort ln x gd) = some o)
    (hcode : CodeOK p C (s.store g) Γ env s.k (.onAbort ln x gd)) (hcc : Ctx.Bnd Γ)
    (hph : ∀ f, s.k.head? = some f → ¬ PendRef f) :
    WP (eval (.onAbort ln x gd) env) { s with line := l } (Post p C) := by
  obtain ⟨hw2, hws, hwA⟩ := codeOK_w4 hcode
    (fun _ => ⟨by simp [W4.tailInW4m], fun _ => by simp [W4.finTailM]⟩)
  simp only [W4.exprInW4m, Bool.and_eq_true] at hw2
  simp only [W4.argsIn, Bool.and_eq_true] at hwA
  have hsx : SelfOK p Γ (W4.finInM (matchOk p) · x) :=
    hws.mono fun _ h => by simp only [W4.finInM, Bool.and_eq_true] at h; exact h.1
  have hsg : SelfOK p Γ (W4.finInM (matchOk p) · gd) :=
    hws.mono fun _ h => by simp only [W4.finInM, Bool.and_eq_true] at h; exact h.2
  -- the guarded code holds the locals the guard names (`fv gd`, decision 3537)
  simp only [chk] at hchk
  split at hchk
  · contradiction
  split at hchk
  · contradiction
  split at hchk
  · contradiction
  split at hchk
  · contradiction
  split at hchk
  · contradiction
  rename_i ox hox
  split at hchk
  · contradiction
  rename_i arr harr
  cases hchk
  simp only at hle hkty habok
  simp only [eval]
  rw [wp_bind]; refine wp_push _ ?_
  rw [wp_pure]
  refine post_eval (g := g) hwf hmo rfl rfl rfl rfl rfl rfl rfl (by simp [frameInst])
    (fun _ _ _ h => nomatch h) (by simp [frameCaps]) hcap
    ⟨Γ.hold (fv gd), ox.ctx, ox, w, n, realW_hold _ hreal, henv, hw, hnI,
      ⟨(FinAll.hold_iff _).mpr hfb.1, FinFrame.cons _ ((FinAll.hold_iff _).mpr hfb.2)⟩, hox,
      fun _ => Ctx.Le.refl _,
      by rw [KTy]; exact ⟨Γ, Γk, _, hkty, hle⟩,
      ⟨habok.1, fun r hr => ?_⟩,
      .inl ⟨hw2.1, hsx.hold _, hwA.1⟩,
      susOK_push (X := [.guard _ _]) (freshWB_of (by simp))
        (susOK_of hsus fun y i sg hl hf => ⟨hl, by rw [← Ctx.capSig_hold]; exact hf⟩),
      hcc.hold _⟩ hph
  -- the guard ran on this record, with its locals owned again (`guardArrs`); a `!` guard ended an
  -- abort through a capability, which arrives nowhere (decision 800)
  obtain ⟨og, hog, hab, hty, hfree, hmem⟩ := guardArrs_ok harr r hr
  have hgA : Ctx.GLe p (Ctx.restore r.ctx Γ) Γ := Ctx.GLe.restore _ ((chk_gle' x hox).2 r hr)
  have hgle : Ctx.GLe p (Ctx.restore r.ctx Γ).prune Γ := (Ctx.GLe.prune _).trans hgA
  have hvo : ValOK p C (s.store g) env r := by
    rcases hmem with hmem | ⟨-, hcn⟩
    · exact (habok.2 _ hmem).1
    · intro _ i hi
      cases hf : Γ.find r.cap with
      | none => simp [Ctx.capName, hf] at hcn
      | some e =>
        cases e with
        | cap sg => obtain ⟨j, hj, -⟩ := real_find_cap hreal.real hf; rw [hj] at hi; cases hi
        | inst ie => obtain ⟨j, hj, -⟩ := real_find_inst hreal.real hf; rw [hj] at hi; cases hi
        | _ => simp [Ctx.capName, hf] at hcn
  refine ⟨hvo, fun Γa hg hl hf t ht => ?_⟩
  dsimp only
  rw [UTy]
  refine ⟨rfl, Γ, r.ctx, og, hl, hog, hab, hgle,
    Ctx.Bnd.prune_of hgA (Ctx.HeldLe.restore _ ((chk_held x hox).2 r hr)) hcc,
    ⟨hw2.2, hsg, hwA.2⟩, hsus, fun hn => ⟨hty.resolve_right hn, ?_⟩,
    PinWalk.below hwf.scope rfl (kty_pinWalk hkty)⟩
  rcases hmem with hmem | ⟨hnv, -⟩
  · exact (habok.2 _ hmem).2 og.ctx ((chk_gle gd hog).trans hgle) (Ctx.Le.refl _) (hfree hn) t
      (tgtOf_hold ht)
  · exact absurd hnv hn

end

end KW.Soundness
