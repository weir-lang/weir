module

public import KW.Refine.SimSeqLetSt

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

section
variable {p : Program} {C : W2.Cert} {n : Nat}

theorem seq_dead_ctl {c : Prop} {s3 s3' : St} {N : List String}
    (h : (c ∧ s3' = seqDead s3) ∨ (¬ c ∧ s3' = s3)) (hw : WInv p s3) :
    Ctl p s3 s3' ∧ WInv p s3' ∧ Keep N s3 s3' := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨seq_ctl_dead p _, seq_winv_dead hw, seq_keep_dead N _⟩
  · exact ⟨Ctl.refl p _, hw, Keep.refl N _⟩

theorem seq_dead_stk {c : Prop} {s3 s3' : St} (h : (c ∧ s3' = seqDead s3) ∨ (¬ c ∧ s3' = s3)) :
    StaleK s3 s3' := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact seq_stk_dead _
  · exact StaleK.refl _

/-- `seq_let_rest_ctl` with what the declaration, body and scope end keep of the dead frame node
where the body assigns nothing (decision 1722). -/
theorem seq_let_rest_ctl4 (hCC : CtlC p n) {x : String} {l : Nat} {b : Expr} {ia : Check.Info}
    {t : CTy} {s3 : St} (hb : codeT b = true) (hw3 : WInv p s3) (hgs3 : GSyn s3 b) :
    ∀ s3', (t = .never ∧ s3' = seqDead s3) ∨ (t ≠ .never ∧ s3' = s3) →
      QS (Check.chkChain n (s3'.ctx.block ++ [s3'.ctx.locals.size]) b) (seqDecl s3' x t l ia.origins ia.owner)
        fun bi s7 => s7.ctx.scopes = (seqDecl s3' x t l ia.origins ia.owner).ctx.scopes ∧
          ∀ s8, (bi.ty = .never ∧ s8 = seqDead s7) ∨ (bi.ty ≠ .never ∧ s8 = s7) →
            (s8.flow.dead = false → s8.flow.get s3'.ctx.locals.size = true →
              Check.mustDestroy s8.prog (s8.ctx.locals.getD s3'.ctx.locals.size default).ty = false) →
            Ctl p s3 (seqEnd s8 s3'.ctx.scopes s3'.ctx.locals.size) ∧
              WInv p (seqEnd s8 s3'.ctx.scopes s3'.ctx.locals.size) ∧
              Keep ((W2.fv b).filter (· != x)) s3 (seqEnd s8 s3'.ctx.scopes s3'.ctx.locals.size) ∧
              (asgs b = [] → GuardsQ s3 → StaleK s3 (seqEnd s8 s3'.ctx.scopes s3'.ctx.locals.size)) := by
  intro s3' hs3'
  obtain ⟨hc3, hw3', hk3⟩ := seq_dead_ctl (N := (W2.fv b).filter (· != x)) hs3' hw3
  have hgd : GSyn (seqDecl s3' x t l ia.origins ia.owner) b :=
    hgs3.mv (by rcases hs3' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
  refine qs_mono (hCC b _ _ hb (seqDecl_winv hw3') hgd) fun bi s7 ⟨hc7, hw7, hk7, hst7⟩ =>
    ⟨hc7.scopes, ?_⟩
  intro s8 hs8 _
  have hs8' : s8 = s7 ∨ s8 = seqDead s7 := by
    rcases hs8 with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inr h
    · exact Or.inl h
  exact ⟨hc3.trans (seq_let_ctl hw3' hc7 hs8'), seq_let_winv hw3' hc7 hw7 hs8',
    hk3.trans (seq_let_keep hw3' hc7 hk7 hs8') hc3 hw3,
    fun hab hq => (seq_dead_stk hs3').trans hc3 (seq_let_stk hw3' hc7 (hst7 hab (show GuardsQ s3' from hq.ctl hc3)) hs8')⟩

/-- The frame of the declaration, body and scope end of a `let`. -/
theorem seq_let_rest_ctl (hCC : CtlC p n) {x : String} {l : Nat} {b : Expr} {ia : Check.Info}
    {t : CTy} {s3 : St} (hb : codeT b = true) (hw3 : WInv p s3) (hgs3 : GSyn s3 b) :
    ∀ s3', (t = .never ∧ s3' = seqDead s3) ∨ (t ≠ .never ∧ s3' = s3) →
      QS (Check.chkChain n (s3'.ctx.block ++ [s3'.ctx.locals.size]) b) (seqDecl s3' x t l ia.origins ia.owner)
        fun bi s7 => s7.ctx.scopes = (seqDecl s3' x t l ia.origins ia.owner).ctx.scopes ∧
          ∀ s8, (bi.ty = .never ∧ s8 = seqDead s7) ∨ (bi.ty ≠ .never ∧ s8 = s7) →
            (s8.flow.dead = false → s8.flow.get s3'.ctx.locals.size = true →
              Check.mustDestroy s8.prog (s8.ctx.locals.getD s3'.ctx.locals.size default).ty = false) →
            Ctl p s3 (seqEnd s8 s3'.ctx.scopes s3'.ctx.locals.size) ∧
              WInv p (seqEnd s8 s3'.ctx.scopes s3'.ctx.locals.size) ∧
              Keep ((W2.fv b).filter (· != x)) s3 (seqEnd s8 s3'.ctx.scopes s3'.ctx.locals.size) := by
  intro s3' hs3'
  exact qs_mono (seq_let_rest_ctl4 hCC hb hw3 hgs3 s3' hs3') fun _ _ ⟨hsc, h⟩ =>
    ⟨hsc, fun s8 hs8 hmd => let ⟨hc, hw, hk, _⟩ := h s8 hs8 hmd; ⟨hc, hw, hk⟩⟩

set_option maxHeartbeats 4000000 in
theorem ctlK_let (hCE : CtlE p n) (hCC : CtlC p n) : ∀ (l : Nat) (x : String) (ann : Option Ty)
    (a b : Expr), CtlAt p (Check.chkKind (n + 1)) (.let_ l x ann a b) := by
  intro l x ann a b s hw hwi hgs
  have hm := hwi.mute
  have hprog : Check.usesMut s.prog = false := hwi.prog ▸ hwi.mutFree.prog
  simp only [codeT, Bool.and_eq_true] at hw
  have hfa : ∀ y ∈ W2.fv a, y ∈ W2.fv (.let_ l x ann a b) := fun y hy => by
    simp only [W2.fv, List.mem_append]; exact Or.inl hy
  have hfb : ∀ y ∈ (W2.fv b).filter (· != x), y ∈ W2.fv (.let_ l x ann a b) := fun y hy => by
    simp only [W2.fv, List.mem_append]; exact Or.inr hy
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  simp -zeta only [Check.letAnn_free hprog, Check.brandOwner_free hprog,
    Check.letRegionEnd_free hprog, pure_bind, bind_assoc]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => qs_mono (hCE a s1 (w2T hw.1.2) (h1.winv hwi)
      (hgs.sub h1.guards (by gpart) (by gpart)))
      fun ia s2 ⟨hc2, hw2, hk2, hst2⟩ s3 h3 hm3 _ => ?_)
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  have hk3 : Keep (W2.fv (.let_ l x ann a b)) s s3 :=
    ((h1.keep.trans (hk2.mono hfa) (h1.ctl (p := p)) hwi).trans h3.keep (h1.ctl.trans hc2) hwi)
  have hw3 : WInv p s3 := h3.winv hw2
  have hm3' : s3.mute = 0 := hm3.trans hm
  have hgs3 : GSyn s3 b := hgs.sub hc3.guards (by gpart) (by gpart)
  have hst3 : asgs a = [] → GuardsQ s → StaleK s s3 := fun ha hq =>
    (h1.stk.trans (h1.ctl (p := p)) (hst2 ha (hq.ctl (h1.ctl (p := p))))).trans ((h1.ctl (p := p)).trans hc2) h3.stk
  cases ann with
  | none =>
    dsimp only
    refine seq_qs_ifErr hm3' (by fr_tac) fun _ => ?_
    exact seq_qs_letRest hm3' hw3.mutFree.muts fun s3' hs3' => qs_mono (seq_let_rest_ctl4 hCC hw.2 hw3 hgs3 s3' hs3')
      fun bi s7 ⟨hsc, hk⟩ => ⟨hsc, fun s8 hs8 hmd => by
        obtain ⟨hc, hw', hk', hst'⟩ := hk s8 hs8 hmd
        refine ⟨hc3.trans hc, hw', hk3.trans (hk'.mono hfb) hc3 hwi, fun ha hq => ?_⟩
        have hab : asgs a = [] ∧ asgs b = [] := by simpa [asgs] using ha
        exact (hst3 hab.1 hq).trans hc3 (hst' hab.2 (hq.ctl hc3))⟩
  | some want =>
    dsimp only
    refine seq_qs_ifErr hm3' (by fr_tac) fun _ => ?_
    refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
      (qs_mono (qs_expectTy hm3') fun _ s4 ⟨hs4, _⟩ _ _ => ?_)
    subst hs4
    exact seq_qs_letRest hm3' hw3.mutFree.muts fun s3' hs3' => qs_mono (seq_let_rest_ctl4 hCC hw.2 hw3 hgs3 s3' hs3')
      fun bi s7 ⟨hsc, hk⟩ => ⟨hsc, fun s8 hs8 hmd => by
        obtain ⟨hc, hw', hk', hst'⟩ := hk s8 hs8 hmd
        refine ⟨hc3.trans hc, hw', hk3.trans (hk'.mono hfb) hc3 hwi, fun ha hq => ?_⟩
        have hab : asgs a = [] ∧ asgs b = [] := by simpa [asgs] using ha
        exact (hst3 hab.1 hq).trans hc3 (hst' hab.2 (hq.ctl hc3))⟩

/-- The site lemma for the declaration, body and scope end of a `let`. -/
theorem seq_let_rest_good (hCC : CtlC p n) (hGC : GoodC p C n) {x : String} {l : Nat}
    {b : Expr} {ia : Check.Info} {t : CTy} {s3 : St} {sc : W2.Scope} (hkb : 3 * wd b + 1 < n)
    (hb : codeS1 b = true) (hsyn : synOK b = true) (hx : x ≠ "self") (ht : t.hasErr = false)
    (hw3 : WInv p s3) (hgs3 : GSyn s3 b) (hg : Glob p C s3) (hcs : CapScope p s3 sc) (hbt : BindTy s3) :
    ∀ s3', (t = .never ∧ s3' = seqDead s3) ∨ (t ≠ .never ∧ s3' = s3) →
      QS (Check.chkChain n (s3'.ctx.block ++ [s3'.ctx.locals.size]) b) (seqDecl s3' x t l ia.origins ia.owner)
        fun bi s7 => s7.ctx.scopes = (seqDecl s3' x t l ia.origins ia.owner).ctx.scopes ∧
          ∀ s8, (bi.ty = .never ∧ s8 = seqDead s7) ∨ (bi.ty ≠ .never ∧ s8 = s7) →
            (s8.flow.dead = false → s8.flow.get s3'.ctx.locals.size = true →
              Check.mustDestroy s8.prog (s8.ctx.locals.getD s3'.ctx.locals.size default).ty = false) →
            (if s8.flow.dead = true then CTy.never else bi.ty).hasErr = false := by
  intro s3' hs3'
  obtain ⟨hc3, hw3', -⟩ := seq_dead_ctl (N := []) hs3' hw3
  obtain ⟨hg3, hcs3, hbt3⟩ := seq_good_pre hw3 hg hcs hbt hc3
  have hgd : GSyn (seqDecl s3' x t l ia.origins ia.owner) b :=
    hgs3.mv (by rcases hs3' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
  refine qs_mono (qs_and (hCC b _ _ (w2T hb) (seqDecl_winv hw3') hgd)
    (hGC b _ hkb _ _ hb hsyn (seqDecl_winv hw3') hgd (seqDecl_glob hg3) (seqDecl_capScope hcs3 hx)
      (seqDecl_bindTy hbt3 ht hw3')))
    fun bi s7 ⟨⟨hc7, _, _, _⟩, hne⟩ => ⟨hc7.scopes, fun s8 _ _ => ?_⟩
  split
  · rfl
  · exact hne

set_option maxHeartbeats 4000000 in
theorem goodK_let (hCE : CtlE p n) (hGE : GoodE p C n) (hCC : CtlC p n) (hGC : GoodC p C n) :
    ∀ (l : Nat) (x : String) (ann : Option Ty) (a b : Expr),
      3 * wd (.let_ l x ann a b) < n + 2 → GoodAt p C (Check.chkKind (n + 1)) (.let_ l x ann a b) := by
  intro l x ann a b hk s sc hw hsyn hwi hgs hg hcs hbt
  have hm := hwi.mute
  have hprog : Check.usesMut s.prog = false := hwi.prog ▸ hwi.mutFree.prog
  have hka : 3 * wd a < n := by simp only [wd] at hk; omega
  have hkb : 3 * wd b + 1 < n := by simp only [wd] at hk; omega
  simp only [codeS1, Bool.and_eq_true] at hw
  simp only [synOK, Bool.and_eq_true] at hsyn
  have hx : x ≠ "self" := by simpa using hsyn.1.1
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  simp -zeta only [Check.letAnn_free hprog, Check.brandOwner_free hprog,
    Check.letRegionEnd_free hprog, pure_bind, bind_assoc]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => qs_mono (qs_and (hCE a s1 (w2T hw.1.1.2) (h1.winv hwi)
      (hgs.sub h1.guards (by gpart) (by gpart)))
      (hGE a hka s1 sc hw.1.1.2 hsyn.1.2 (h1.winv hwi) (hgs.sub h1.guards (by gpart) (by gpart))
        (h1.glob hg) (h1.capScope hcs) (h1.bindTy hbt)))
      fun ia s2 ⟨⟨hc2, hw2, _, _⟩, hnea⟩ s3 h3 hm3 _ => ?_)
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  have hw3 : WInv p s3 := h3.winv hw2
  have hm3' : s3.mute = 0 := hm3.trans hm
  obtain ⟨hg3, hcs3, hbt3⟩ := seq_good_pre hwi hg hcs hbt hc3
  have hgs3 : GSyn s3 b := hgs.sub hc3.guards (by gpart) (by gpart)
  cases ann with
  | none =>
    dsimp only
    refine seq_qs_ifErr hm3' (by fr_tac) fun _ => ?_
    exact seq_qs_letRest hm3' hw3.mutFree.muts fun s3' hs3' => qs_mono (seq_let_rest_good hCC hGC hkb hw.1.2 hsyn.2 hx
      hnea hw3 hgs3 hg3 hcs3 hbt3 s3' hs3')
      fun bi s7 ⟨hsc, hk⟩ => ⟨hsc, fun s8 hs8 hmd => hk s8 hs8 hmd⟩
  | some want =>
    dsimp only
    refine seq_qs_ifErr hm3' (by fr_tac) fun _ => ?_
    refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
      (qs_mono (qs_expectTy hm3') fun _ s4 ⟨hs4, _⟩ _ _ => ?_)
    subst hs4
    exact seq_qs_letRest hm3' hw3.mutFree.muts fun s3' hs3' => qs_mono (seq_let_rest_good hCC hGC hkb hw.1.2 hsyn.2 hx
      (CTy.of_hasErr want) hw3 hgs3 hg3 hcs3 hbt3 s3' hs3')
      fun bi s7 ⟨hsc, hk⟩ => ⟨hsc, fun s8 hs8 hmd => hk s8 hs8 hmd⟩

/-! ## The simulation invariant in the body of a `let` -/

section decl
variable {s : St} {x : String} {t : CTy} {l : Nat} {os : List Nat} {o : Check.Owner}

theorem seqDecl_nameLv (hx : x ≠ "self") {c : String} {u : Int} :
    NameLv (seqDecl s x t l os o) c u → NameLv s c u ∧ c ≠ x := by
  rintro (⟨ci, hb, hl⟩ | ⟨hc, cl, hcl, hu⟩)
  · rw [seqDecl_binds] at hb
    by_cases e : x = c
    · subst e; simp at hb
    · have hxc : (x == c) = false := by simpa using e
      simp only [List.find?_cons, hxc] at hb
      exact ⟨Or.inl ⟨ci, hb, hl⟩, Ne.symm e⟩
  · exact ⟨Or.inr ⟨hc, cl, hcl, hu⟩, fun e => hx (e ▸ hc)⟩

theorem seqDecl_nameLv' {c : String} {u : Int} (hc : c ≠ x) :
    NameLv s c u → NameLv (seqDecl s x t l os o) c u := by
  rintro (⟨ci, hb, hl⟩ | h)
  · refine Or.inl ⟨ci, ?_, hl⟩
    rw [seqDecl_binds]
    have hxc : (x == c) = false := by simpa using Ne.symm hc
    simp only [List.find?_cons, hxc]
    exact hb
  · exact Or.inr h

theorem seqDecl_escLv {c : String} {O : List String} {u : Int} {fs : Check.Fact} :
    EscLv (seqDecl s x t l os o) c O u fs → EscLv s c O u fs ∧ c ≠ x := by
  rintro ⟨ci, hb, hr⟩
  rw [seqDecl_binds] at hb
  by_cases e : x = c
  · subst e; simp at hb
  · have hxc : (x == c) = false := by simpa using e
    simp only [List.find?_cons, hxc] at hb
    exact ⟨⟨ci, hb, hr⟩, Ne.symm e⟩

theorem seqDecl_escLv' {c : String} {O : List String} {u : Int} {fs : Check.Fact} (hc : c ≠ x) :
    EscLv s c O u fs → EscLv (seqDecl s x t l os o) c O u fs := by
  rintro ⟨ci, hb, hr⟩
  refine ⟨ci, ?_, hr⟩
  rw [seqDecl_binds]
  have hxc : (x == c) = false := by simpa using Ne.symm hc
  simp only [List.find?_cons, hxc]
  exact hb

theorem seqDecl_aLv (hx : x ≠ "self") {c : String} {O : List String} {u : Int} :
    ALv (seqDecl s x t l os o) c O u → ALv s c O u := by
  rintro (h | ⟨fs, h⟩)
  · exact .inl (seqDecl_nameLv hx h).1
  · exact .inr ⟨fs, (seqDecl_escLv h).1⟩

theorem seqDecl_aLv' {c : String} {O : List String} {u : Int} (hc : c ≠ x) :
    ALv s c O u → ALv (seqDecl s x t l os o) c O u := by
  rintro (h | ⟨fs, h⟩)
  · exact .inl (seqDecl_nameLv' hc h)
  · exact .inr ⟨fs, seqDecl_escLv' hc h⟩

/-- A value's node is one a borrow entry may hold. -/
theorem seq_valNode_loc {n : W2.Node} (h : ValNode n) : LocNode n := by
  cases n with
  | variant _ o => cases o <;> simp_all [ValNode, LocNode]
  | _ => simp_all [ValNode, LocNode]

/-- The declaration's flow keeps a bound local dead: it changes no older local's origins or
ownership. -/
theorem DeadH.seqDeclF {id : Nat} (hid : id < s.ctx.locals.size) (h : DeadH p s s.flow id) :
    DeadH p s (seqDecl s x t l os o).flow id :=
  h.keep (fun _ hk _ hj => by
      rw [seqDecl_orig (hk.elim (fun e => e ▸ hid) fun h => h)]; exact hj)
    fun _ hj hg => by rw [seqDecl_get, ite_eq_right (Nat.ne_of_lt hj)]; exact hg

/-- The relation of a context under the level map of the alignment one binding longer. -/
theorem CorrN.push_nu {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {b : String × Binding}
    {y : String} {e : W2.Entry} (h : CorrN p s f G X (nuOf bs Γ) cm bs Γ mk) (hy : y ≠ "self") :
    CorrN p s f G X (nuOf (b :: bs) ((y, e) :: Γ)) cm bs Γ mk :=
  h.widen (L := Γ.length) (fun _ _ hj => nuOf_lt hj) fun _ hn => nuOf_cons_lt hy hn

/-- The invariant once `let` binds its local to a value of W₄ type `ty` with origins `os'`: a W₂
local, or a borrow (`bindE`, decision 1162) whose φ is the value's (`hφ`, decision 2482). -/
theorem seqDecl_invE {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {ty : Ty} {os' : List W2.Node}
    (hi : Inv p C s Γ cm mk) (hx : x ≠ "self") (htw : W4.tyW4 ty = true)
    (hos : ∀ n ∈ os', ValNode n) (hφ : PhiVal s (nuOf (binds s.ctx) Γ) os ty os') :
    Inv p C (seqDecl s x (CTy.of ty) l os o) ((x, W2.bindE ty os') :: Γ) cm (false :: mk) := by
  have hw := hi.winv
  have hb := seqDecl_binds (s := s) (x := x) (t := CTy.of ty) (l := l) (os := os) (o := o)
  have hne : ∀ j ∈ locIds (binds s.ctx), j ≠ s.ctx.locals.size := fun j hj e => by
    have := hw.bindSz j hj; omega
  have hng : ¬ Guarded s s.ctx.locals.size := by
    rintro ⟨g, hg, hid⟩; have := hw.guardIds g hg _ hid; omega
  have htail : ∀ E : W2.Entry, CorrN p (seqDecl s x (CTy.of ty) l os o)
      (seqDecl s x (CTy.of ty) l os o).flow (Guarded (seqDecl s x (CTy.of ty) l os o))
      (DeadH p (seqDecl s x (CTy.of ty) l os o) (seqDecl s x (CTy.of ty) l os o).flow)
      (nuOf ((x, .loc s.ctx.locals.size) :: binds s.ctx) ((x, E) :: Γ)) cm (binds s.ctx) Γ mk :=
    fun _ => CorrN.push_nu (corr_ext seqDecl_locExt rfl rfl
      (CorrN.X_mono_on (fun i hi' hd => DeadH.seqDeclF (hw.bindSz i hi') hd)
      (corr_flow_other (f' := (seqDecl s x (CTy.of ty) l os o).flow) hi.corr (fun j hj => by
      rw [seqDecl_get, ite_eq_right (hne j hj)]) (fun _ j hj ho => by rw [seqDecl_orig hj]; exact ho)
      fun _ _ h => h.flow (FieldOwnKeep.of_lt fun j hj => by rw [seqDecl_get, ite_eq_right (Nat.ne_of_lt hj)])))
      (fun j hj hn => by
        rw [hb]; simp only [locIds, List.mem_cons, not_or]; exact ⟨Nat.ne_of_lt hj, hn⟩)) hx
  refine { prog := hi.prog, mute := hi.mute, winv := seqDecl_winv hw, frag := hi.frag, cont := hi.cont,
           decl := hi.decl, cert := hi.cert, kinds := hi.kinds, effs := hi.effs, hnames := hi.hnames,
           known := hi.known, answers := hi.answers, live := hi.live,
           syn := hi.syn, ops := hi.ops,
           capsU := capsU_cons_other hi.capsU (by unfold W2.bindE; split <;> rfl),
           lvl := hi.lvl, selfOut := hi.selfOut, corr := ?_, noself := ?_, nodup := ?_, pendK := ?_,
           self := ?_, selfF := fun cl hcl => ⟨(hi.selfF cl hcl).1, fun hf => by
             simpa [W2.Ctx.find, beq_false_of_ne hx] using (hi.selfF cl hcl).2 hf⟩,
           guardLv := ?_, capLow := ?_, capLv := ?_, escLow := ?_, escLv := ?_,
           outLow := ⟨hi.outLow.1, ?_⟩,
           clFr := clFr_mono hi.clFr rfl rfl fun f hf id hid => by
             rw [hb] at hid; simp only [locIds, List.mem_cons] at hid
             rcases hid with rfl | hid
             · exact .inr (hw.frame f hf).1
             · exact .inl hid,
           withLow := hi.withLow.push (xs := [(x, .loc s.ctx.locals.size)]) hb (by simp) rfl
             fun j hj => seqDecl_lvlOf_old (hw.bindSz j hj),
           noHeld := fun h0 => (hi.noHeld h0).cons fun _ h => (by
             unfold W2.bindE at h; split at h <;> exact nomatch h),
           frLive := FrLive.clause (s := s) (s' := seqDecl s x (CTy.of ty) l os o) rfl
             (FrLive.seqDecl (x := x) (t := CTy.of ty) (l := l) (os := os) (o := o) hw) hi.frLive }
  · rw [hb]
    rw [W2.bindE_of_not_mut (by cases h' : ty <;> simp_all [W2.isMutRef, W4.tyW4, W2.tyW2])]
    split
    · rename_i hr
      have hto : W2.tyOs ty os' = os' := by simp [W2.tyOs, hr]
      refine .ref (r := ⟨ty, os', false, false⟩)
        (RefLocM.of_ok ⟨_, by rw [seqDecl_getElem?, ite_eq_left rfl], rfl, rfl, hr, htw⟩ rfl)
        (by rw [seqDecl_lvlOf_new]; exact hi.lvl)
        ⟨fun n hn => seq_valNode_loc (hos n hn), rfl⟩
        ⟨fun hm => let ⟨fr, hf, ho⟩ := hφ.1 (by rw [hto]; exact hm)
            ⟨fr, hf, by rw [seqDecl_orig_new]; exact ho⟩,
          fun hm => hφ.2.1 (by rw [hto]; exact hm),
          fun n hn => let ⟨j, hj, ho⟩ := hφ.2.2.1 n (by rw [hto]; exact hn)
            ⟨j, by rw [nuOf_cons_lt hx (nuOf_lt hj)]; exact hj, by rw [seqDecl_orig_new]; exact ho⟩,
          fun _ hs => absurd (hos _ hs) (by simp [ValNode]),
          fun hm => by
            have h := hφ.2.2.2 (by rw [hto]; exact hm)
            simpa [OutK, seqDecl] using h⟩ (htail _)
    rename_i hr
    exact .loc ⟨_, by rw [seqDecl_getElem?, ite_eq_left rfl], rfl, rfl, .inl (tyW2_of_tyW4 htw
        (by simpa using hr))⟩
      (by rw [seqDecl_lvlOf_new]; exact hi.lvl)
      ⟨fun _ => rfl, fun _ _ => by rw [seqDecl_get, ite_eq_left rfl]⟩ hng (fun _ => rfl) (htail _)
  · rw [hb]; intro b hb'
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact hx
    · exact hi.noself b hb'
  · rw [hb]; simp only [locIds, List.nodup_cons]
    exact ⟨fun h => hne _ h rfl, hi.nodup⟩
  · intro j hj
    obtain ⟨l', hl, hk⟩ := hi.pendK j hj
    exact ⟨l', seqDecl_locExt.same j l' hl, hk⟩
  · intro cl hcl hk
    have := hi.self cl hcl hk
    simpa [W2.Ctx.find, beq_false_of_ne hx] using this
  · intro g hg j hj hjb
    rw [hb] at hjb
    simp only [locIds, List.mem_cons] at hjb
    rcases hjb with rfl | hjb
    · have := hw.guardIds g hg _ hj; omega
    · rw [seqDecl_lvlOf_old (hw.bindSz j hjb)]; exact hi.guardLv g hg j hj hjb
  · intro c u hn hwn j hj
    have hn' := (seqDecl_nameLv hx hn).1
    rw [hb] at hj
    simp only [locIds, List.mem_cons] at hj
    rcases hj with rfl | hj
    · rw [seqDecl_lvlOf_new]; exact hi.capLv c u hn' hwn
    · rw [seqDecl_lvlOf_old (hw.bindSz j hj)]; exact hi.capLow c u hn' hwn j hj
  · intro c u hn hwn
    exact hi.capLv c u (seqDecl_nameLv hx hn).1 hwn
  · intro c O u fs hn hwn j hj
    have hn' := (seqDecl_escLv hn).1
    rw [hb] at hj
    simp only [locIds, List.mem_cons] at hj
    rcases hj with rfl | hj
    · rw [seqDecl_lvlOf_new]; exact hi.escLv c O u fs hn' hwn
    · rw [seqDecl_lvlOf_old (hw.bindSz j hj)]; exact hi.escLow c O u fs hn' hwn j hj
  · intro c O u fs hn hwn
    exact hi.escLv c O u fs (seqDecl_escLv hn).1 hwn
  · intro j hj
    rw [hb] at hj
    simp only [locIds, List.mem_cons] at hj
    rcases hj with rfl | hj
    · rw [seqDecl_lvlOf_new]; exact hi.outLow.1
    · rw [seqDecl_lvlOf_old (hw.bindSz j hj)]; exact hi.outLow.2 j hj

/-- `seqDecl_invE` for a W₂ local. -/
theorem seqDecl_inv {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {ty : Ty}
    (hi : Inv p C s Γ cm mk) (hx : x ≠ "self") (htw : W2.tyW2 ty = true) :
    Inv p C (seqDecl s x (CTy.of ty) l os o) ((x, .loc ty true) :: Γ) cm (false :: mk) := by
  have h := seqDecl_invE (l := l) (os := os) (o := o) (os' := []) hi hx (W4.tyW4_of_tyW2 htw)
    (fun _ h => nomatch h) PhiVal.nil
  rwa [W2.bindE_of_not_ref (W2.isRefTy_of_tyW2 htw)] at h

end decl

/-- The tail of a relation whose top binds a local, and the top's ownership (any level map). -/
theorem seq_corr_head {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {x y : String} {id : Nat}
    {e : W2.Entry}
    (h : CorrN p s f G X ν cm ((x, .loc id) :: bs) ((y, e) :: Γ) (false :: mk)) (hy : y ≠ "self") :
    CorrN p s f G X ν cm bs Γ mk ∧ ∀ u o, e = .loc u o → OwnRel p u o (f.get id) := by
  cases h with
  | loc _ _ ho _ _ hr => exact ⟨hr, fun u o he => by cases he; exact ho⟩
  | held _ _ _ hr => exact ⟨hr, fun u o he => by cases he⟩
  | self _ _ _ | selfS _ _ _ _ => exact absurd rfl hy
  | ref _ _ _ _ hr => exact ⟨hr, fun u o he => by cases he⟩

/-! ## The end of a `let`'s scope: what `prune` kills, from weir's quiet scope end (S1b) -/

/-- ν maps only to bound locals (`nuOf_locIds` of SimCallSim, not imported here). -/
theorem seq_nuOf_locIds : ∀ {Γ : W2.Ctx} {bs : List (String × Binding)} {n j : Nat},
    nuOf bs Γ n = some j → j ∈ locIds bs
  | [], _, _, _, h => by simp [nuOf] at h
  | (y, _) :: Γ, bs, n, j, h => by
    by_cases hy : y = "self"
    · simp only [nuOf, hy, ↓reduceIte] at h
      split at h
      · cases h
      · exact seq_nuOf_locIds h
    · rcases bs with _ | ⟨⟨_, _ | _⟩, bs⟩
      · simp [nuOf, hy] at h
      · simp only [nuOf, hy, ↓reduceIte] at h
        split at h
        · cases h; simp [locIds]
        · exact List.mem_cons_of_mem _ (seq_nuOf_locIds h)
      · simp only [nuOf, hy, ↓reduceIte] at h
        split at h
        · cases h
        · simp only [locIds]; exact seq_nuOf_locIds h

/-- A level map agreeing below `L` keeps a relation whose borrows name only levels below `L`. -/
theorem CorrN.narrow {s : St} {f : Flow} {G X : Nat → Prop} {ν ν' : Nat → Option Nat} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {L : Nat}
    (h : CorrN p s f G X ν cm bs Γ mk)
    (hb : ∀ e ∈ Γ, ∀ r, e.2 = .ref r → ∀ k, LvIn k r.os → k < L)
    (hag : ∀ n < L, ν' n = ν n) : CorrN p s f G X ν' cm bs Γ mk := by
  induction h with
  | nil => exact .nil _
  | loc h1 h2 h3 h4 h5 _ ih =>
    exact .loc h1 h2 h3 h4 h5 (ih fun e he => hb e (List.mem_cons_of_mem _ he))
  | masked h1 h2 _ ih => exact .masked h1 h2 (ih fun e he => hb e (List.mem_cons_of_mem _ he))
  | held h1 h2 h3 _ ih => exact .held h1 h2 h3 (ih fun e he => hb e (List.mem_cons_of_mem _ he))
  | cap h1 h2 h3 _ ih => exact .cap h1 h2 h3 (ih fun e he => hb e (List.mem_cons_of_mem _ he))
  | inst h1 h2 h3 h4 h5 h6 _ ih =>
    exact .inst h1 h2 h3 h4 h5 h6 (ih fun e he => hb e (List.mem_cons_of_mem _ he))
  | self h1 h2 _ ih => exact .self h1 h2 (ih fun e he => hb e (List.mem_cons_of_mem _ he))
  | selfS h1 h2 h3 _ ih => exact .selfS h1 h2 h3 (ih fun e he => hb e (List.mem_cons_of_mem _ he))
  | ref h1 h2 h3 h4 _ ih =>
    exact .ref h1 h2 h3 ⟨h4.1, h4.2.1, fun n hn =>
      let ⟨j, hj, ho⟩ := h4.2.2.1 n hn
      ⟨j, by rw [hag n (hb _ List.mem_cons_self _ rfl n hn)]; exact hj, ho⟩, h4.2.2.2⟩
      (ih fun e he => hb e (List.mem_cons_of_mem _ he))

/-- A relation's borrows name only levels its level map maps (below `L`). -/
theorem CorrN.refBnd {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {L : Nat}
    (h : CorrN p s f G X ν cm bs Γ mk) (hν : ∀ n j, ν n = some j → n < L) :
    ∀ e ∈ Γ, ∀ r, e.2 = .ref r → ∀ k, LvIn k r.os → k < L := by
  induction h with
  | nil => intro e he; cases he
  | loc _ _ _ _ _ _ ih | masked _ _ _ ih | held _ _ _ _ ih | cap _ _ _ _ ih
  | inst _ _ _ _ _ _ _ ih | self _ _ _ ih | selfS _ _ _ _ ih =>
    intro e he r hr k hk
    rcases List.mem_cons.1 he with rfl | he
    · simp at hr
    · exact ih e he r hr k hk
  | ref _ _ _ hφ _ ih =>
    intro e he r' hr k hk
    rcases List.mem_cons.1 he with rfl | he
    · simp only [W2.Entry.ref.injEq] at hr; subst hr
      obtain ⟨j, hj, -⟩ := hφ.2.2.1 k hk; exact hν _ _ hj
    · exact ih e he r' hr k hk

/-- The borrow entry at level `m`: the local the alignment maps it to, its φ (any mask bit). -/
theorem CorrN.entRef {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {m : Nat} {r : W2.RefE}
    (h : CorrN p s f G X ν cm bs Γ mk) (hns : ∀ b ∈ bs, b.1 ≠ "self")
    (hn : Γ.ent m = some (.ref r)) :
    ∃ j b, nuOf bs Γ m = some j ∧ RefOK r ∧ PhiRef s f X ν j b r.os := by
  induction h with
  | nil => simp [W2.Ctx.ent] at hn
  | @loc _ y id t o bs' Γ' mk' hl _ ho _ hcp hrest ih =>
    have hy : y ≠ "self" := hns _ List.mem_cons_self
    rcases Nat.lt_or_ge m Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_cons_lt hy hlt]
      exact ih (fun b hb => hns b (List.mem_cons_of_mem _ hb)) hn
    · have := ent_lt hn
      obtain rfl : m = Γ'.length := by simp at this; omega
      rw [ent_cons_top] at hn; cases hn
  | @masked _ y id t bs' Γ' mk' hl _ hrest ih =>
    have hy : y ≠ "self" := hns _ List.mem_cons_self
    rcases Nat.lt_or_ge m Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_cons_lt hy hlt]
      exact ih (fun b hb => hns b (List.mem_cons_of_mem _ hb)) hn
    · have := ent_lt hn
      obtain rfl : m = Γ'.length := by simp at this; omega
      rw [ent_cons_top] at hn; cases hn
  | @held _ y id t bs' Γ' mk' hl _ _ hrest ih =>
    have hy : y ≠ "self" := hns _ List.mem_cons_self
    rcases Nat.lt_or_ge m Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_cons_lt hy hlt]
      exact ih (fun b hb => hns b (List.mem_cons_of_mem _ hb)) hn
    · have := ent_lt hn
      obtain rfl : m = Γ'.length := by simp at this; omega
      rw [ent_cons_top] at hn; cases hn
  | @cap _ _ y ci _ bs' Γ' mk' _ _ _ hrest ih =>
    have hy : y ≠ "self" := hns _ List.mem_cons_self
    rcases Nat.lt_or_ge m Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_cons_lt hy hlt]
      exact ih (fun b hb => hns b (List.mem_cons_of_mem _ hb)) hn
    · have := ent_lt hn
      obtain rfl : m = Γ'.length := by simp at this; omega
      rw [ent_cons_top] at hn; cases hn
  | @inst _ _ y ci _ bs' Γ' mk' _ _ _ _ _ _ hrest ih =>
    have hy : y ≠ "self" := hns _ List.mem_cons_self
    rcases Nat.lt_or_ge m Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_cons_lt hy hlt]
      exact ih (fun b hb => hns b (List.mem_cons_of_mem _ hb)) hn
    · have := ent_lt hn
      obtain rfl : m = Γ'.length := by simp at this; omega
      rw [ent_cons_top] at hn; cases hn
  | @self _ _ bs' Γ' mk' _ _ hrest ih | @selfS _ _ _ _ bs' Γ' mk' _ _ _ hrest ih =>
    rcases Nat.lt_or_ge m Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_self_lt hlt]
      exact ih hns hn
    · have := ent_lt hn
      obtain rfl : m = Γ'.length := by simp at this; omega
      rw [ent_cons_top] at hn; cases hn
  | @ref _ y id r' b bs' Γ' mk' hl _ hr hφ hrest ih =>
    have hy : y ≠ "self" := hns _ List.mem_cons_self
    rcases Nat.lt_or_ge m Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_cons_lt hy hlt]
      exact ih (fun b hb => hns b (List.mem_cons_of_mem _ hb)) hn
    · have := ent_lt hn
      obtain rfl : m = Γ'.length := by simp at this; omega
      rw [ent_cons_top] at hn; rw [nuOf_top hy]
      cases hn
      exact ⟨id, b, rfl, hr, hφ⟩

theorem BPath.snoc {s : St} {f : Flow} {h g j : Nat} (hp : BPath s f h g) (hj : j ∈ f.orig g)
    (hjb : j ∈ locIds (binds s.ctx)) : BPath s f h j := by
  induction hp with
  | refl => exact .step hj hjb (.refl _)
  | step h1 h2 _ ih => exact .step h1 h2 (ih hj)

theorem BPath.endpt {s : St} {f : Flow} {h g : Nat} (hp : BPath s f h g) :
    g = h ∨ g ∈ locIds (binds s.ctx) := by
  induction hp with
  | refl => exact .inl rfl
  | step _ h2 _ ih =>
    rcases ih with rfl | ih
    · exact .inr h2
    · exact .inr ih

theorem Ex.of_mem {E : List Nat} {s : St} {f : Flow} {h : Nat} (hx : ∃ g ∈ E, BPath s f h g) :
    Ex E s f h :=
  match E, hx with
  | [], ⟨_, hg, _⟩ => absurd hg List.not_mem_nil
  | _ :: _, hx => hx

theorem Ex.mem {E : List Nat} {s : St} {f : Flow} {h : Nat} (hx : Ex E s f h) :
    ∃ g ∈ E, BPath s f h g :=
  match E, hx with
  | [], hx => hx.elim
  | _ :: _, hx => hx

/-- The exemption of a chain `let`'s body (its block, the `let`'s local last) shrinks to the
enclosing block at the scope end: a path through the local passes a holder of it outside the block,
which weir's quiet scope end excludes (`qs_scopeEndEscape_ok`). -/
theorem seq_ex_pop {s s' : St} {f f' : Flow} {E : List Nat} {id : Nat}
    (hbs : locIds (binds s.ctx) = id :: locIds (binds s'.ctx))
    (hor : ∀ k, f'.orig k = f.orig k)
    (hq : ∀ h ∈ locIds (binds s'.ctx), (E ++ [id]).contains h = false → id ∉ f.orig h) :
    ∀ {h g : Nat}, BPath s f h g → g ∈ E ++ [id] → h ≠ id → h ∈ locIds (binds s'.ctx) →
      ∃ g' ∈ E, BPath s' f' h g' := by
  intro h g hp
  induction hp with
  | refl g =>
    intro hg hne _
    rcases List.mem_append.1 hg with hg | hg
    · exact ⟨g, hg, .refl _⟩
    · exact absurd (List.mem_singleton.1 hg) hne
  | @step h j g hj hjb _ ih =>
    intro hg hne hh
    by_cases hE : h ∈ E
    · exact ⟨h, hE, .refl _⟩
    · have hc : (E ++ [id]).contains h = false := by simp [hE, hne]
      have hji : j ≠ id := fun e => hq h hh hc (e ▸ hj)
      have hjb' : j ∈ locIds (binds s'.ctx) := by
        rw [hbs] at hjb; exact (List.mem_cons.1 hjb).resolve_left hji
      obtain ⟨g', hg', hp'⟩ := ih hg hji hjb'
      exact ⟨g', hg', .step (by rw [hor]; exact hj) hjb' hp'⟩

/-- A borrow `prune` kills at the end of `x`'s scope reaches `x`'s level, so (through `corr_reach`'s
argument) a weir path of bound locals from its local ends at a holder of `x`'s local, which weir's
quiet scope end puts in the enclosing block: it is exempt there (`Ex`). -/
theorem seq_reach_ex {s s' : St} {f f' : Flow} {G X : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {rest : W2.Ctx} {mk : List Bool} {x : String} {id j : Nat}
    {e' : W2.Entry} {E : List Nat} {r : W2.RefE}
    (h : CorrN p s f G X (nuOf ((x, .loc id) :: bs) ((x, e') :: rest)) cm bs rest mk)
    (hns : ∀ b ∈ bs, b.1 ≠ "self") (hx : x ≠ "self")
    (hbs : binds s'.ctx = bs) (hor : ∀ k, f'.orig k = f.orig k) (hid : id ∉ locIds bs)
    (hq : ∀ h ∈ locIds bs, (E ++ [id]).contains h = false → id ∉ f.orig h)
    (hj : j ∈ locIds bs) (hr : RefOK r)
    (hφ : ∀ n, LvIn n r.os →
      ∃ k, nuOf ((x, .loc id) :: bs) ((x, e') :: rest) n = some k ∧ k ∈ f.orig j)
    (hreach : rest.reachesFrom rest.length r.os = true) : Ex E s' f' j := by
  have key := KW.Soundness.Ctx.reachF_ind (Γ := rest)
    (fun o => LocNode o ∧ ∀ m, (o = .loc m ∨ o = .variant m none) → ∃ k,
      nuOf ((x, .loc id) :: bs) ((x, e') :: rest) m = some k ∧ ∃ g, BPath s' f' j g ∧ k ∈ f.orig g)
    ?_ rest.length r.os ?_
  · unfold W2.Ctx.reachesFrom at hreach
    obtain ⟨o, ho, hl⟩ := List.any_eq_true.1 hreach
    obtain ⟨hlo, hm⟩ := key o ho
    have top : ∀ m, (o = .loc m ∨ o = .variant m none) → rest.length ≤ m → Ex E s' f' j := by
      intro m hom hl
      obtain ⟨k, hk, g, hp, hkg⟩ := hm m hom
      have hm' : m = rest.length := by have := nuOf_lt hk; simp at this; omega
      subst hm'
      rw [nuOf_top hx] at hk
      cases hk
      have hg : g ∈ locIds bs := by
        rcases hp.endpt with rfl | hg
        · exact hj
        · rwa [hbs] at hg
      have hgE : g ∈ E := by
        by_cases hgE : g ∈ E
        · exact hgE
        · exact absurd hkg (hq g hg (by simpa [hgE] using fun e : g = id => hid (e ▸ hg)))
      exact Ex.of_mem ⟨g, hgE, hp⟩
    cases o with
    | loc m =>
      simp only [W2.Node.lvl, Option.any_some, decide_eq_true_eq] at hl
      exact top m (.inl rfl) hl
    | variant m o =>
      cases o with
      | none =>
        simp only [W2.Node.lvl, Option.any_some, decide_eq_true_eq] at hl
        exact top m (.inr rfl) hl
      | some _ => simp [LocNode] at hlo
    | ext | frame | stale | variantOut => simp [W2.Node.lvl] at hl
    | _ => simp [LocNode] at hlo
  · intro m r' hm he o ho
    obtain ⟨-, hm⟩ := hm
    obtain ⟨k, hk, g, hp, hkg⟩ := hm m (.inl rfl)
    have hlt := ent_lt he
    obtain ⟨k0, b0, hk0, hr', hφ'⟩ := h.entRef hns he
    rw [nuOf_cons_lt hx hlt, hk0] at hk
    obtain rfl : k0 = k := Option.some.inj hk
    have hp' : BPath s' f' j k0 := hp.snoc (by rw [hor]; exact hkg) (by rw [hbs]; exact seq_nuOf_locIds hk0)
    refine ⟨hr'.1 o ho, fun m' hm' => ?_⟩
    obtain ⟨k', hk', ho'⟩ := hφ'.2.2.1 m' (by rcases hm' with rfl | rfl <;> simp [LvIn, ho])
    exact ⟨k', hk', k0, hp', ho'⟩
  · intro o ho
    refine ⟨hr.1 o ho, fun m hm => ?_⟩
    obtain ⟨k, hk, hkj⟩ := hφ m (by rcases hm with rfl | rfl <;> simp [LvIn, ho])
    exact ⟨k, hk, j, .refl _, hkj⟩

/-- `W2.Ctx.prune`'s entry map over the whole context `R`. -/
def pruneF (R : W2.Ctx) (ye : String × W2.Entry) : String × W2.Entry :=
  match ye with
  | (y, .ref r) => if R.reachesFrom R.length r.os && !r.held then (y, .ref r.kill) else (y, .ref r)
  | ye => ye

theorem prune_eq_map (R : W2.Ctx) : W2.Ctx.prune R = R.map (pruneF R) := by
  unfold W2.Ctx.prune
  congr 1
  funext ye
  obtain ⟨y, e⟩ := ye
  cases e <;> rfl

theorem pruneF_fst (R : W2.Ctx) (ye : String × W2.Entry) : (pruneF R ye).1 = ye.1 := by
  obtain ⟨y, e⟩ := ye
  cases e <;> simp only [pruneF] <;> split <;> rfl

/-- `prune` keeps a context's names, so its level map. -/
theorem nuOf_prune (bs : List (String × Binding)) (R : W2.Ctx) :
    nuOf bs (W2.Ctx.prune R) = nuOf bs R :=
  nuOf_names bs (by rw [prune_eq_map, List.map_map]; exact List.map_congr_left fun ye _ => pruneF_fst R ye)

/-- The relation across `prune` (over the whole context `R`): a killed borrow is exempt (`hK`), a
kept one names only levels below `R`'s length, where the level maps agree. -/
theorem CorrN.pruneMap {s : St} {f : Flow} {G X X' : Nat → Prop} {ν ν' : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {R : W2.Ctx}
    {B : List Nat} (h : CorrN p s f G X ν cm bs Γ mk) (hB : ∀ j ∈ locIds bs, j ∈ B)
    (hag : ∀ n < R.length, ν' n = ν n) (hX : ∀ j ∈ B, X j → X' j)
    (hK : ∀ j ∈ B, ∀ r, RefOK r → (∀ n, LvIn n r.os → ∃ k, ν n = some k ∧ k ∈ f.orig j) →
      R.reachesFrom R.length r.os = true → X' j) :
    CorrN p s f G X' ν' cm bs (Γ.map (pruneF R)) mk := by
  induction h with
  | nil => exact .nil _
  | loc h1 h2 h3 h4 h5 _ ih =>
    exact .loc h1 h2 h3 h4 h5 (ih fun j hj => hB j (List.mem_cons_of_mem _ hj))
  | masked h1 h2 _ ih => exact .masked h1 h2 (ih fun j hj => hB j (List.mem_cons_of_mem _ hj))
  | held h1 h2 h3 _ ih => exact .held h1 h2 h3 (ih fun j hj => hB j (List.mem_cons_of_mem _ hj))
  | cap h1 h2 h3 _ ih => exact .cap h1 h2 h3 (ih hB)
  | @inst _ _ _ _ _ _ Γ' _ h1 h2 h3 h4 h5 h6 _ ih =>
    have hn : (Γ'.map (pruneF R)).map (·.1) = Γ'.map (·.1) := by
      rw [List.map_map]; exact List.map_congr_left fun ye _ => pruneF_fst R ye
    exact .inst h1 h2 h3 h4 (instReach_names hn h5) (h6.names hn) (ih hB)
  | self h1 h2 _ ih => exact .self h1 h2 (ih hB)
  | selfS h1 h2 h3 _ ih => exact .selfS h1 h2 h3 (ih hB)
  | @ref _ x id r b bs' Γ' mk' h1 h2 h3 h4 _ ih =>
    have hB' : ∀ j ∈ locIds bs', j ∈ B := fun j hj => hB j (List.mem_cons_of_mem _ hj)
    have hid : id ∈ B := hB id List.mem_cons_self
    by_cases hk : (R.reachesFrom R.length r.os && !r.held) = true
    · have he : pruneF R (x, .ref r) = (x, .ref r.kill) := by simp only [pruneF, hk, ↓reduceIte]
      rw [List.map_cons, he]
      have hrf : R.reachesFrom R.length r.os = true := by
        simp only [Bool.and_eq_true] at hk; exact hk.1
      exact .ref (r := r.kill) h1 h2
        ⟨fun n hn => by simp only [W2.RefE.kill, List.mem_singleton] at hn; subst hn; trivial, h3.2⟩
        (PhiRef.kill r fun _ => hK id hid r h3 h4.2.2.1 hrf) (ih hB')
    · have he : pruneF R (x, .ref r) = (x, .ref r) := by simp [pruneF, hk]
      rw [List.map_cons, he]
      have hrf : R.reachesFrom R.length r.os = false := by
        cases hh : R.reachesFrom R.length r.os
        · rfl
        · simp [hh, h3.2] at hk
      have hos := W2.Ctx.osFrom_eq_false.1 (W2.Ctx.osFrom_of_reachesFrom hrf)
      exact .ref h1 h2 h3 ⟨h4.1, h4.2.1, fun n hn =>
        let ⟨j, hj, ho⟩ := h4.2.2.1 n hn
        ⟨j, by rw [hag n (by rcases hn with hn | hn <;> exact hos _ hn n rfl)]; exact hj, ho⟩,
        fun hb hs => hX id hid (h4.2.2.2.1 hb hs), h4.2.2.2.2⟩
        (ih hB')

/-- The relation at the end of a chain `let`'s scope (plan §4.1, `corr_pop_prune`): the body's,
exempt in its block `E ++ [id]` or dead (`DeadH`), popped and pruned, exempt in the enclosing block
`E` or still dead, from weir's quiet scope end (`hq`, `qs_scopeEndEscape_ok`). The state `s'` (`f'`)
is the one after the scope end: its bindings the tail, its flow keeping the origins. -/
theorem corr_pop_prune {s s' : St} {f f' : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {rest : W2.Ctx} {mk : List Bool} {x : String} {id : Nat}
    {e : W2.Entry} {E : List Nat}
    (hc : CorrX p s f G (Ex (E ++ [id]) s f) cm ((x, .loc id) :: bs) ((x, e) :: rest) (false :: mk))
    (hx : x ≠ "self") (hns : ∀ b ∈ bs, b.1 ≠ "self")
    (hbs : binds s.ctx = (x, .loc id) :: bs) (hbs' : binds s'.ctx = bs)
    (hor : ∀ k, f'.orig k = f.orig k) (hid : id ∉ locIds bs)
    (hq : ∀ h ∈ locIds bs, (E ++ [id]).contains h = false → id ∉ f.orig h) :
    CorrN p s f G (fun j => Ex E s' f' j ∨ DeadH p s f j) (nuOf bs (W2.Ctx.prune rest)) cm bs
      (W2.Ctx.prune rest) mk := by
  obtain ⟨ht, -⟩ := seq_corr_head hc hx
  have hbl : locIds (binds s.ctx) = id :: locIds (binds s'.ctx) := by rw [hbs, hbs']; rfl
  rw [prune_eq_map]
  refine ht.pruneMap (R := rest) (B := locIds bs) (fun j hj => hj) (fun n hn => ?_)
    (fun j hj hX => ?_)
    (fun j hj r hr hφ hrf => .inl (seq_reach_ex ht hns hx hbs' hor hid hq hj hr hφ hrf))
  · rw [← prune_eq_map, nuOf_prune, nuOf_cons_lt hx hn]
  · refine hX.imp_left fun hX => ?_
    obtain ⟨g, hg, hp⟩ := Ex.mem hX
    exact Ex.of_mem (seq_ex_pop hbl hor (by rw [hbs']; exact hq) hp hg
      (fun e => hid (e ▸ hj)) (by rw [hbs']; exact hj))

theorem seq_abortFree_tail {Γ : W2.Ctx} (h : W2.Ctx.abortFree p Γ = true) : W2.Ctx.abortFree p Γ.tail = true := by
  cases Γ with
  | nil => exact h
  | cons e Γ => simp only [W2.Ctx.abortFree, List.all_cons, Bool.and_eq_true] at h ⊢; exact h.2

/-- A guard's entry where `let` binds its local in a scope of its own (`GInst.extend`). -/
theorem GInst.decl {g : Check.GuardFrame} {s s0 s1 : St} {Γ Γ0 : W2.Ctx} {mk mk0 : List Bool} {cm0 : Int}
    {H : List String} {x : String} {t : CTy} {l : Nat} {os : List Nat} {o : Check.Owner}
    {E : W2.Entry} (h : GInst p C g s Γ mk s0 s1 Γ0 cm0 mk0 H) (hx : x ≠ "self") :
    GInst p C g (seqDecl s x t l os o) ((x, E) :: Γ) (false :: mk) s0 s1 Γ0 cm0 mk0 H :=
  h.extend (s' := seqDecl s x t l os o) (xs := [[(x, .loc s.ctx.locals.size)]]) (ws := [])
    (ps := []) (Γx := [(x, E)]) (mkx := [false]) rfl rfl
    (fun _ h => nomatch h) rfl (Int.le_refl _) (seqDecl_locExt (s := s) (x := x) (t := t)
      (l := l) (os := os) (o := o)) rfl rfl rfl (by simp) rfl (by simpa using hx)

/-- A local no binding names before a `let`'s scope end is unbound after it: the end pops the
`let`'s scope, restoring the enclosing bindings. -/
theorem seqEnd_unbound {s s' s3 : St} {y : String} {k i j : Nat}
    (hb : binds s.ctx = (y, .loc k) :: binds s3.ctx) (hj : j ∉ locIds (binds s.ctx)) :
    j ∉ locIds (binds (seqEnd s' s3.ctx.scopes i).ctx) := fun h =>
  hj (by rw [hb]; exact List.mem_cons_of_mem _ (show j ∈ locIds (binds s3.ctx) from h))

/-- The outcome of a `let` body once its local's scope ends, from before the declaration, in a
context `Γo` the caller relates (`hok`: the popped context, pruned or not, with its exemption `E1`);
the value keeps (some of) its origins `bos`, weir's are the body's (decision 2482). An abort record
of a `with` in force is popped without pruning: it keeps its level map (`RecRel`, slice G), which
still maps the popped level to its weir local. -/
theorem seq_let_popE {s3 s7 s8 : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {x : String}
    {ty : Ty} {l : Nat} {os : List Nat} {ob : W2.Out} {bi : Check.Info} {ie : Check.Eff}
    {rest Γo : W2.Ctx} {E e' : W2.Entry} {bos : List W2.Node} {E0 E1 : List Nat}
    (hi : Inv p C s3 Γ cm mk) (hx : x ≠ "self")
    (hpb : PostE p C (seqDecl s3 x (CTy.of ty) l os o) ((x, E) :: Γ) cm (false :: mk) E0 ob bi s7)
    (hs8 : (bi.ty = .never ∧ s8 = seqDead s7) ∨ (bi.ty ≠ .never ∧ s8 = s7))
    (hctx : ob.ctx = (x, e') :: rest)
    (hgl : Soundness.ArrsGLe p ob.arr ((x, E) :: Γ))
    (he : EffLe bi.eff ie) (hbos : ∀ n ∈ bos, n ∈ ob.os)
    (hE : (∃ t o, E = .loc t o) ∨ ∃ r, E = .ref r)
    (hok : ob.ty ≠ .never →
      CorrX p (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size)
        (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size).flow
        (Guarded (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size))
        (Ex E1 (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size)
          (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size).flow) cm (binds s3.ctx) Γo mk ∧
      PhiVal (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size) (nuOf (binds s3.ctx) Γo) bi.origins
        ob.ty bos) :
    PostE p C s3 Γ cm mk E1 ⟨ob.ty, Γo, ob.arr.map W2.Arr.tail, bos⟩
      ⟨if s8.flow.dead = true then .never else bi.ty, ie, bi.origins, bi.owner⟩
      (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size) := by
  have hw3 := hi.winv
  have hs8' : s8 = s7 ∨ s8 = seqDead s7 := by
    rcases hs8 with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inr h
    · exact Or.inl h
  have hbD : binds (seqDecl s3 x (CTy.of ty) l os o).ctx = (x, .loc s3.ctx.locals.size) :: binds s3.ctx :=
    seqDecl_binds
  have hb7 : binds s7.ctx = (x, .loc s3.ctx.locals.size) :: binds s3.ctx :=
    (seq_ctl_binds hpb.ctl).trans hbD
  have hab : (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size).aborted = s7.aborted := by
    rcases hs8' with rfl | rfl <;> rfl
  have hloc : (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size).ctx.locals = s7.ctx.locals := by
    rcases hs8' with rfl | rfl <;> rfl
  have hcl : (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size).ctx.clause = s7.ctx.clause := by
    rcases hs8' with rfl | rfl <;> rfl
  have hfr : (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size).ctx.frame = s7.ctx.frame := by
    rcases hs8' with rfl | rfl <;> rfl
  have hhd : HdrEq s7.ctx (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size).ctx := by
    rcases hs8' with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hcapne : ∀ r ∈ ob.arr, r.cap ≠ x := fun r hr => by
    obtain ⟨t, h1, _⟩ := hpb.eff r hr; exact (seqDecl_nameLv hx h1).2
  have hnl : ∀ r ∈ ob.arr, ∀ t, ALv s3 r.cap r.ops t → ALv (seqDecl s3 x (CTy.of ty) l os o) r.cap r.ops t :=
    fun r hr t ht => seqDecl_aLv' (hcapne r hr) ht
  refine { ctl := seq_let_ctl hw3 hpb.ctl hs8', winv := seq_let_winv hw3 hpb.ctl hpb.winv hs8',
           ok := fun hn => ?_, eff := fun r hr => ?_, ab := fun r hr t ht hwt hG => ?_,
           pend := fun r hr t ht j hj hl ho => ?_, crossOk := fun r hr t ht => ?_,
           selfOk := fun r hr hs => ?_, cause := fun r hr ci hci sg hsg => ?_,
           escEff := fun r hr t fs ht => ?_, afT := fun r hr hns t ht j hj => ?_,
           abX := fun r hr t ht hwt => ?_ }
  · obtain ⟨hco, hφo⟩ := hok hn
    obtain ⟨-, c2, c3, c4, -⟩ := hpb.ok hn
    have hbn : bi.ty ≠ .never := fun h => hn (seq_of_never (c3.symm.trans h))
    obtain ⟨-, rfl⟩ := hs8.resolve_left fun h => hbn h.1
    exact ⟨hco, c2, by simp [c2, c3], ⟨c4.1, fun n hn => c4.2 n (hbos n hn)⟩, hφo⟩
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    obtain ⟨t, h1, h2⟩ := hpb.eff r' hr'
    exact ⟨t, (seqDecl_nameLv hx h1).1, he.level h2⟩
  · -- the record popped without pruning keeps its level map (`RecRel`)
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    obtain ⟨F, hF, hd, ν, hν, hcF, hRD⟩ := hpb.ab r' hr' t (hnl r' hr' t ht) hwt hG
    have hg := hgl r' hr'
    refine ⟨F, by rw [hab]; exact hF, hd, ?_⟩
    simp only [W2.Arr.tail]
    generalize r'.ctx = R at hg hcF hν hRD
    rcases R with _ | ⟨⟨y, e⟩, Γr⟩
    · exact absurd hg id
    · obtain ⟨rfl, -, -⟩ := hg
      rw [hbD] at hcF hν hRD
      simp only [List.tail_cons]
      -- the popped state reads the locals of `s7`
      have eL : ∀ k, lvlOf (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size) k = lvlOf s7 k := fun k => by
        unfold lvlOf; rw [hloc]
      have eD : ∀ k, DeadF p (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size) F k = DeadF p s7 F k :=
        fun k => by unfold DeadF; rw [hloc]
      -- the popped level maps to the `let`'s local, above the `with`'s level `t`
      have hszD : s3.ctx.locals.size < (seqDecl s3 y (CTy.of ty) l os o).ctx.locals.size := by
        simp [seqDecl]
      have hsz7 : s3.ctx.locals.size < s7.ctx.locals.size :=
        Nat.lt_of_lt_of_le hszD hpb.ctl.locals.size
      have hl7 : lvlOf s7 s3.ctx.locals.size = s3.ctx.level :=
        (LocExt.lvl hpb.ctl.locals hszD).trans seqDecl_lvlOf_new
      have ht3 : t < s3.ctx.level := hw3.withsLt t hwt
      refine ⟨ν, fun n hn => ?_, CorrN.X_mono
        (fun _ hd => (hd.of_locals (fun _ hj => by rw [hloc]; exact ⟨hj, rfl⟩)
          fun _ _ hj => seqEnd_unbound hb7 hj).bs fun j hj => by
            simp only [locIds]; exact List.mem_cons_of_mem _ hj)
        (corr_ctx hloc hcl hfr (seq_corr_head hcF hx).1 hhd), fun n j hn hj => ?_,
        fun m r he k hk hlk n hn j hj htj => ?_⟩
      · rw [hν n (by simp only [List.length_cons]; omega), nuOf_cons_lt hx hn]
      · rw [eL, hloc]
        rcases Nat.lt_or_eq_of_le hn with hn | rfl
        · exact hRD.1 n j (by simp only [List.length_cons]; omega) hj
        · rw [hν _ (by simp), nuOf_top hx] at hj
          cases hj
          exact ⟨hsz7, by rw [hl7]; exact ht3,
            by rw [LocExt.getD hpb.ctl.locals hszD, seqDecl_getD_new]⟩
      · have hm := ent_lt he
        rw [eL] at hlk htj
        rw [hloc, eD]
        exact hRD.2 m r (by rw [ent_cons_lt hm]; exact he) k (by rw [nuOf_cons_lt hx hm]; exact hk)
          hlk n hn j hj htj
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    have hsz := hw3.pendSz j hj
    have := hpb.pend r' hr' t (hnl r' hr' t ht) j hj (by rw [seqDecl_lvlOf_old hsz]; exact hl)
      (by rw [seqDecl_get, ite_eq_right (by omega)]; exact ho)
    rwa [seqDecl_getD_old hsz] at this
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact ((hpb.crossOk r' hr' t (hnl r' hr' t ht)).top (L' := r'.ctx.tail) CrossAb.tail).back
      (by rfl) fun _ _ _ _ _ _ _ _ hg => hg.decl hx
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact hpb.selfOk r' hr' hs
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    have hxr : (x == r'.cap) = false := by simpa using fun h => hcapne r' hr' h.symm
    have hxr' : (r'.cap == x) = false := by simpa using hcapne r' hr'
    exact (hpb.cause r' hr' ci
      (by rw [hbD]; simpa [W2.Arr.tail, List.find?_cons, hxr] using hci) sg
      (by simpa [W2.Arr.tail, W2.Ctx.find, hxr, hxr'] using hsg)).mono (he _)
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2⟩ := hpb.escEff r' hr' t fs (seqDecl_escLv' (hcapne r' hr') ht)
    exact ⟨he.level h1, fun c hc => he t c (h2 c hc)⟩
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    have hsz := hw3.bindSz j (mdOwnIds_locIds hj)
    rw [← seqDecl_lvlOf_old hsz]
    refine hpb.afT r' hr' hns t (hnl r' hr' t ht) j ?_
    have hg := hgl r' hr'
    simp only [W2.Arr.tail] at hj
    rw [hbD]
    generalize r'.ctx = R at hg hj ⊢
    rcases R with _ | ⟨⟨y, e⟩, Γr⟩
    · exact absurd hg id
    · obtain ⟨-, he, -⟩ := hg
      exact mdOwnIds_tail (fun h => by
        subst h; rcases hE with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd he id) hj (fun _ _ h => by
        subst h; rcases hE with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd he id)
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    have h1 := (hpb.abX r' hr' t (hnl r' hr' t ht) hwt).top (L' := r'.ctx.tail) CrossAb.tail
    have h2 : CrossAb p C (seqDecl s3 x (CTy.of ty) l os o) ((x, E) :: Γ) (false :: mk)
        (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size) t r'.cap r'.ctx.tail :=
      h1.ext (AbExt.of_eq hab) ⟨by rw [hloc]; exact Nat.le_refl _, fun _ _ h => by rw [hloc]; exact h⟩ hcl hfr
        (fun _ _ hj => seqEnd_unbound hb7 hj) hhd
    exact h2.back (by rfl) fun _ _ _ _ _ _ _ _ hg => hg.decl hx

/-- `seq_let_popE` with no exemption, the popped context unpruned (a `match` arm's binders): the
context and the value name no level that ended. -/
theorem seq_let_pop {s3 s7 s8 : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {x : String} {ty : Ty}
    {l : Nat} {os : List Nat} {ob : W2.Out} {bi : Check.Info} {ie : Check.Eff} {rest : W2.Ctx}
    {E e' : W2.Entry} {bos : List W2.Node}
    (hi : Inv p C s3 Γ cm mk) (hx : x ≠ "self")
    (hpb : Post p C (seqDecl s3 x (CTy.of ty) l os o) ((x, E) :: Γ) cm (false :: mk) ob bi s7)
    (hs8 : (bi.ty = .never ∧ s8 = seqDead s7) ∨ (bi.ty ≠ .never ∧ s8 = s7))
    (hctx : ob.ctx = (x, e') :: rest)
    (hgl : Soundness.ArrsGLe p ob.arr ((x, E) :: Γ))
    (he : EffLe bi.eff ie) (hbos : ∀ n ∈ bos, n ∈ ob.os)
    (hE : (∃ t o, E = .loc t o) ∨ ∃ r, E = .ref r)
    (hrb : ob.ty ≠ .never → ∀ e ∈ rest, ∀ r, e.2 = .ref r → ∀ k, LvIn k r.os → k < rest.length)
    (hbb : ob.ty ≠ .never → ∀ k, LvIn k bos → k < rest.length) :
    Post p C s3 Γ cm mk ⟨ob.ty, rest, ob.arr.map W2.Arr.tail, bos⟩
      ⟨if s8.flow.dead = true then .never else bi.ty, ie, bi.origins, bi.owner⟩
      (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size) := by
  refine seq_let_popE hi hx hpb hs8 hctx hgl he hbos hE (fun hn => ?_)
  have hw3 := hi.winv
  have hne : ∀ j ∈ locIds (binds s3.ctx), j ≠ s3.ctx.locals.size := fun j hj e => by
    have := hw3.bindSz j hj; omega
  obtain ⟨c1, -, c3, -, c5⟩ := hpb.ok hn
  have hbn : bi.ty ≠ .never := fun h => hn (seq_of_never (c3.symm.trans h))
  obtain ⟨-, rfl⟩ := hs8.resolve_left fun h => hbn h.1
  rw [seqDecl_binds, hctx] at c1 c5
  have hag : ∀ n < rest.length, nuOf (binds s3.ctx) rest n =
      nuOf ((x, .loc s3.ctx.locals.size) :: binds s3.ctx) ((x, e') :: rest) n :=
    fun n hn => (nuOf_cons_lt hx hn).symm
  refine ⟨?_, ((c5.of_sub hbos).nu fun n hm =>
    hag n (hbb hn n (hm.sub fun _ h => tyOs_sub h))).of_ctx rfl rfl⟩
  have h1 := (seq_corr_head c1 hx).1.narrow (hrb hn) hag
  have h2 : CorrN p (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size) s8.flow (Guarded s8)
      (fun i => Ex [] s8 s8.flow i ∨ DeadH p s8 s8.flow i) (nuOf (binds s3.ctx) rest) cm
      (binds s3.ctx) rest mk :=
    corr_ctx (s := s8) rfl rfl rfl h1
  have h3 : CorrN p (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size)
      (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size).flow (Guarded s8)
      (fun i => Ex [] s8 s8.flow i ∨ DeadH p s8 s8.flow i) (nuOf (binds s3.ctx) rest) cm
      (binds s3.ctx) rest mk :=
    corr_flow_other h2 (fun j hj => by
      show (s8.flow.set _ false).get j = _
      rw [Flow.get_set, ite_eq_right (hne j hj)]) (fun _ _ _ h => h)
      fun _ _ h => h.unset s3.ctx.locals.size
  exact CorrN.X_mono (fun _ h => h.elim (fun h => by simp [Ex] at h)
      fun hd => .inr (DeadH.seqLocals (s := s8) rfl (hd.set_false s3.ctx.locals.size)
        fun _ _ hj => seqEnd_unbound ((seq_ctl_binds hpb.ctl).trans seqDecl_binds) hj))
    (corr_G (fun _ h => h) h3)

/-! ## `let x = a; b` -/

/-- SimAt's postcondition. -/
def SeqSimPost (p : Program) (C : W2.Cert) (s : St) (Γ : W2.Ctx) (cm : Int) (mk : List Bool)
    (e : Expr) (i : Check.Info) (s' : St) : Prop :=
  ∃ o, W2.chk p C Γ e = some o ∧ Post p C s Γ cm mk o i s' ∧
    (noGuard e = true → ∀ r ∈ o.arr, ∀ t, ALv s r.cap r.ops t → t ∉ s.ctx.withs →
      r.ctx.abortFree p = true)

/-- What `seq_qs_letRest` asks of the declaration and body of a `let`. -/
def SeqLetK (n : Nat) (x : String) (l : Nat) (b : Expr) (ia : Check.Info) (t : CTy) (s3 : St)
    (P : Check.Info → St → Prop) : Prop :=
  ∀ s3', (t = .never ∧ s3' = seqDead s3) ∨ (t ≠ .never ∧ s3' = s3) →
    QS (Check.chkChain n (s3'.ctx.block ++ [s3'.ctx.locals.size]) b) (seqDecl s3' x t l ia.origins ia.owner)
      fun bi s7 => s7.ctx.scopes = (seqDecl s3' x t l ia.origins ia.owner).ctx.scopes ∧
        ∀ s8, (bi.ty = .never ∧ s8 = seqDead s7) ∨ (bi.ty ≠ .never ∧ s8 = s7) →
          (s8.flow.dead = false → s8.flow.get s3'.ctx.locals.size = true →
            Check.mustDestroy s8.prog (s8.ctx.locals.getD s3'.ctx.locals.size default).ty = false) →
          P ⟨if s8.flow.dead = true then .never else bi.ty, ia.eff.join bi.eff, bi.origins, bi.owner⟩
            (seqEnd s8 s3'.ctx.scopes s3'.ctx.locals.size)

theorem seq_let_never (hCC : CtlC p n) (hGC : GoodC p C n) {l : Nat} {x : String}
    {ann : Option Ty} {a b : Expr} {s s3 : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    {oa : W2.Out} {ia : Check.Info} {t : CTy} (hkb : 3 * wd b + 1 < n)
    (hb : codeS1 b = true) (hsynb : synOK b = true)
    (hntb : s.ctx.guards = [] ∨ noGuard b = true)
    (hx : x ≠ "self") (ht : t.hasErr = false)
    (hi : Inv p C s Γ cm mk) (hpa : Post p C s Γ cm mk oa ia s3) (hna : oa.ty = .never)
    (hoa : W2.chk p C Γ a = some oa)
    (haa : noGuard (.let_ l x ann a b) = true → SeqArrOk p s oa.arr) :
    SeqLetK n x l b ia t s3 (SeqSimPost p C s Γ cm mk (.let_ l x ann a b)) := by
  intro s3' hs3'
  obtain ⟨hg3, hcs3, hbt3⟩ := seq_good_pre hi.winv hi.glob hi.capScope hi.bindTy hpa.ctl
  have hgs3 : GSyn s3 b := GSyn.mk' hpa.ctl.guards hsynb hntb
  refine qs_mono (qs_and (seq_let_rest_ctl hCC (w2T hb) hpa.winv hgs3 s3' hs3')
    (seq_let_rest_good hCC hGC hkb hb hsynb hx ht hpa.winv hgs3 hg3 hcs3 hbt3 s3' hs3'))
    fun bi s7 ⟨⟨hsc, h1⟩, ⟨_, _⟩⟩ => ⟨hsc, fun s8 hs8 hmd => ?_⟩
  obtain ⟨hc, hw', -⟩ := h1 s8 hs8 hmd
  refine ⟨⟨.never, oa.ctx, oa.arr, []⟩, by simp [W2.chk, hoa, hna], ?_, haa⟩
  exact PostE.first hpa hc hw' rfl rfl (effLe_join_left _ _)

/-- The stack where `let` binds its local in a scope of its own (`GH.extend`). -/
theorem GH.decl {s : St} {Γ : W2.Ctx} {mk : List Bool} {ng ng' : Bool} {gf gf' : Nat}
    {x : String} {t : CTy} {l : Nat} {os : List Nat} {o : Check.Owner} {E : W2.Entry}
    (h : GH p C s Γ mk ng gf) (hx : x ≠ "self") (hf : gf ≤ gf')
    (hn : ng = true → ng' = true := by gng) :
    GH p C (seqDecl s x t l os o) ((x, E) :: Γ) (false :: mk) ng' gf' :=
  h.extend (s' := seqDecl s x t l os o) (xs := [[(x, .loc s.ctx.locals.size)]]) (ws := [])
    (ps := []) (Γx := [(x, E)]) (mkx := [false]) rfl rfl
    (fun _ _ _ h => nomatch h) rfl (Int.le_refl _) (seqDecl_locExt (s := s) (x := x) (t := t)
      (l := l) (os := os) (o := o)) rfl rfl rfl rfl (by simp) rfl
    (by simpa using hx) hf hn

/-- `SeqSimPost` with the block exemption `E` (`SimAtE`'s postcondition). -/
def SeqSimPostE (p : Program) (C : W2.Cert) (s : St) (Γ : W2.Ctx) (cm : Int) (mk : List Bool)
    (E : List Nat) (e : Expr) (i : Check.Info) (s' : St) : Prop :=
  ∃ o, W2.chk p C Γ e = some o ∧ PostE p C s Γ cm mk E o i s' ∧
    (noGuard e = true → ∀ r ∈ o.arr, ∀ t, ALv s r.cap r.ops t → t ∉ s.ctx.withs →
      r.ctx.abortFree p = true)

/-- What `seq_qs_letRestQ` asks of the declaration and body of a `let`. -/
def SeqLetKQ (n : Nat) (x : String) (l : Nat) (b : Expr) (ia : Check.Info) (t : CTy) (s3 : St)
    (P : Check.Info → St → Prop) : Prop :=
  ∀ s3', (t = .never ∧ s3' = seqDead s3) ∨ (t ≠ .never ∧ s3' = s3) →
    QS (Check.chkChain n (s3'.ctx.block ++ [s3'.ctx.locals.size]) b) (seqDecl s3' x t l ia.origins ia.owner)
      fun bi s7 => s7.ctx.scopes = (seqDecl s3' x t l ia.origins ia.owner).ctx.scopes ∧
        ∀ s8, (bi.ty = .never ∧ s8 = seqDead s7) ∨ (bi.ty ≠ .never ∧ s8 = s7) →
          (s8.flow.dead = false → s8.flow.get s3'.ctx.locals.size = true →
            Check.mustDestroy s8.prog (s8.ctx.locals.getD s3'.ctx.locals.size default).ty = false) →
          s3'.ctx.locals.size ∉ bi.origins →
          (∀ h ∈ scopeIds s8.ctx, (s3'.ctx.block ++ [s3'.ctx.locals.size]).contains h = false →
            s3'.ctx.locals.size ∉ s8.flow.orig h) →
          P ⟨if s8.flow.dead = true then .never else bi.ty, ia.eff.join bi.eff, bi.origins, bi.owner⟩
            (seqEnd s8 s3'.ctx.scopes s3'.ctx.locals.size)

/-- The declaration, body and scope end of a `let` whose initializer completes (plan §4.1): the
body in the block of the `let` chain with the new local (`SimC`), its scope end pruned
(`corr_pop_prune`), the value naming no level of the local (weir's quiet R-Escape), and the abort
records of a `with` in force popped with their level maps (`RecRel`, `seq_let_popE`). -/
theorem seq_let_live (hC : SimC p C n) {l : Nat} {x : String}
    {ann : Option Ty} {a b : Expr} {s s3 : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    {oa : W2.Out} {ia : Check.Info} {t : CTy} (hkb : 3 * wd b + 1 < n) (ha : codeS1 a = true)
    (hb : codeS1 b = true) (hsynb : synOK b = true) (haib : W4.argsIn (W4.sigOf p) b = true)
    (hx : x ≠ "self")
    (ht : t = CTy.of oa.ty)
    (hann : ann.any (fun w => decide (w ≠ oa.ty)) = false)
    (hi : Inv p C s Γ cm mk) (hpa : Post p C s Γ cm mk oa ia s3) (hfa : FrLive s → FrLive s3)
    (hna : oa.ty ≠ .never)
    (hoa : W2.chk p C Γ a = some oa)
    (haa : noGuard (.let_ l x ann a b) = true → SeqArrOk p s oa.arr)
    (hv : Vis Γ mk (.let_ l x ann a b)) (hasg : AsgOK ((x, W2.bindE oa.ty oa.os) :: oa.ctx) b)
    {gf : Nat}
    (hgh : GH p C s Γ mk (noGuard (.let_ l x ann a b)) gf)
    (hgf : gf ≤ n - 1 - 3 * wd b)
    (hgi : GImm s Γ mk (hasGuard (.let_ l x ann a b)) (bfree (.let_ l x ann a b)) (Check.takesPayload (.let_ l x ann a b)))
    (hblk : s3.ctx.block = s.ctx.block) :
    SeqLetKQ n x l b ia t s3 (SeqSimPostE p C s Γ cm mk s.ctx.block (.let_ l x ann a b)) := by
  intro s3' hs3'
  have hnt : t ≠ .never := fun h => hna (seq_of_never (ht.symm.trans h))
  have hs3e : s3' = s3 := (hs3'.resolve_left fun h => hnt h.1).2
  subst s3' ht
  obtain ⟨⟨htwa, hoal⟩, hφa⟩ := (hpa.ok hna).2.2.2
  have hgle : Soundness.Ctx.GLe p oa.ctx Γ := Soundness.chk_gle (p := p) (C := C) a hoa
  have hi3 := seq_inv_post hi hpa hna hgle hfa
  have hb3 : binds s3.ctx = binds s.ctx := seq_ctl_binds hpa.ctl
  have hiD := seqDecl_invE (l := l) (os := ia.origins) (o := ia.owner) hi3 hx htwa hoal
    (by rw [hb3]; exact hφa)
  have hfb : ∀ y ∈ W2.fv b, y ≠ x → y ∈ W2.fv (.let_ l x ann a b) := fun y hy hyx => by
    simp only [W2.fv, List.mem_append, List.mem_filter]
    exact Or.inr ⟨hy, bne_iff_ne.mpr hyx⟩
  have hvb : Vis ((x, W2.bindE oa.ty oa.os) :: oa.ctx) (false :: mk) b := by
    intro y hy
    by_cases hxy : x = y
    · subst hxy
      refine ⟨by simp [maskOf], fun u hu => ?_, fun T kd o hu => ?_, fun _ r hu => ?_⟩
      all_goals simp only [W2.Ctx.find, beq_self_eq_true, ite_true, Option.some.injEq] at hu
      · unfold W2.bindE at hu; split at hu <;> cases hu
      · unfold W2.bindE at hu; split at hu
        · cases hu
        · injection hu with h1; rw [h1] at htwa; simp [W4.tyW4, W2.tyW2] at htwa
      · unfold W2.bindE at hu; split at hu
        · cases hu; show W2.isMutRef oa.ty = false
          cases h' : oa.ty <;> simp_all [W2.isMutRef, W4.tyW4, W2.tyW2]
        · cases hu
    · have hxy' : (x == y) = false := by simpa using hxy
      obtain ⟨h1, h2, h3, h4⟩ := hv y (hfb y hy (Ne.symm hxy))
      refine ⟨by simp only [maskOf, hxy']; rw [seq_maskOf_gle mk y hgle]; exact h1, fun u hu => ?_,
        fun T kd o hu => ?_, fun hd r hu => ?_⟩
      · simp only [W2.Ctx.find, hxy'] at hu
        exact h2 u (seq_held_find_gle hgle hu)
      · simp only [W2.Ctx.find, hxy'] at hu
        obtain ⟨o', h'⟩ := seq_loc_find_gle hgle hu
        exact h3 T kd o' h'
      · simp only [W2.Ctx.find, hxy'] at hu
        obtain ⟨r', h', hm⟩ := ref_find_gle_mu hgle hu
        rw [← hm]
        exact h4 (by simp only [Check.nonDerefNames]; exact List.mem_append_right _ hd) r' h'
  have hgib : GImm (seqDecl s3 x (CTy.of oa.ty) l ia.origins ia.owner)
      ((x, W2.bindE oa.ty oa.os) :: oa.ctx) (false :: mk) (hasGuard b) (bfree b)
      (Check.takesPayload b) := by
    -- G2 (a): `MaskCl.push` over `chk_maskCl` of `a` (the bound value's origins `ValCl`)
    have hma := chk_maskCl hi.frag.frag a ha (CorrN.len hi.corr)
      (hv.sub fun y hy => by simp only [W2.fv, List.mem_append]; exact .inl hy) hgi.1 hoa
    refine ⟨MaskCl.push hma.1 (CorrN.len hi3.corr) fun r hr => ?_, fun ⟨hg, hc⟩ => ?_, fun g => ?_,
      fun h => NoSelfFin.bindE ((hgi.2.2.2 (h.imp (fun hb => by simp [hasGuard, hb]) fun g => by
        change s3.ctx.guards ≠ [] at g; rw [hpa.ctl.guards] at g; exact g)).gle
          (KW.Soundness.chk_gle a hoa))⟩
    · unfold W2.bindE at hr; split at hr
      · cases hr; exact hma.2.1
      · cases hr
    rotate_left
    · change s3.ctx.guards ≠ [] at g; rw [hpa.ctl.guards] at g
      have := hgi.2.2.1 g; simp_all [Check.takesPayload, Check.takesPayload.go]
    have hg' : (hasGuard (.let_ l x ann a b) = true ∨
        s.ctx.guards ≠ []) ∧ s.ctx.clause ≠ none := by
      refine ⟨?_, ?_⟩
      · rcases hg with h | h
        · exact .inl (by simp [hasGuard, h])
        · refine .inr ?_
          change s3.ctx.guards ≠ [] at h
          rwa [hpa.ctl.guards] at h
      · change s3.ctx.clause ≠ none at hc
        rwa [hpa.ctl.clause] at hc
    obtain ⟨hbf, himm⟩ := hgi.2.1 hg'
    simp only [bfree, Bool.and_eq_true] at hbf
    obtain ⟨hc1, hc2, -⟩ := hi.chkImm ha hbf.1 himm hi.corr.instIn hoa
    refine ⟨hbf.2, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · unfold W2.bindE; split
      · exact .inr (.inl ⟨_, rfl, hc2⟩)
      · exact .inl rfl
    · exact hc1 e he
  refine qs_mono (hC b _ hkb _ ((x, W2.bindE oa.ty oa.os) :: oa.ctx) cm (false :: mk) hb hsynb haib
    hvb hasg hgib hiD ((hgh.ctl hpa.ctl hgle (Nat.le_refl _)).decl hx hgf))
    fun bi s7 ⟨ob, hob, hpb, hab⟩ => ⟨hpb.ctl.scopes, fun s8 hs8 hmd hno hq => ?_⟩
  obtain ⟨hgo, harr⟩ := Soundness.chk_gle' (p := p) (C := C) b hob
  obtain ⟨e', rest, hctx, hge⟩ : ∃ e' rest, ob.ctx = (x, e') :: rest ∧
      Soundness.Entry.GLe p e' (W2.bindE oa.ty oa.os) := by
    revert hgo
    cases ob.ctx with
    | nil => intro h; exact absurd h id
    | cons e rest =>
      obtain ⟨y, e⟩ := e
      intro h; obtain ⟨rfl, h2, -⟩ := h; exact ⟨e, rest, rfl, h2⟩
  have hbD : binds (seqDecl s3 x (CTy.of oa.ty) l ia.origins ia.owner).ctx =
      (x, .loc s3.ctx.locals.size) :: binds s3.ctx := seqDecl_binds
  have hw3 := hi3.winv
  have hne : ∀ j ∈ locIds (binds s3.ctx), j ≠ s3.ctx.locals.size := fun j hj e => by
    have := hw3.bindSz j hj; omega
  have hid : s3.ctx.locals.size ∉ locIds (binds s3.ctx) := fun h => hne _ h rfl
  -- the local's scope ends: a W₂ local dropped or kept unowned, or a borrow
  have hle : W2.letEnds p oa.ty ob.ty e' = true := by
    unfold W2.bindE at hge
    split at hge
    · rename_i hr
      cases e' with
      | ref r' =>
        simp only [Soundness.Entry.GLe, Soundness.Entry.RefGLe] at hge
        simp [W2.letEnds, hge.1, hr]
      | _ => simp [Soundness.Entry.GLe] at hge
    rename_i hr
    have htw2 := tyW2_of_tyW4 htwa (by simpa using hr)
    cases e' with
    | loc u own =>
      obtain ⟨rfl, -⟩ := hge
      have hmdf : ob.ty = .never ∨ (own && W2.md p oa.ty) = false := by
        by_cases hnb : ob.ty = .never
        · exact Or.inl hnb
        · right
          obtain ⟨c1, c2, c3, -⟩ := hpb.ok hnb
          have hbn : bi.ty ≠ .never := fun h => hnb (seq_of_never (c3.symm.trans h))
          obtain ⟨-, rfl⟩ := hs8.resolve_left fun h => hbn h.1
          rw [hbD, hctx] at c1
          have ho := (seq_corr_head c1 hx).2 _ _ rfl
          cases own
          · rfl
          · cases hmdt : W2.md p oa.ty
            · rfl
            · have hf := ho.2 hmdt rfl
              have := hmd c2 hf
              have hsz : s3.ctx.locals.size <
                  (seqDecl s3 x (CTy.of oa.ty) l ia.origins ia.owner).ctx.locals.size := by
                simp [seqDecl]
              rw [LocExt.getD hpb.ctl.locals hsz, seqDecl_getD_new, hpb.winv.prog] at this
              rw [md_of p _ (.inl htw2)] at hmdt
              simp only at this
              rw [this] at hmdt; cases hmdt
      have hon : W2.ownerNamed oa.ty ob.ty = false := by
        revert htw2; generalize oa.ty = u; cases u <;> simp [W2.tyW2, W2.ownerNamed]
      rcases hmdf with h | h
      · rw [h] at hon ⊢; simp [W2.letEnds, hon]
      · simp [W2.letEnds, h, hon]
    | _ => simp [Soundness.Entry.GLe] at hge
  -- the value names no level of the local: weir's quiet R-Escape (`hno`) through its φ
  have hval : ∀ o ∈ W2.tyOs ob.ty ob.os, ValNode o := fun o ho => by
    by_cases hnb : ob.ty = .never
    · rw [hnb] at ho; simp [W2.tyOs, W2.isRefTy] at ho
    · exact (hpb.ok hnb).2.2.2.1.2 o (tyOs_sub ho)
  have hvk : ∀ k, LvIn k (W2.tyOs ob.ty ob.os) → k < rest.length := by
    intro k hk
    by_cases hnb : ob.ty = .never
    · rw [hnb] at hk; simp [LvIn, W2.tyOs, W2.isRefTy] at hk
    · obtain ⟨-, -, -, -, c5⟩ := hpb.ok hnb
      obtain ⟨j, hj, hjo⟩ := c5.2.2.1 k hk
      rw [hbD, hctx] at hj
      have := nuOf_lt hj
      simp only [List.length_cons] at this
      rcases Nat.lt_or_ge k rest.length with h | h
      · exact h
      · obtain rfl : k = rest.length := by omega
        rw [nuOf_top hx] at hj
        cases hj
        exact absurd hjo hno
  have hosf : W2.Ctx.osFrom rest.length (W2.tyOs ob.ty ob.os) = false := by
    refine W2.Ctx.osFrom_eq_false.2 fun o ho m hm => ?_
    have hv := hval o ho
    cases o with
    | loc k =>
      simp only [W2.Node.lvl, Option.some.injEq] at hm
      subst hm
      exact hvk k (.inl ho)
    | variant k o =>
      cases o with
      | none =>
        simp only [W2.Node.lvl, Option.some.injEq] at hm
        subst hm
        exact hvk k (.inr ho)
      | some _ => simp_all [ValNode, W2.Node.lvl]
    | _ => simp_all [ValNode, W2.Node.lvl]
  -- the context at the scope end: pruned, exempt in the enclosing block (`corr_pop_prune`)
  have hok : ob.ty ≠ .never →
      CorrX p (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size)
        (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size).flow
        (Guarded (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size))
        (Ex s3.ctx.block (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size)
          (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size).flow) cm (binds s3.ctx) (W2.Ctx.prune rest) mk ∧
      PhiVal (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size) (nuOf (binds s3.ctx) (W2.Ctx.prune rest))
        bi.origins ob.ty (W2.tyOs ob.ty ob.os) := by
    intro hn
    obtain ⟨c1, -, c3, -, c5⟩ := hpb.ok hn
    have hbn : bi.ty ≠ .never := fun h => hn (seq_of_never (c3.symm.trans h))
    obtain ⟨-, rfl⟩ := hs8.resolve_left fun h => hbn h.1
    rw [hbD, hctx] at c1 c5
    have hsc : s8.ctx.scopes = [(x, .loc s3.ctx.locals.size)] :: s3.ctx.scopes := hpb.ctl.scopes
    have hbs8 : binds s8.ctx = (x, .loc s3.ctx.locals.size) :: binds s3.ctx := by
      unfold binds; rw [hsc]; simp
    have hq' : ∀ h ∈ locIds (binds s3.ctx), (s3.ctx.block ++ [s3.ctx.locals.size]).contains h = false →
        s3.ctx.locals.size ∉ s8.flow.orig h :=
      fun h hh hc => hq h (locIds_scopeIds (by rw [hbs8]; exact List.mem_cons_of_mem _ hh)) hc
    have hcp := corr_pop_prune (s' := seqEnd s8 s3.ctx.scopes s3.ctx.locals.size)
      (f' := (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size).flow) c1 hx hi3.noself hbs8 rfl
      (fun _ => rfl) hid hq'
    refine ⟨corr_G (fun _ h => h) (corr_flow_other (CorrN.X_mono
      (fun _ h => h.imp_right fun hd => DeadH.seqLocals (s := s8) rfl (hd.set_false s3.ctx.locals.size)
        fun _ _ hj => seqEnd_unbound hbs8 hj)
      (corr_ctx (s := s8) rfl rfl rfl hcp))
      (fun j hj => by
        show (s8.flow.set _ false).get j = _
        rw [Flow.get_set, ite_eq_right (hne j hj)]) (fun _ _ _ h => h)
      fun _ _ h => h.unset s3.ctx.locals.size), ?_⟩
    refine ((c5.of_sub fun _ hm => tyOs_sub hm).nu fun k hk => ?_).of_ctx rfl rfl
    rw [nuOf_prune, nuOf_cons_lt hx (hvk k (hk.sub fun _ h => tyOs_sub h))]
  have hpop := seq_let_popE (ie := ia.eff.join bi.eff) (bos := W2.tyOs ob.ty ob.os)
    (E1 := s3.ctx.block) (Γo := W2.Ctx.prune rest)
    hi3 hx hpb hs8 hctx harr (effLe_join_right _ _) (fun _ hn => tyOs_sub hn)
    (by unfold W2.bindE; split
        · exact .inr ⟨_, rfl⟩
        · exact .inl ⟨_, _, rfl⟩) hok
  have hng2 : noGuard (.let_ l x ann a b) = true → noGuard b = true := fun h => by
    simp only [noGuard, Bool.and_eq_true] at h; exact h.2
  obtain ⟨tyb, ctxb, arrb, osb⟩ := ob
  simp only at hctx hle hosf
  subst hctx
  refine ⟨⟨tyb, W2.Ctx.prune rest, oa.arr ++ arrb.map W2.Arr.tail, W2.tyOs tyb osb⟩, ?_, ?_, ?_⟩
  · simp only [W2.chk, hoa, hna, ite_false, hann, Bool.false_eq_true, hob]
    simp [hle, hosf]
  · rw [← hblk]
    exact PostE.cat hi hpa (SeqEq.refl s3) hpop hgle rfl rfl
      (fun hn => let ⟨_, _, c3, c4, c5⟩ := hpop.ok hn; ⟨hn, c3, c4, by rw [← hb3]; exact c5⟩)
      (effLe_join_left _ _) (EffLe.refl _)
  · intro h
    refine seq_arrOk_cat (haa h) hpa.ctl ?_
    intro r hr u hu hwu
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    obtain ⟨t, h1, _⟩ := hpb.eff r' hr'
    exact seq_abortFree_tail (hab (hng2 h) r' hr' u (seqDecl_aLv' (seqDecl_nameLv hx h1).2 hu) hwu)

/-- A quiet `expectTy (CTy.of u) (CTy.of t)` of W₄ types, `t` not `!`: they agree. -/
theorem seq_expect_of4 {t u : Ty} (ht : W4.tyW4 t = true) (hu : W4.tyW4 u = true)
    (h : CTy.of t = .never ∨ CTy.of t = .fresh ∨ (CTy.of u).hasErr = true ∨
      (CTy.of t).hasErr = true ∨ (CTy.of u).same (CTy.of t) = true) : u = t := by
  rcases h with h | h | h | h | h
  · cases t <;> simp [W4.tyW4, W2.tyW2, CTy.of] at ht h
  · cases t <;> simp [CTy.of] at h
  · rw [CTy.of_hasErr] at h; cases h
  · rw [CTy.of_hasErr] at h; cases h
  · exact unit_same4 ht hu h

set_option maxHeartbeats 4000000 in
/-- `let x = a; b` (plan §4.1): exempt in the enclosing `let` chain's block, where the scope end's
`prune` may kill a holder of the chain (`seq_let_live`). -/
theorem simK_let (hE : SimE p C n) (hC : SimC p C n) (hCC : CtlC p n) (hGE : GoodE p C n)
    (hGC : GoodC p C n) (hFE : FrE p n) : ∀ (l : Nat) (x : String) (ann : Option Ty) (a b : Expr),
      3 * wd (.let_ l x ann a b) < n + 2 →
      SimAtE p C (Check.chkKind (n + 1)) (.let_ l x ann a b) (n + 1 + 1 - 3 * wd (.let_ l x ann a b))
        fun s => s.ctx.block := by
  intro l x ann a b hk s Γ cm mk hw hsyn hai hv hasg hgi hi hgh
  simp only [W4.argsIn, Bool.and_eq_true] at hai
  show QS _ s (SeqSimPostE p C s Γ cm mk s.ctx.block (.let_ l x ann a b))
  have hm := hi.mute
  have hprog : Check.usesMut s.prog = false := hi.winv.prog ▸ hi.winv.mutFree.prog
  have hka : 3 * wd a < n := by simp only [wd] at hk; omega
  have hkb : 3 * wd b + 1 < n := by simp only [wd] at hk; omega
  simp only [codeS1, Bool.and_eq_true] at hw
  have hsyn' := hsyn
  simp only [synOK, Bool.and_eq_true] at hsyn'
  have hx : x ≠ "self" := by simpa using hsyn'.1.1
  have hfa : ∀ y ∈ W2.fv a, y ∈ W2.fv (.let_ l x ann a b) := fun y hy => by
    simp only [W2.fv, List.mem_append]; exact Or.inl hy
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  simp -zeta only [Check.letAnn_free hprog, Check.brandOwner_free hprog,
    Check.letRegionEnd_free hprog, pure_bind, bind_assoc]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLaterB (fr_chkExpr' _ _) fun s1 h1 hb1 => qs_mono (qs_and (qs_and (qs_and
      (hE a hka s1 Γ cm mk hw.1.1.2 hsyn'.1.2 hai.1
        (hv.sub hfa) (hasg.sub fun y hy => by simp only [asgs]; exact List.mem_append_left _ hy)
        ((hgi.sub (fun h => by simp [hasGuard, h])
          (fun h => by simp_all [bfree])
          (fun h => by simp_all [Check.takesPayload, Check.takesPayload.go])).st h1.guards
          h1.clause)
        (h1.inv hi) (hgh.ctlS h1.ctl (by gfuel)))
      (hGE a hka s1 (W2.ctxScope Γ) hw.1.1.2 hsyn'.1.2 (h1.winv hi.winv)
        (GSyn.mk' h1.guards hsyn'.1.2 hgh.nt) (h1.glob hi.glob)
        (h1.capScope hi.capScope) (h1.bindTy hi.bindTy)))
      (hFE a s1 hw.1.1.2 (h1.winv hi.winv) (GSyn.mk' h1.guards hsyn'.1.2 hgh.nt)))
      (qs_chkExpr_block (by omega)))
      fun ia s2 ⟨⟨⟨⟨oa, hoa, hpa, haa⟩, hnea⟩, hfa2⟩, hb2⟩ s3 h3 hb3 hm3 _ => ?_)
  have hblk : s3.ctx.block = s.ctx.block := hb3.trans (hb2.trans hb1)
  have hpa' : Post p C s Γ cm mk oa ia s3 := (PostE.pre h1 hpa).post h3
  have hfa' : FrLive s → FrLive s3 := fun h =>
    FrLive.ctx h3.frame h3.flow h3.aborted (hfa2 (FrLive.ctx h1.frame h1.flow h1.aborted h))
  have hm3' : s3.mute = 0 := hm3.trans hm
  have haa' : noGuard (.let_ l x ann a b) = true → SeqArrOk p s oa.arr := fun h =>
    seq_arrOk_pre (h1.ctl (p := p)) (haa (by simp only [noGuard, Bool.and_eq_true] at h; exact h.1))
  have hasgb : AsgOK ((x, W2.bindE oa.ty oa.os) :: oa.ctx) b :=
    AsgOK.let_ hi.frag.frag x hoa hw.1.1.2 hai.1 hi.corr.bnd hw.2
      (hasg.sub fun y hy => by simp only [asgs]; exact List.mem_append_right _ hy)
  have hstrict : ∀ {t : CTy}, SeqLetK n x l b ia t s3 (SeqSimPost p C s Γ cm mk (.let_ l x ann a b)) →
      SeqLetK n x l b ia t s3 (SeqSimPostE p C s Γ cm mk s.ctx.block (.let_ l x ann a b)) :=
    fun h s3' hs3' => qs_mono (h s3' hs3') fun _ _ ⟨hsc, hk⟩ =>
      ⟨hsc, fun s8 hs8 hmd => let ⟨o, h1, h2, h3⟩ := hk s8 hs8 hmd; ⟨o, h1, PostE.toE h2, h3⟩⟩
  by_cases hna : oa.ty = .never
  · cases ann with
    | none =>
      dsimp only
      refine seq_qs_ifErr hm3' (by fr_tac) fun _ => ?_
      exact seq_qs_letRest hm3' hpa'.winv.mutFree.muts (hstrict (seq_let_never hCC hGC hkb hw.1.2
        hsyn'.2 hgh.nt hx hnea hi hpa' hna hoa haa'))
    | some want =>
      dsimp only
      refine seq_qs_ifErr hm3' (by fr_tac) fun _ => ?_
      refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
        (qs_mono (qs_expectTy hm3') fun _ s4 ⟨hs4, _⟩ _ _ => ?_)
      subst hs4
      exact seq_qs_letRest hm3' hpa'.winv.mutFree.muts (hstrict (seq_let_never hCC hGC hkb hw.1.2
        hsyn'.2 hgh.nt hx (CTy.of_hasErr want) hi hpa' hna hoa haa'))
  · obtain ⟨-, -, htya, htwa, -⟩ := hpa'.ok hna
    cases ann with
    | none =>
      dsimp only
      refine seq_qs_ifErr hm3' (by fr_tac) fun _ => ?_
      exact seq_qs_letRestQ hm3' hpa'.winv.mutFree.muts (seq_let_live hC hkb hw.1.1.2 hw.1.2
        hsyn'.2 hai.2 hx htya rfl hi hpa' hfa' hna hoa haa' hv hasgb hgh (by gfuel) hgi hblk)
    | some want =>
      dsimp only
      refine seq_qs_ifErr hm3' (by fr_tac) fun _ => ?_
      refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
        (qs_mono (qs_expectTy hm3') fun _ s4 ⟨hs4, hc⟩ _ _ => ?_)
      subst hs4
      rw [htya] at hc
      have hwe : want = oa.ty := seq_expect_of4 htwa.1 (by simpa using hw.1.1.1) hc
      subst hwe
      exact seq_qs_letRestQ hm3' hpa'.winv.mutFree.muts (seq_let_live hC hkb hw.1.1.2 hw.1.2
        hsyn'.2 hai.2 hx rfl (by simp) hi hpa' hfa' hna hoa haa' hv hasgb hgh (by gfuel) hgi hblk)

end
end KW.Refine
