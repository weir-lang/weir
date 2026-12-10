/-
Step 5a's scaffold under pushes and pops (w4-kernel.md §7; decisions W4g-1, W4g-2): a rooted
borrow is rooted in a level its origins name, below the context's length, so popping keeps it
(`RealW.uncons`, `ValW.uncons`) and pushing on a context without dangling borrows (`Ctx.Bnd`)
keeps it (`cellRooted_cons`, `ValW.cons`).
-/
module

public import KW.Soundness.Bnd

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert}

/-! ## Pushing and popping locals -/

private theorem entTy_cons_lt {x : String} {e : Entry} {Γ : Ctx} {n : Nat} (h : n < Γ.length) :
    Ctx.entTy ((x, e) :: Γ) n = Ctx.entTy Γ n := by
  unfold Ctx.entTy; rw [Ctx.ent_cons, ite_eq_left h]

theorem param_cons_lt {x : String} {e : Entry} {Γ : Ctx} {n : Nat} (h : n < Γ.length) :
    Ctx.param ((x, e) :: Γ) n = Γ.param n := by
  unfold Ctx.param; rw [Ctx.ent_cons, ite_eq_left h]

theorem envInst_cons_lt {y : String} {b : Bind} {env : Env} {n : Nat} (h : n < env.length) :
    envInst ((y, b) :: env) n = envInst env n := by
  unfold envInst; rw [envAt_cons, ite_eq_left h]

/-- A level below a push stands for the same instance's state (5c-op-c). -/
theorem stRoot_cons_iff {σ : Store} {Γ : Ctx} {env : Env} {x y : String} {e : Entry} {b : Bind}
    {m j : Nat} (hl : Γ.length = env.length) (hm : m < Γ.length) :
    StRoot σ ((x, e) :: Γ) ((y, b) :: env) m j ↔ StRoot σ Γ env m j := by
  unfold StRoot; rw [envInst_cons_lt (hl ▸ hm), param_cons_lt hm]

private theorem locRooted_uncons {σ : Store} {Γ : Ctx} {env : Env} {x y : String} {e : Entry}
    {b : Bind} {l : Loc} {u : Ty} {os : List Node} (hl : Γ.length = env.length)
    (hb : OsBnd Γ.length os) (h : LocRooted p σ ((x, e) :: Γ) ((y, b) :: env) l u os) :
    LocRooted p σ Γ env l u os := by
  rcases h with ⟨m, c, hm, h1, h2, h3, h4, h5⟩ | ⟨m, i, hn, own, f, hm, h1, h2, h3, h4, h5⟩ |
    ⟨m, j, f, hm, h1, h2, h3, h4⟩ | ⟨m, c, x', j, en, hm, h1, h2, h3, h4⟩ |
    ⟨m, i, hn, own, f, x', j, en, hm, h1, h2, h3, h4⟩
  · have hmL : m < Γ.length := hb _ hm m rfl
    refine .inl ⟨m, c, hm, ?_, h2, ?_, h4, fun r hr => h5 r ?_⟩
    · rwa [envAt_cons, ite_eq_left (hl ▸ hmL)] at h1
    · rwa [entTy_cons_lt hmL] at h3
    · rw [Ctx.ent_cons, ite_eq_left hmL]; exact hr
  · have hmL : m < Γ.length := hb _ hm.1 m rfl
    refine .inr (.inl ⟨m, i, hn, own, f, hm, ?_, h2, ?_, h4, h5⟩)
    · rwa [envAt_cons, ite_eq_left (hl ▸ hmL)] at h1
    · rwa [Ctx.ent_cons, ite_eq_left hmL] at h3
  · have hmL : m < Γ.length := hb _ hm m rfl
    exact .inr (.inr (.inl ⟨m, j, f, hm, (stRoot_cons_iff hl hmL).mp h1, h2, h3, h4⟩))
  · have hmL : m < Γ.length := hb _ hm.1 m rfl
    refine .inr (.inr (.inr (.inl ⟨m, c, x', j, en, hm, ?_, h2, ?_, h4⟩)))
    · rwa [envAt_cons, ite_eq_left (hl ▸ hmL)] at h1
    · rwa [entTy_cons_lt hmL] at h3
  · have hmL : m < Γ.length := hb _ hm.1 m rfl
    refine .inr (.inr (.inr (.inr ⟨m, i, hn, own, f, x', j, en, hm, ?_, h2, ?_, h4⟩)))
    · rwa [envAt_cons, ite_eq_left (hl ▸ hmL)] at h1
    · rwa [Ctx.ent_cons, ite_eq_left hmL] at h3

private theorem locRooted_cons {σ : Store} {Γ : Ctx} {env : Env} {x y : String} {e : Entry}
    {b : Bind} {l : Loc} {u : Ty} {os : List Node} (hl : Γ.length = env.length)
    (hb : OsBnd Γ.length os) (h : LocRooted p σ Γ env l u os) :
    LocRooted p σ ((x, e) :: Γ) ((y, b) :: env) l u os := by
  rcases h with ⟨m, c, hm, h1, h2, h3, h4, h5⟩ | ⟨m, i, hn, own, f, hm, h1, h2, h3, h4, h5⟩ |
    ⟨m, j, f, hm, h1, h2, h3, h4⟩ | ⟨m, c, x', j, en, hm, h1, h2, h3, h4⟩ |
    ⟨m, i, hn, own, f, x', j, en, hm, h1, h2, h3, h4⟩
  · have hmL : m < Γ.length := hb _ hm m rfl
    refine .inl ⟨m, c, hm, ?_, h2, ?_, h4, fun r hr => h5 r ?_⟩
    · rw [envAt_cons, ite_eq_left (hl ▸ hmL)]; exact h1
    · rw [entTy_cons_lt hmL]; exact h3
    · rwa [Ctx.ent_cons, ite_eq_left hmL] at hr
  · have hmL : m < Γ.length := hb _ hm.1 m rfl
    refine .inr (.inl ⟨m, i, hn, own, f, hm, ?_, h2, ?_, h4, h5⟩)
    · rw [envAt_cons, ite_eq_left (hl ▸ hmL)]; exact h1
    · rw [Ctx.ent_cons, ite_eq_left hmL]; exact h3
  · have hmL : m < Γ.length := hb _ hm m rfl
    exact .inr (.inr (.inl ⟨m, j, f, hm, (stRoot_cons_iff hl hmL).mpr h1, h2, h3, h4⟩))
  · have hmL : m < Γ.length := hb _ hm.1 m rfl
    refine .inr (.inr (.inr (.inl ⟨m, c, x', j, en, hm, ?_, h2, ?_, h4⟩)))
    · rw [envAt_cons, ite_eq_left (hl ▸ hmL)]; exact h1
    · rw [entTy_cons_lt hmL]; exact h3
  · have hmL : m < Γ.length := hb _ hm.1 m rfl
    refine .inr (.inr (.inr (.inr ⟨m, i, hn, own, f, x', j, en, hm, ?_, h2, ?_, h4⟩)))
    · rw [envAt_cons, ite_eq_left (hl ▸ hmL)]; exact h1
    · rw [Ctx.ent_cons, ite_eq_left hmL]; exact h3

private theorem osLive_cons {Γ : Ctx} {x : String} {e : Entry} {os : List Node}
    (hlive : OsLive Γ.length os) : OsLive ((x, e) :: Γ).length os :=
  ⟨hlive.1, fun o ho m hm => by have := hlive.2 o ho m hm; simp only [List.length_cons]; omega⟩

private theorem valRooted_uncons {σ : Store} {Γ : Ctx} {env : Env} {x y : String} {e : Entry}
    {b : Bind} {v : Value} {t : Ty} {os : List Node} (hl : Γ.length = env.length)
    (h : ValRooted p σ ((x, e) :: Γ) ((y, b) :: env) v t os) : ValRooted p σ Γ env v t os :=
  fun l ep u _ hv ht hlive => (h l ep u hv ht (osLive_cons hlive)).imp
    (locRooted_uncons hl hlive.2) id

private theorem valExt_uncons {σ : Store} {w : Nat} {Γ : Ctx} {env : Env} {x y : String}
    {e : Entry} {b : Bind} {v : Value} {t : Ty} {os : List Node} (hl : Γ.length = env.length)
    (h : ValExt p σ w ((x, e) :: Γ) ((y, b) :: env) v t os) : ValExt p σ w Γ env v t os :=
  fun l ep u _ hv ht hlive => (h l ep u hv ht (osLive_cons hlive)).imp
    (locRooted_uncons hl hlive.2) id

private theorem valRooted_cons {σ : Store} {Γ : Ctx} {env : Env} {x y : String} {e : Entry}
    {b : Bind} {v : Value} {t : Ty} {os : List Node} (hl : Γ.length = env.length)
    (hb : OsBnd Γ.length os) (h : ValRooted p σ Γ env v t os) :
    ValRooted p σ ((x, e) :: Γ) ((y, b) :: env) v t os :=
  fun l ep u _ hv ht hlive => (h l ep u hv ht ⟨hlive.1, hb⟩).imp (locRooted_cons hl hb) id

theorem valExt_cons {σ : Store} {w : Nat} {Γ : Ctx} {env : Env} {x y : String} {e : Entry}
    {b : Bind} {v : Value} {t : Ty} {os : List Node} (hl : Γ.length = env.length)
    (hb : OsBnd Γ.length os) (h : ValExt p σ w Γ env v t os) :
    ValExt p σ w ((x, e) :: Γ) ((y, b) :: env) v t os :=
  fun l ep u _ hv ht hlive => (h l ep u hv ht ⟨hlive.1, hb⟩).imp (locRooted_cons hl hb) id

theorem OsLive.mono {L L' : Nat} {os : List Node} (h : OsLive L os) (hle : L ≤ L') : OsLive L' os :=
  ⟨h.1, fun o ho m hm => Nat.lt_of_lt_of_le (h.2 o ho m hm) hle⟩

/-- Popping a local keeps what the context below is realized by. -/
theorem RealW.uncons {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} {x y : String} {e : Entry}
    {b : Bind} (h : RealW p C σ ((x, e) :: Γ) ((y, b) :: env) w) (hb : ∀ j, b ≠ .selfInst j) :
    RealW p C σ Γ env w := by
  have hr := h.real.2.2
  have hl := real_length hr
  have hc := h.rooted
  have hent : ∀ n a, Γ.ent n = some a →
      Ctx.ent ((x, e) :: Γ) n = some a ∧ envAt ((y, b) :: env) n = envAt env n := fun n a hn => by
    have := Ctx.ent_lt hn
    exact ⟨by rw [Ctx.ent_cons, ite_eq_left this, hn], by rw [envAt_cons, ite_eq_left (hl ▸ this)]⟩
  refine RealW.mk' hr ⟨fun n r c cell v hn hce hcell hv => ?_, fun n a t hn => ?_,
    fun n r c cell v hn hmu hlv hce hcell hv => ?_, fun n a t c hn ha ht hce => ?_,
    fun n r c cell v hn hmu' hlv hce hcell hv => ?_, fun n r c cell v hn hmu' hlv hce hcell hv => ?_,
    fun n r c cell v hn hmu hce hcell hv => ?_,
    fun m hn i he hb n c hce => ?_, fun k hn fs x' l c he hs hfb hk hlc hen => ?_,
    fun n ie ls i he hrs hn j hj => ?_, fun n ie i he hn => ?_, fun hst n c hce => ?_,
    hc.cover.uncons hl, fun m m' hn hn' own own' hm hm' =>
      hc.selfU m m' hn hn' own own' (hent m _ hm).1 (hent m' _ hm').1, hc.pres.uncons hl hb⟩
    (fun n r c cell v hn hce hcell hv => by
      obtain ⟨h1, h2⟩ := hent n _ hn
      exact valExt_uncons hl (h.ext n r c cell v h1 (h2.trans hce) hcell hv))
  · obtain ⟨h1, h2⟩ := hent n _ hn
    exact valRooted_uncons hl (hc.val n r c cell v h1 (h2.trans hce) hcell hv)
  · exact hc.refTy n a t (hent n a hn).1
  · obtain ⟨h1, h2⟩ := hent n _ hn
    obtain ⟨m, c', ep, hmn, hm, hv'⟩ :=
      hc.mu n r c cell v h1 hmu (hlv.mono (by simp)) (h2.trans hce) hcell hv
    have hnL := Ctx.ent_lt hn
    refine ⟨m, c', ep, hmn, ?_, hv'⟩
    rwa [envAt_cons, ite_eq_left (by rw [← hl]; omega)] at hm
  · obtain ⟨h1, h2⟩ := hent n a hn
    exact hc.copy n a t c h1 ha ht (h2.trans hce)
  · obtain ⟨h1, h2⟩ := hent n _ hn
    exact hc.epoch n r c cell v h1 hmu' (hlv.mono (by simp)) (h2.trans hce) hcell hv
  · obtain ⟨h1, h2⟩ := hent n _ hn
    exact hc.muVar n r c cell v h1 hmu' (hlv.mono (by simp)) (h2.trans hce) hcell hv
  · obtain ⟨h1, h2⟩ := hent n _ hn
    exact hc.muInst n r c cell v h1 hmu (h2.trans hce) hcell hv
  · obtain ⟨h1, h2⟩ := hent m _ he
    have hn' : envAt ((y, b) :: env) n = envAt env n := by
      rw [envAt_cons, ite_eq_left (envAt_lt hce)]
    exact hc.free m hn i h1 (h2.trans hb) n c (hn'.trans hce)
  · obtain ⟨h1, h2⟩ := hent k _ he
    have hl' : envAt ((y, b) :: env) l = envAt env l := by
      rw [envAt_cons, ite_eq_left (envAt_lt hlc)]
    obtain ⟨ie, hie, hk'⟩ := hc.fin k hn fs x' l c h1 hs hfb (h2.trans hk) (hl'.trans hlc) hen
    refine ⟨ie, ?_, hk'⟩
    have hlt : l < Γ.length := by rw [hl]; exact envAt_lt hlc
    rwa [Ctx.ent_cons, ite_eq_left hlt] at hie
  · have hnL := Ctx.ent_lt he
    obtain ⟨h1, -⟩ := hent n _ he
    rcases hc.reach n ie ls i h1 hrs (by rwa [envInst_cons_lt (hl ▸ hnL)]) j hj with h | ⟨l, hl', hln, hs⟩
    · exact .inl h
    · exact .inr ⟨l, hl', hln, (stRoot_cons_iff hl (Nat.lt_trans hln hnL)).mp hs⟩
  · have hnL := Ctx.ent_lt he
    exact hc.res n ie i (hent n _ he).1 (by rwa [envInst_cons_lt (hl ▸ hnL)])
  · have hlt : n < Γ.length := by rw [hl]; exact envAt_lt hce
    have hn' : envAt ((y, b) :: env) n = envAt env n := by
      rw [envAt_cons, ite_eq_left (envAt_lt hce)]
    obtain ⟨ie, hie⟩ := hc.capI hst n c (hn'.trans hce)
    refine ⟨ie, ?_⟩
    rwa [Ctx.ent_cons, ite_eq_left hlt] at hie

/-- `MutW` from its rooting (`ValExt`) in a realized context, given its whole-cell shape where its
origins are live. -/
theorem MutW.of_ext {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} {v : Value} {u : Ty}
    {os : List Node} (hr : RealW p C σ Γ env w) (hv : VTy p σ v (.ref u))
    (hx : ValExt p σ w Γ env v (.ref u) os) (hi : InstsRoot v) (hpay : payloadW2 u = true)
    (hcl : OsLive Γ.length os → ∃ m c ep, m < Γ.length ∧ envAt env m = some (.cell c) ∧
      v = .ref (.cell c) ep true) : MutW p σ Γ env w v u os :=
  ⟨hv, refReal_of_rooted hr.real hr.rooted hx (fun hl => by
    obtain ⟨-, c, ep, -, -, rfl⟩ := hcl hl
    exact ⟨(by intro i f ep' wr h; cases h), (by intro c' x j ep' wr h; cases h),
      (by intro i f x j ep' wr h; cases h), hi⟩), hx, hx.rooted, hi, hcl, hpay⟩

theorem ValW.uncons {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} {x y : String} {e : Entry}
    {b : Bind} {v : Value} {t : Ty} {os : List Node} (hr : RealW p C σ Γ env w)
    (h : ValW p σ ((x, e) :: Γ) ((y, b) :: env) w v t os) : ValW p σ Γ env w v t os := by
  have hl := real_length hr.real
  have hx := valExt_uncons hl h.ext
  refine ValW.mkMut h.vty hx (fun hl hm => h.epoch (hl.mono (by simp)) hm) hr fun u ht => ?_
  obtain ⟨hvt, -, hvx, -, hir, hcl, hpay⟩ := h.wr u ht
  refine MutW.of_ext hr hvt (valExt_uncons hl hvx) hir hpay fun hlv => ?_
  -- the borrowed local is one the live origins name, so not the popped one
  obtain ⟨-, c, ep, -, -, rfl⟩ := hcl (osLive_cons hlv)
  rcases valExt_uncons hl hvx (.cell c) ep u rfl rfl hlv with
    (⟨m', c', -, h1, h2, -⟩ | ⟨_, _, _, _, _, -, -, h2, -⟩ | ⟨_, _, _, -, -, h2, -⟩ |
      ⟨_, _, _, _, _, -, -, h2, -⟩ | ⟨_, _, _, _, _, _, _, _, -, -, h2, -⟩) | ⟨-, hx'⟩ |
    ⟨⟨-, -, ⟨_, _, _, h2⟩, -⟩, -⟩
  · cases h2; exact ⟨m', c, ep, by rw [hl]; exact envAt_lt h1, h1, rfl⟩
  · cases h2
  · cases h2
  · cases h2
  · cases h2
  · rcases extR_ref hx' with ⟨-, -, -, -, -, -, hf, -⟩ | ⟨_, _, _, h2, -⟩
    · exact absurd rfl (hf.1 _ _)
    · cases h2
  · cases h2

/-- Pushing a local onto a context without dangling borrows (`Ctx.Bnd`): a borrow it holds is
rooted in the context below with origins naming its levels, at its instance's entry count; a
capability it binds enters no clause `self` of the context and is bound where no borrowing
`finally`'s `self` is (5b-fin: such a `finally` runs no `with`); and it is no `self`. A writing
entry holds, while its origins are live, a payload borrow (a `match &mut` binder) or a whole-cell
borrow of a scalar (`let r = &mut x`, decision 8120), recording no instance. -/
theorem cellRooted_cons {σ : Store} {Γ : Ctx} {env : Env} {x : String} {e : Entry} {b : Bind}
    (hc : CellRooted p σ Γ env) (hb : Ctx.Bnd Γ) (hl : Γ.length = env.length)
    (hval : ∀ r, e = .ref r → OsBnd Γ.length r.os ∧
      ∀ c cell v, b = .cell c → σ.cells[c]? = some cell → cell.val = some v →
        ValRooted p σ Γ env v r.ty r.os ∧
        (Node.stale ∉ r.os → (r.mu = false → EpochOK σ v) ∧ VarOK σ v) ∧
        (r.mu = true → InstsRoot v ∧ (Node.stale ∉ r.os → ∃ m c' ep, m < Γ.length ∧
          envAt env m = some (.cell c') ∧
          ((v = .ref (.cell c') ep true ∧ ∃ u, r.ty = .ref u ∧ payloadW2 u = true) ∨
            ∃ x j, v = .ref (.payload (.cell c') x j) ep true))))
    (hty : ∀ t, Entry.ty? e = some t → isRefTy t = true → ∃ r, e = .ref r)
    (hcopy : ∀ t c, Entry.ty? e = some t → copyTy p t = true → b = .cell c →
      ∃ cell, σ.cells[c]? = some cell ∧ cell.val.isSome = true)
    (hcap : ∀ c, b = .cap c → c < σ.insts.length ∧ ∀ m hn i, Γ.ent m = some (.selfS hn none) →
      envAt env m = some (.selfInst i) → ¬ Enters σ c i)
    (hcapF : ∀ c, b = .cap c → SelfOK p Γ (! ·))
    (hself : ∀ hn own, e ≠ .selfS hn own)
    (hreach : ∀ ie ls i, e = .inst ie → ie.reach = some ls → (b = .cap i ∨ b = .selfInst i) →
      ∀ j, Enters σ i j → j = i ∨ ∃ l ∈ ls, l < Γ.length ∧ StRoot σ Γ env l j)
    (hres : ∀ ie i, e = .inst ie → (b = .cap i ∨ b = .selfInst i) →
      ie.reach.isSome = ie.res.isSome ∧
        ∀ rs, ie.res = some rs → ∃ ce, σ.pairs i = some ce ∧ ce.results = rs)
    (hci : stateful p = true → ∀ c, b = .cap c → ∃ ie, e = .inst ie)
    (hcov : Cover p σ ((x, e) :: Γ) ((x, b) :: env))
    (hnew : ∀ i, (b = .cap i ∨ b = .selfInst i) → FinGuard p → ∀ x', Enters σ i x' →
      ¬ FinSelfOf ((x, e) :: Γ) ((x, b) :: env) x' → ClausePres p σ x') :
    CellRooted p σ ((x, e) :: Γ) ((x, b) :: env) := by
  have henv : ∀ n, envAt ((x, b) :: env) n =
      if n < Γ.length then envAt env n else if n = Γ.length then some b else none := fun n => by
    rw [envAt_cons, hl]
  refine ⟨fun n r c cell v hn hce hcell hv => ?_, fun n a t hn ha ht => ?_,
    fun n r c cell v hn hmu hlv hce hcell hv => ?_,
    fun n a t c hn ha ht hce => ?_, fun n r c cell v hn hmu' hlv hce hcell hv => ?_,
    fun n r c cell v hn hmu' hlv hce hcell hv => ?_,
    fun n r c cell v hn hmu hce hcell hv => ?_,
    fun m hn i he hb' n c hce => ?_, fun k hn fs x' l c he hs hfb hk hlc hen => ?_,
    fun n ie ls i he hrs hn j hj => ?_, fun n ie i he hn => ?_, fun hst n c hce => ?_, hcov,
    Ctx.SelfU.cons hc.selfU hself, hc.pres.cons hl hnew⟩
  · rw [Ctx.ent_cons] at hn
    rw [henv] at hce
    by_cases h1 : n < Γ.length
    · rw [ite_eq_left h1] at hn hce
      exact valRooted_cons hl (hb.1 n r hn) (hc.val n r c cell v hn hce hcell hv)
    · rw [ite_eq_right h1] at hn hce
      by_cases h2 : n = Γ.length
      · rw [ite_eq_left h2] at hn hce
        cases hn; cases hce
        obtain ⟨h3, h4⟩ := hval r rfl
        exact valRooted_cons hl h3 (h4 c cell v rfl hcell hv).1
      · rw [ite_eq_right h2] at hn; cases hn
  · rw [Ctx.ent_cons] at hn
    by_cases h1 : n < Γ.length
    · rw [ite_eq_left h1] at hn; exact hc.refTy n a t hn ha ht
    · rw [ite_eq_right h1] at hn
      by_cases h2 : n = Γ.length
      · rw [ite_eq_left h2] at hn; cases hn; exact hty t ha ht
      · rw [ite_eq_right h2] at hn; cases hn
  · rw [Ctx.ent_cons] at hn
    rw [henv] at hce
    by_cases h1 : n < Γ.length
    · rw [ite_eq_left h1] at hn hce
      obtain ⟨m, c', ep, hmn, hm, hv'⟩ := hc.mu n r c cell v hn hmu ⟨hlv.1, hb.1 n r hn⟩ hce hcell hv
      refine ⟨m, c', ep, hmn, ?_, hv'⟩
      rw [henv, ite_eq_left (by omega)]; exact hm
    · rw [ite_eq_right h1] at hn hce
      by_cases h2 : n = Γ.length
      · rw [ite_eq_left h2] at hn hce; cases hn; cases hce
        obtain ⟨m, c', ep, hmn, hm, hv'⟩ :=
          (((hval r rfl).2 c cell v rfl hcell hv).2.2 hmu).2 hlv.1
        refine ⟨m, c', ep, by omega, ?_, hv'⟩
        rw [henv, ite_eq_left hmn]; exact hm
      · rw [ite_eq_right h2] at hn; cases hn
  · rw [Ctx.ent_cons] at hn
    rw [henv] at hce
    by_cases h1 : n < Γ.length
    · rw [ite_eq_left h1] at hn hce; exact hc.copy n a t c hn ha ht hce
    · rw [ite_eq_right h1] at hn hce
      by_cases h2 : n = Γ.length
      · rw [ite_eq_left h2] at hn hce; cases hn; exact hcopy t c ha ht (Option.some.inj hce)
      · rw [ite_eq_right h2] at hn; cases hn
  · rw [Ctx.ent_cons] at hn
    rw [henv] at hce
    by_cases h1 : n < Γ.length
    · rw [ite_eq_left h1] at hn hce
      exact hc.epoch n r c cell v hn hmu' ⟨hlv.1, hb.1 n r hn⟩ hce hcell hv
    · rw [ite_eq_right h1] at hn hce
      by_cases h2 : n = Γ.length
      · rw [ite_eq_left h2] at hn hce
        cases hn; cases hce
        exact (((hval r rfl).2 c cell v rfl hcell hv).2.1 hlv.1).1 hmu'
      · rw [ite_eq_right h2] at hn; cases hn
  · rw [Ctx.ent_cons] at hn
    rw [henv] at hce
    by_cases h1 : n < Γ.length
    · rw [ite_eq_left h1] at hn hce
      exact hc.muVar n r c cell v hn hmu' ⟨hlv.1, hb.1 n r hn⟩ hce hcell hv
    · rw [ite_eq_right h1] at hn hce
      by_cases h2 : n = Γ.length
      · rw [ite_eq_left h2] at hn hce
        cases hn; cases hce
        exact (((hval r rfl).2 c cell v rfl hcell hv).2.1 hlv.1).2
      · rw [ite_eq_right h2] at hn; cases hn
  · rw [Ctx.ent_cons] at hn
    rw [henv] at hce
    by_cases h1 : n < Γ.length
    · rw [ite_eq_left h1] at hn hce
      exact hc.muInst n r c cell v hn hmu hce hcell hv
    · rw [ite_eq_right h1] at hn hce
      by_cases h2 : n = Γ.length
      · rw [ite_eq_left h2] at hn hce
        cases hn; cases hce
        exact (((hval r rfl).2 c cell v rfl hcell hv).2.2 hmu).1
      · rw [ite_eq_right h2] at hn; cases hn
  · rw [Ctx.ent_cons] at he
    rw [henv] at hb' hce
    by_cases h1 : m < Γ.length
    · rw [ite_eq_left h1] at he hb'
      by_cases h3 : n < Γ.length
      · rw [ite_eq_left h3] at hce
        exact hc.free m hn i he hb' n c hce
      · rw [ite_eq_right h3] at hce
        by_cases h4 : n = Γ.length
        · rw [ite_eq_left h4] at hce
          obtain ⟨hlt, hne⟩ := hcap c (Option.some.inj hce)
          exact ⟨hlt, hne m hn i he hb'⟩
        · rw [ite_eq_right h4] at hce; cases hce
    · rw [ite_eq_right h1] at he
      by_cases h2 : m = Γ.length
      · rw [ite_eq_left h2] at he; cases he; exact absurd rfl (hself hn none)
      · rw [ite_eq_right h2] at he; cases he
  · rw [Ctx.ent_cons] at he
    rw [henv] at hk hlc
    by_cases h1 : k < Γ.length
    · rw [ite_eq_left h1] at he hk
      by_cases h3 : l < Γ.length
      · rw [ite_eq_left h3] at hlc
        obtain ⟨ie, hie, hk'⟩ := hc.fin k hn fs x' l c he hs hfb hk hlc hen
        exact ⟨ie, by rw [Ctx.ent_cons, ite_eq_left h3]; exact hie, hk'⟩
      · rw [ite_eq_right h3] at hlc
        by_cases h4 : l = Γ.length
        · rw [ite_eq_left h4] at hlc
          obtain ⟨y, hy⟩ := Ctx.ent_mem he
          have := hcapF c (Option.some.inj hlc) y hn fs hy hs
          simp [hfb] at this
        · rw [ite_eq_right h4] at hlc; cases hlc
    · rw [ite_eq_right h1] at he
      by_cases h2 : k = Γ.length
      · rw [ite_eq_left h2] at he; cases he; exact absurd rfl (hself hn _)
      · rw [ite_eq_right h2] at he; cases he
  · have henvI : ∀ n, n < Γ.length → envInst ((x, b) :: env) n = envInst env n :=
      fun n h => envInst_cons_lt (hl ▸ h)
    rw [Ctx.ent_cons] at he
    by_cases h1 : n < Γ.length
    · rw [ite_eq_left h1] at he
      rcases hc.reach n ie ls i he hrs (by rwa [henvI n h1] at hn) j hj with h | ⟨l, hl', hln, hs⟩
      · exact .inl h
      · exact .inr ⟨l, hl', hln, (stRoot_cons_iff hl (Nat.lt_trans hln h1)).mpr hs⟩
    · rw [ite_eq_right h1] at he
      by_cases h2 : n = Γ.length
      · rw [ite_eq_left h2] at he
        cases he
        have hb2 : b = .cap i ∨ b = .selfInst i := by
          unfold envInst at hn; rw [envAt_cons, ite_eq_right (by omega), ite_eq_left (by omega)] at hn
          cases b <;> simp_all
        rcases hreach ie ls i rfl hrs hb2 j hj with h | ⟨l, hl', hln, hs⟩
        · exact .inl h
        · exact .inr ⟨l, hl', by omega, (stRoot_cons_iff hl hln).mpr hs⟩
      · rw [ite_eq_right h2] at he; cases he
  · rw [Ctx.ent_cons] at he
    by_cases h1 : n < Γ.length
    · rw [ite_eq_left h1] at he
      exact hc.res n ie i he (by rwa [envInst_cons_lt (hl ▸ h1)] at hn)
    · rw [ite_eq_right h1] at he
      by_cases h2 : n = Γ.length
      · rw [ite_eq_left h2] at he
        cases he
        have hb2 : b = .cap i ∨ b = .selfInst i := by
          unfold envInst at hn; rw [envAt_cons, ite_eq_right (by omega), ite_eq_left (by omega)] at hn
          cases b <;> simp_all
        exact hres ie i rfl hb2
      · rw [ite_eq_right h2] at he; cases he
  · rw [henv] at hce
    rw [Ctx.ent_cons]
    by_cases h1 : n < Γ.length
    · rw [ite_eq_left h1] at hce ⊢; exact hc.capI hst n c hce
    · rw [ite_eq_right h1] at hce ⊢
      by_cases h2 : n = Γ.length
      · rw [ite_eq_left h2] at hce ⊢
        obtain ⟨ie, rfl⟩ := hci hst c (Option.some.inj hce)
        exact ⟨ie, rfl⟩
      · rw [ite_eq_right h2] at hce; cases hce

/-- Pushing a local keeps the borrow locals `ValExt`, the pushed one's value given (5c-param). -/
theorem CellsExt.cons {σ : Store} {w : Nat} {Γ : Ctx} {env : Env} {x : String} {e : Entry}
    {b : Bind} (hx : CellsExt p σ w Γ env) (hb : Ctx.Bnd Γ) (hl : Γ.length = env.length)
    (hval : ∀ r, e = .ref r → OsBnd Γ.length r.os ∧
      ∀ c cell v, b = .cell c → σ.cells[c]? = some cell → cell.val = some v →
        ValExt p σ w Γ env v r.ty r.os) :
    CellsExt p σ w ((x, e) :: Γ) ((x, b) :: env) := by
  intro n r c cell v hn hce hcell hv
  rw [Ctx.ent_cons] at hn
  rw [envAt_cons, ← hl] at hce
  by_cases h1 : n < Γ.length
  · rw [ite_eq_left h1] at hn hce
    exact valExt_cons hl (hb.1 n r hn) (hx n r c cell v hn hce hcell hv)
  · rw [ite_eq_right h1] at hn hce
    by_cases h2 : n = Γ.length
    · rw [ite_eq_left h2] at hn hce
      cases hn; cases hce
      obtain ⟨h3, h4⟩ := hval r rfl
      exact valExt_cons hl h3 (h4 c cell v rfl hcell hv)
    · rw [ite_eq_right h2] at hn; cases hn

/-- A value in flight whose origins name levels below keeps its rooting under a push. -/
theorem ValW.cons {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} {x : String} {e : Entry} {b : Bind}
    {v : Value} {t : Ty} {os : List Node} (hv : ValW p σ Γ env w v t os)
    (hb : OsBnd Γ.length os) (hl : Γ.length = env.length)
    (hr : RealW p C σ ((x, e) :: Γ) ((x, b) :: env) w) :
    ValW p σ ((x, e) :: Γ) ((x, b) :: env) w v t os := by
  have hx := valExt_cons (x := x) (e := e) (y := x) (b := b) hl hb hv.ext
  refine ValW.mkMut hv.vty hx (fun hl hm => hv.epoch ⟨hl.1, hb⟩ hm) hr fun u ht => ?_
  obtain ⟨hvt, -, hvx, -, hir, hcl, hpay⟩ := hv.wr u ht
  refine MutW.of_ext hr hvt (valExt_cons hl hb hvx) hir hpay fun hlv => ?_
  obtain ⟨m, c, ep, hm, hce, rfl⟩ := hcl ⟨hlv.1, hb⟩
  refine ⟨m, c, ep, by simp only [List.length_cons]; omega, ?_, rfl⟩
  rw [envAt_cons, ite_eq_left (hl ▸ hm)]; exact hce

/-- A unit's entry context, with no borrow local, has no dangling one. -/
theorem Ctx.NoRef.bnd {Γ : Ctx} (h : Ctx.NoRef Γ) (hi : Ctx.InstBnd Γ) : Ctx.Bnd Γ :=
  ⟨fun _ _ hn => absurd hn h.ent_ne_ref, hi⟩

theorem Ctx.Pw.entTy {Γ Δ : Ctx} (h : Ctx.Pw (Entry.Weaker p) Γ Δ) (n : Nat) :
    Ctx.entTy Δ n = Ctx.entTy Γ n := by
  unfold Ctx.entTy
  cases hb : Δ.ent n with
  | none =>
    cases ha : Γ.ent n with
    | none => rfl
    | some a => obtain ⟨b, hb', -⟩ := (h.ent).1 a ha; rw [hb] at hb'; cases hb'
  | some b =>
    obtain ⟨a, ha, hab⟩ := (h.ent).2 b hb
    simp only [ha, Option.bind_some]; exact hab.2.2.2.2.1.symm

/-- Rooting reads only the types of the locals and which are a `shared` handler's or a clause's
`self` (`Entry.selfOf`), which a weaker context keeps. -/
theorem ValRooted.pw {σ : Store} {Γ Δ : Ctx} {env : Env} {v : Value} {t : Ty} {os : List Node}
    (h : Ctx.Pw (Entry.Weaker p) Γ Δ) (hv : ValRooted p σ Γ env v t os) :
    ValRooted p σ Δ env v t os := fun l ep u _ hvl ht hl =>
  (hv l ep u hvl ht (by rw [h.length]; exact hl)).imp (locRooted_pw h fun _ h => h) id

/-- A value in flight arrives in a weaker realized context. -/
theorem ValW.pw {σ : Store} {Γ Δ : Ctx} {env : Env} {w : Nat} {v : Value} {t : Ty}
    {os : List Node} (h : Ctx.Pw (Entry.Weaker p) Γ Δ) (hr : RealW p C σ Δ env w)
    (hv : ValW p σ Γ env w v t os) : ValW p σ Δ env w v t os := by
  refine ValW.mkMut hv.vty (hv.ext.pw h fun hl => ⟨fun _ h => h, by rw [h.length]; exact hl⟩)
    (fun hl hm => hv.epoch (by rw [h.length]; exact hl) hm) hr fun u ht => ?_
  obtain ⟨hvt, -, hvx, -, hir, hcl, hpay⟩ := hv.wr u ht
  refine MutW.of_ext hr hvt (hvx.pw h fun hl => ⟨fun _ h => h, by rw [h.length]; exact hl⟩) hir hpay
    fun hlv => ?_
  obtain ⟨m, c, ep, hm, hce, rfl⟩ := hcl (by rw [h.length]; exact hlv)
  exact ⟨m, c, ep, by rw [← h.length]; exact hm, hce, rfl⟩

end KW.Soundness
