/-
The borrow `&x` of a local (S1b): the simulation (`SimAt`), frame (`CtlAt`) and site (`GoodAt`)
cases. Weir's quiet `&x` (`qs_borrowVar`) finds `x`'s local `id` owned or of a copy type, none of what
its origins reach dead; `check₂`'s `borrowPlace` borrows `x`'s level `n`, which the alignment maps to
`id` (`nuOf_lvl`), and, for a borrow local, what it borrows, alive by `corr_alive`.
-/
module

public import KW.Refine.BorrowSpec

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- A name's level is below the context's length. -/
theorem ctx_lvl_lt : ∀ {Γ : W2.Ctx} {x : String} {n : Nat}, Γ.lvl x = some n → n < Γ.length
  | [], _, _, h => by simp [W2.Ctx.lvl] at h
  | (y, e) :: Γ, x, n, h => by
    rw [KW.Soundness.Ctx.lvl_cons] at h
    simp only [List.length_cons]
    split at h
    · cases h; omega
    · exact Nat.lt_succ_of_lt (ctx_lvl_lt h)

/-- The level of a weir local's name maps to it along the alignment (S1b). -/
theorem nuOf_lvl {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {x : String}
    {id n : Nat} (h : CorrN p s f G X ν cm bs Γ mk) (hns : ∀ b ∈ bs, b.1 ≠ "self")
    (hx : x ≠ "self") (hb : (bs.find? (·.1 == x)).map (·.2) = some (.loc id))
    (hl : Γ.lvl x = some n) : nuOf bs Γ n = some id := by
  induction h with
  | nil => simp at hb
  | self _ _ _ ih | selfS _ _ _ _ ih =>
    rw [KW.Soundness.Ctx.lvl_cons, ite_eq_right (fun e => hx e.symm)] at hl
    simp only [nuOf, ↓reduceIte, Nat.ne_of_lt (ctx_lvl_lt hl)]
    exact ih hns hb hl
  | @loc _ y id' _ _ bs' Γ' _ _ _ _ _ _ _ ih
  | @masked _ y id' _ bs' Γ' _ _ _ _ ih
  | @held _ y id' _ bs' Γ' _ _ _ _ _ ih
  | @ref _ y id' _ _ bs' Γ' _ _ _ _ _ _ ih =>
    have hy : y ≠ "self" := hns _ (List.mem_cons_self ..)
    rw [KW.Soundness.Ctx.lvl_cons] at hl
    by_cases hyx : y = x
    · subst hyx
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq,
        Binding.loc.injEq] at hb
      simp only [↓reduceIte, Option.some.injEq] at hl
      subst hb hl
      exact nuOf_top hy
    · have hyx' : (y == x) = false := by simpa using hyx
      simp only [List.find?_cons, hyx'] at hb
      simp only [hyx, ↓reduceIte] at hl
      rw [nuOf_cons_lt hy (ctx_lvl_lt hl)]
      exact ih (fun b hb' => hns b (List.mem_cons_of_mem _ hb')) hb hl
  | @cap _ _ y _ _ bs' Γ' _ _ _ _ _ ih
  | @inst _ _ y _ _ bs' Γ' _ _ _ _ _ _ _ _ ih =>
    have hy : y ≠ "self" := hns _ (List.mem_cons_self ..)
    rw [KW.Soundness.Ctx.lvl_cons] at hl
    by_cases hyx : y = x
    · subst hyx; simp at hb
    · have hyx' : (y == x) = false := by simpa using hyx
      simp only [List.find?_cons, hyx'] at hb
      simp only [hyx, ↓reduceIte] at hl
      rw [nuOf_cons_lt hy (ctx_lvl_lt hl)]
      exact ih (fun b hb' => hns b (List.mem_cons_of_mem _ hb')) hb hl

/-- A name `find` sees has a level. -/
theorem ctx_lvl_of_find : ∀ {Γ : W2.Ctx} {x : String} {e : W2.Entry}, Γ.find x = some e →
    ∃ n, Γ.lvl x = some n
  | [], _, _, h => by simp [W2.Ctx.find] at h
  | (y, e') :: Γ, x, e, h => by
    rw [KW.Soundness.Ctx.lvl_cons]
    by_cases hyx : y = x
    · exact ⟨Γ.length, by simp [hyx]⟩
    · simp only [hyx, ↓reduceIte]
      exact ctx_lvl_of_find (by simpa [W2.Ctx.find, hyx] using h)

theorem mem_borrowOs {os : List Nat} {id sz j : Nat} (h : j ∈ os ∨ j = id) :
    j ∈ Check.uniq (Check.uniq (os ++ [id]) ++ [sz]) := by
  simp only [Check.uniq, List.mem_eraseDups, List.mem_append, List.mem_singleton]
  rcases h with h | h
  · exact .inl (.inl h)
  · exact .inl (.inr h)

set_option maxHeartbeats 4000000 in
/-- `&x` (S1b): weir's loan and `check₂`'s `borrowPlace` agree, the value's origins through the
level map. -/
theorem simK_borrow {p : Program} {C : W2.Cert} {n : Nat} :
    ∀ l x, SimAt p C (Check.chkKind (n + 1)) (.borrow l (.var x))
      (n + 1 + 1 - 3 * wd (.borrow l (.var x))) := by
  intro l x s Γ cm mk hc _ _ hv _ hgi hi _
  have hx : x ≠ "self" := by simpa [codeS1] using hc
  have hfx : x ∈ W2.fv (.borrow l (.var x)) := by simp [W2.fv, W2.placeName]
  obtain ⟨hmask, hnh, hncv, hmuv⟩ := hv x hfx
  have hw := hi.winv
  refine qs_borrowVar hw (hw.prog ▸ hw.mutFree.prog) hi.mute hx hw.mutFree.shared
    fun id hb hown hq hself s' hs' => ?_
  rw [hi.prog] at hown hq
  have hbs : ∀ j ∈ locIds (binds s.ctx), j < s.ctx.locals.size := hw.bindSz
  -- the state after `&x`: its loan pushed (`loanSt`), then T1's renewal (`s'`, decision 7220)
  have h0 : WInv p (loanSt s id l) := pushLoan_winv _ _ hw
  have hctl : Ctl p s s' := (pushLoan_ctl _ _ hw).trans (hs'.ctl h0)
  have hw' : WInv p s' := hs'.winv h0
  have hce := hs'.ctx_eq
  have hgs : s'.ctx.guards = s.ctx.guards := by rw [hce]; rfl
  have hcorr : Corr p s' s'.flow (Guarded s') cm (binds s.ctx) Γ mk :=
    corr_G (fun _ ⟨g, hg, hm⟩ => ⟨g, hgs ▸ hg, hm⟩) (renew_corr h0 hs'
      (fun j hj => Nat.lt_of_lt_of_le (hbs j hj) (pushLoan_locExt s _ l).size)
      (loanSt_corr (id := id) (l := l) hbs hi.corr))
  have hlive : s'.flow.dead = false := by rw [hs'.dead]; exact hi.live
  have hcl : s'.ctx.clause = (loanSt s id l).ctx.clause := by rw [hce]
  have hfr : s'.ctx.frame = (loanSt s id l).ctx.frame := by rw [hce]
  clear hce
  rcases corr_find_vis hi.corr hx hb hmask hnh hncv with
    ⟨t, hl, hw2, o, hf, ho, -, hco⟩ | ⟨r, hf, hl, hr, hφ⟩
  · obtain ⟨n', hlv⟩ := ctx_lvl_of_find hf
    have hν := nuOf_lvl hi.corr hi.noself hx hb hlv
    obtain ⟨hlt, -⟩ := LocOK.getD hl
    have hcp : W2.copyTy p t = Check.isCopy p (CTy.of t) :=
      copy_of p t (Exists.choose_spec hl).2.2.2
    have hoc : (o || W2.copyTy p t) = true := by
      cases hg : s.flow.get id
      · rw [hcp, ← hlt]
        cases hcc : Check.isCopy p (s.ctx.locals.getD id default).ty
        · exact absurd ⟨hg, hcc⟩ hown
        · simp
      · simp [ho.1 hg]
    refine ⟨⟨.ref t, Γ, [], [.loc n']⟩, by
      simp [W2.chk, W2.borrowPlace, hlv, hf, W2.isCont_of_tyW2 hw2, hoc], ?_, fun _ r hr => nomatch hr⟩
    refine ⟨hctl, hw', fun _ => ⟨hcorr.seqX, hlive, ?_,
      ⟨by simpa [W4.tyW4] using W4.tyW4_of_tyW2 hw2, ?_⟩, PhiVal.of_ctx (s := loanSt s id l) ?_ hcl hfr⟩,
      fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr),
      fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr),
      fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr)⟩
    · show CTy.ref _ = CTy.ref _; rw [hlt]
    · intro m hm; simp only [List.mem_singleton] at hm; subst hm; trivial
    · refine ⟨fun h => by simp [W2.tyOs, W2.isRefTy] at h, fun h => by simp [W2.tyOs, W2.isRefTy] at h,
        fun m hm => ?_, fun h => by simp [W2.tyOs, W2.isRefTy] at h⟩
      simp [LvIn, W2.tyOs, W2.isRefTy] at hm
      subst hm
      exact ⟨id, hν, mem_borrowOs (.inr rfl)⟩
  · -- a dead holder's read reports: weir's quiet `valueDeps` (`hq`) refutes a stale origin
    have hst : W2.Node.stale ∉ r.os := fun hs => (hφ.2.2.2.1 rfl hs).not_quiet hq
    obtain ⟨n', hlv⟩ := ctx_lvl_of_find hf
    have hν := nuOf_lvl hi.corr hi.noself hx hb hlv
    have hmu : r.mu = false := hmuv (by simp [Check.nonDerefNames, Check.placeVar]) r hf
    have hl := hl.ok hmu
    obtain ⟨hlt, -⟩ := RefLocOK.getD hl
    have htw : W4.tyW4 r.ty = true := by obtain ⟨-, -, -, -, -, h⟩ := hl; exact h
    have hal : Γ.alive p r.os = true :=
      corr_alive hi.corr hi.noself hx hb hf hmask hgi.1 hq (locIds_of_find hb)
    refine ⟨⟨.ref r.ty, Γ, [], .loc n' :: r.os⟩, by
      simp [W2.chk, W2.borrowPlace, hlv, hf, hmu, hal], ?_, fun _ r hr => nomatch hr⟩
    have hreach : ∀ j ∈ s.flow.orig id, j ∈ Check.uniq (Check.uniq (s.flow.reach (s.flow.orig id) ++ [id]) ++
        [s.ctx.locals.size]) := fun j hj => mem_borrowOs (.inl (Flow.reach_start hj))
    refine ⟨hctl, hw', fun _ => ⟨hcorr.seqX, hlive, ?_,
      ⟨by simpa [W4.tyW4] using htw, ?_⟩, PhiVal.of_ctx (s := loanSt s id l) ?_ hcl hfr⟩,
      fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr),
      fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr),
      fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr)⟩
    · show CTy.ref _ = CTy.ref _; rw [hlt]
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · trivial
      · have := hr.1 m hm
        cases m with
        | variant _ v => cases v <;> simp_all [LocNode, ValNode]
        | _ => simp_all [LocNode, ValNode]
    · have hos : W2.tyOs (.ref r.ty) (.loc n' :: r.os) = .loc n' :: r.os := by
        simp [W2.tyOs, W2.isRefTy]
      refine ⟨fun h => ?_, fun h => ?_, fun m hm => ?_, fun h => ?_⟩
      · rw [hos] at h
        have h' : W2.Node.frame ∈ r.os := by simpa using h
        obtain ⟨fr, hfr, ho⟩ := hφ.1 h'
        exact ⟨fr, hfr, hreach _ ho⟩
      · rw [hos] at h
        exact hφ.2.1 (by simpa using h)
      · rw [hos] at hm
        have hφ' : ∀ m, LvIn m r.os → ∃ j, nuOf (binds s.ctx) Γ m = some j ∧ j ∈ _ :=
          fun m hm => let ⟨j, hj, ho⟩ := hφ.2.2.1 m hm; ⟨j, hj, hreach _ ho⟩
        rcases hm with hm | hm <;> rcases List.mem_cons.mp hm with hm | hm
        · cases hm; exact ⟨id, hν, mem_borrowOs (.inr rfl)⟩
        · exact hφ' m (.inl hm)
        · cases hm
        · exact hφ' m (.inr hm)
      · rw [hos] at h
        rcases List.mem_cons.mp h with h | h
        · cases h
        · exact hφ.2.2.2.2 h

/-- `&x` changes no ownership: the loan local is fresh (S1b). -/
theorem ctlK_borrow {p : Program} {n : Nat} :
    ∀ l x, CtlAt p (Check.chkKind (n + 1)) (.borrow l (.var x)) := by
  intro l x s hc hw _
  have hx : x ≠ "self" := by simpa [codeT, codeS1] using hc
  exact qs_borrowVar hw (hw.prog ▸ hw.mutFree.prog) hw.mute hx hw.mutFree.shared
    fun id _ _ _ _ s' hs' =>
      have h0 : WInv p (loanSt s id l) := pushLoan_winv _ _ hw
      have hc0 : Ctl p s (loanSt s id l) := pushLoan_ctl _ _ hw
      ⟨hc0.trans (hs'.ctl h0), hs'.winv h0, ((loanSt_keep hw _).trans (hs'.keep h0) hc0 hw),
        fun _ _ => (pushLoan_stk _ _ hw).trans hc0 (hs'.stk h0)⟩

/-- `&x`'s type is a borrow of a bound local's, with no error type (S1b). -/
theorem goodK_borrow {p : Program} {C : W2.Cert} {n : Nat} :
    ∀ l x, 3 * wd (.borrow l (.var x)) < n + 2 →
      GoodAt p C (Check.chkKind (n + 1)) (.borrow l (.var x)) := by
  intro l x _ s _ hc _ hw _ _ _ hbt
  have hx : x ≠ "self" := by simpa [codeS1] using hc
  exact qs_borrowVar hw (hw.prog ▸ hw.mutFree.prog) hw.mute hx hw.mutFree.shared fun id hb _ _ _ _ _ => by
    simpa [CTy.hasErr] using hbt id (find_loc_mem hb)

end KW.Refine
