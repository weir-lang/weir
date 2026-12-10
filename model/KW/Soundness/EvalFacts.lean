/-
Facts the eval-mode steps share.
-/
module

public import KW.Soundness.StepCall

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert} {g : Ghost}

theorem Out.ab_of_sub {o o' : Out} (hs : ∀ r ∈ o.arr, r ∈ o'.arr) (h : o.ab = true) :
    o'.ab = true := by
  obtain ⟨r, hr⟩ := out_ab_mem h
  cases hA : o'.arr with
  | nil => rw [hA] at hs; exact absurd (hs r hr) (by simp)
  | cons => simp [Out.ab, hA]

theorem Out.ab_nil {t : Ty} {Γ : Ctx} {os : List Node} : Out.ab ⟨t, Γ, [], os⟩ = false := rfl

theorem Ctx.abortFreeTo_of_abortFree : ∀ {Γ : Ctx} (n : String), Γ.abortFree p = true →
    Γ.abortFreeTo p n = true
  | [], _, _ => rfl
  | (y, e) :: Γ, n, h => by
    rw [Ctx.abortFree_cons, Bool.and_eq_true] at h
    simp only [Ctx.abortFreeTo]
    split
    · rfl
    · rw [h.1, Ctx.abortFreeTo_of_abortFree n h.2]; rfl

/-! ## Expressions that only push a frame or return a literal -/

/-- The outcome `o` of `match x {…}` on an enum scrutinee `ox`: the arms are checked from `ox`'s
context, and their aborts and results reach `o`. -/
theorem chk_match_arms {Γ : Ctx} {ln : Nat} {x : Expr} {pats : List Pat} {bodies : List Expr}
    {o : Out} (hchk : chk p C Γ (.match_ ln none x pats bodies) = some o) :
    ∃ ox, chk p C Γ x = some ox ∧ (∀ r ∈ ox.arr, r ∈ o.arr) ∧
      (ox.ty ≠ .never → ∃ en n os, ox.ty = .enum n ∧ Check.enumDecl p n = some en ∧
        coverOK en pats = true ∧ armOuts p C ox.ctx en pats bodies = some os ∧
        (∀ ob ∈ os, (ob.ab = true → o.ab = true) ∧
          (ob.ty ≠ .never → ob.ty = o.ty ∧ Ctx.Le p ob.ctx o.ctx ∧ ob.os ⊆ o.os)) ∧
        ∀ r ∈ os.flatMap (·.arr), r ∈ o.arr) := by
  simp only [chk] at hchk
  split at hchk
  · contradiction
  rename_i ox hx
  by_cases hn : ox.ty = .never
  · rw [ite_eq_left hn] at hchk
    cases hchk
    exact ⟨ox, hx, fun r hr => hr, fun h => absurd hn h⟩
  rw [ite_eq_right hn] at hchk
  split at hchk
  · rename_i n hT
    split at hchk
    · contradiction
    rename_i en hen
    split at hchk
    · contradiction
    rename_i hcov
    split at hchk
    · contradiction
    · rename_i hos
      cases hchk
      exact ⟨ox, hx, fun r hr => hr, fun _ => ⟨en, n, [], hT, hen, by simpa using hcov, hos,
        fun ob hm => by simp at hm, fun r hr => by simp at hr⟩⟩
    · rename_i o' os' hos
      split at hchk
      · contradiction
      · rename_i j hj
        cases hchk
        have hA := joinArms_spec os' o' j hj
        have hR := joinArms_arr os' o' j hj
        refine ⟨ox, hx, fun r hr => List.mem_append_left _ hr, fun _ => ⟨en, n, o' :: os', hT, hen,
          by simpa using hcov, hos, fun ob hm => ⟨fun hab => Out.ab_of_sub (fun r hr =>
            List.mem_append_right _ (hR ob hm r hr)) hab, fun hne => ?_⟩, fun r hr => ?_⟩⟩
        · exact ⟨(hA ob hm hne).1.symm, (hA ob hm hne).2.1, (hA ob hm hne).2.2⟩
        · simp only [List.mem_flatMap] at hr
          obtain ⟨ob, hm, hr⟩ := hr
          exact List.mem_append_right _ (hR ob hm r hr)
  · contradiction

/-- An enum value's type is copyable exactly when its enum's copy flag is set. -/
theorem copyTy_of_enum {σ : Store} {ty vn : String} {pl : List (Option Value)} {n : String}
    (hvt : VTy p σ (.enum ty vn pl) (.enum n)) (hcp : (findEnum p ty).any (·.copy) = true) :
    copyTy p (.enum n) = true := by
  simp only [VTy] at hvt
  obtain ⟨rfl, -⟩ := hvt
  exact hcp

theorem copyTy_of_enum_false {σ : Store} {ty vn : String} {pl : List (Option Value)} {n : String}
    (hvt : VTy p σ (.enum ty vn pl) (.enum n)) (hb : (findEnum p ty).any (·.copy) = false) :
    copyTy p (.enum n) = false := by
  simp only [VTy] at hvt
  obtain ⟨rfl, -⟩ := hvt
  exact hb

/-- A plain value of a non-borrow type: no struct object, with or without fields (F1: a bitcopy
`fobj` is a copy value; restated with `hvf`). -/
theorem copyTy_of_plain {σ : Store} {v : Value} {t : Ty} (hvt : VTy p σ v t) (hnr : isRefTy t = false)
    (hvo : ∀ o, v ≠ .obj o) (hvf : ∀ o fs, v ≠ .fobj o fs)
    (h : ∀ ty x ps, v = .enum ty x ps → (findEnum p ty).any (·.copy) = true) :
    copyTy p t = true := by
  cases v with
  | obj o => exact absurd rfl (hvo o)
  | fobj o fs => exact absurd rfl (hvf o fs)
  | enum ty x ps =>
    cases t with
    | enum n => exact copyTy_of_enum hvt (h _ _ _ rfl)
    | _ => simp [VTy] at hvt
  | _ => cases t <;> simp_all [VTy, copyTy, isRefTy]

/-- An enum value's enum is not linear, and its payloads are flat. -/
theorem enum_facts {σ : Store} {v : Value} {t : Ty} (hvt : VTy p σ v t) :
    ∀ ty vn pl, v = .enum ty vn pl → enumLinear p ty = false ∧ FlatPs pl := by
  intro ty vn pl h
  subst h
  cases t <;> simp only [VTy] at hvt
  obtain ⟨hty, hl, -, en, vd, -, -, -, hp⟩ := hvt
  exact ⟨by rw [hty]; exact hl, flatPs_of_payVTy hp⟩

end KW.Soundness
