/-
`check₂` of a read of `self.f` (slice B, round 3715): what every check₂-side induction over unit
bodies reads of the new leaf. A copy field is read in place where it is owned (a clause owns its
state, `finally` what it has not moved); in `finally` a non-copy one it still owns is moved out
(`Ctx.setField`). The read borrows nothing and has no abort point.
-/
module

public import KW.W2

@[expose] public section

namespace KW.Refine
open KW.W2

/-- check₂'s read of `self.f`: the context unchanged (a copy field, owned) or the field moved out
(a non-copy one `finally` owns), at the field's type, with no abort point and no origins. -/
theorem chk_selfField {p : Program} {C : Cert} {Γ : Ctx} {l : Nat} {f : String} {o : Out}
    (h : chk p C Γ (.read l (.selfField f)) = some o) :
    ∃ hn own t, Γ.find "self" = some (.selfS hn own) ∧ fieldTy p hn f = some t ∧ o.ty = t ∧
      o.arr = [] ∧ o.os = [] ∧
      ((copyTy p t = true ∧ fieldOwned own f = true ∧ o.ctx = Γ) ∨
       (copyTy p t = false ∧ ∃ fs, own = some fs ∧ fs.lookup f = some true ∧
          o.ctx = Γ.setField f false)) := by
  simp only [chk] at h
  split at h
  · rename_i hn own hs
    split at h
    · contradiction
    · rename_i t ht
      split at h
      · rename_i hc
        split at h
        · rename_i hw
          cases h
          exact ⟨hn, own, t, hs, ht, rfl, rfl, rfl, .inl ⟨hc, hw, rfl⟩⟩
        · contradiction
      · rename_i hc
        split at h
        · rename_i fs
          split at h
          · rename_i hl
            cases h
            exact ⟨hn, some fs, t, hs, ht, rfl, rfl, rfl,
              .inr ⟨by simpa using hc, fs, rfl, hl, rfl⟩⟩
          · contradiction
        · contradiction
  · contradiction

end KW.Refine
