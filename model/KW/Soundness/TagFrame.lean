/-
Frame facts for the provenance tree (per-borrow tags, docs/research/per-borrow-tags.md §6): a
borrow (`epochOf`) or an `&mut` copy (`copyV`, `copyRes`) grows `State.parent` and changes nothing
else, and the configuration typing reads no tag tree, so every step that only grows it keeps
`WfState` and `Post`.
-/
module

public import KW.Soundness.StepUnwind

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert}

private theorem expand_parent {s : State} {x : List Nat} {k L : List Frame} (h : Expand s k L) :
    Expand { s with parent := x } k L := by
  induction h with
  | nil => exact .nil
  | plain h1 h2 h3 _ ih => exact .plain h1 h2 h3 ih
  | bridge h1 h2 h3 _ ih => exact .bridge h1 h2 h3 ih
  | fresh h1 h2 _ _ ih1 ih2 => exact .fresh h1 h2 ih1 ih2

private theorem expand_of_parent {s : State} {x : List Nat} {k L : List Frame}
    (h : Expand { s with parent := x } k L) : Expand s k L := by
  induction h with
  | nil => exact .nil
  | plain h1 h2 h3 _ ih => exact .plain h1 h2 h3 ih
  | bridge h1 h2 h3 _ ih => exact .bridge h1 h2 h3 ih
  | fresh h1 h2 _ _ ih1 ih2 => exact .fresh h1 h2 ih1 ih2

/-- `ScopeInv` reads no tag tree. -/
theorem ScopeInv_parent {s : State} {x : List Nat} : ScopeInv { s with parent := x } ↔ ScopeInv s :=
  ⟨fun ⟨L, hE, ⟨⟨a1, a2, a3, a4⟩, ⟨l1, l2⟩, hfi⟩, hct, hcl⟩ =>
      ⟨L, expand_of_parent hE, ⟨⟨a1, a2, a3, a4⟩, ⟨l1, l2⟩, fieldInv_tags hfi rfl rfl rfl rfl rfl⟩,
        hct, hcl⟩,
    fun ⟨L, hE, ⟨⟨a1, a2, a3, a4⟩, ⟨l1, l2⟩, hfi⟩, hct, hcl⟩ =>
      ⟨L, expand_parent hE, ⟨⟨a1, a2, a3, a4⟩, ⟨l1, l2⟩, fieldInv_tags hfi rfl rfl rfl rfl rfl⟩,
        hct, hcl⟩⟩

/-- `WfState` reads no tag tree: `Config` reads the store's `parent`, which no typing predicate
reads (`config_store` both ways). Once `NaSafe`/`ExclW` read it, only the `.mpr` direction with
`s.parent <+: x` holds (`TagsLe`, `config_tags`), and this is restated so (its two `.mpr` users in
StepBorrow extend `parent`; StepMatch's `.mp` use has `x := s.parent`). -/
theorem WfState_parent {s : State} {x : List Nat} :
    WfState p C { s with parent := x } ↔ WfState p C s :=
  ⟨fun h => ⟨h.prog, h.checked, h.frag, config_store h.config rfl rfl rfl rfl rfl rfl rfl,
      h.objects, ScopeInv_parent.mp h.scope, h.frozen, h.noalias, h.acts,
      h.nabnd.same rfl (NaFw.of_eq rfl rfl rfl) rfl, h.pend⟩,
    fun h => ⟨h.prog, h.checked, h.frag, config_store h.config rfl rfl rfl rfl rfl rfl rfl,
      h.objects, ScopeInv_parent.mpr h.scope, h.frozen, h.noalias, h.acts,
      h.nabnd.same rfl (NaFw.of_eq rfl rfl rfl) rfl, h.pend⟩⟩

/-- `Post` reads no tag tree. -/
theorem Post_parent {m : Mode} {s : State} {x : List Nat} :
    Post p C m { s with parent := x } ↔ Post p C m s :=
  WfState_parent (s := { s with mode := m })

/-- `InstsRoot` reads no borrow's tag. -/
theorem instsRoot_via {l : Loc} {ep : Access} {wr : Bool} {t : Nat}
    (h : InstsRoot (.ref l ep wr)) : InstsRoot (.ref l { ep with via := t } wr) := by
  rintro l' ep' wr' he j c hjc
  cases he
  exact h l ep wr rfl j c hjc

/-- `StatePast` reads no borrow's tag. -/
theorem statePast_via {σ : Store} {l : Loc} {ep : Access} {t : Nat}
    (h : StatePast σ (.ref l ep false)) : StatePast σ (.ref l { ep with via := t } false) := by
  rintro l' ep' i f he hr
  cases he
  exact h l ep i f rfl hr

end KW.Soundness
