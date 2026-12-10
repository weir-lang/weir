/-
The `with` case of the expression simulation (`simK_with`): without arguments the core
(`wm_core`), with them `simK_with_cons`.
-/
module

public import KW.Refine.SimWithArgs
public import KW.Refine.BWSupGoodWith

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- `with`'s simulation: `chk` succeeds with an outcome weir's quiet run realises. -/
theorem simK_with {p : Program} {C : W2.Cert} (n : Nat) (hnf : n < Check.fuel) (hall : AllLe p C n)
    (l : Nat) (c hn : String) (cs : List String) (args : List Expr) (body : Expr)
    (hd : 3 * wd (.with_ l c hn cs args body) < n + 2) :
    SimAt p C (Check.chkKind (n + 1)) (.with_ l c hn cs args body) (n + 1 + 1 - 3 * wd (.with_ l c hn cs args body)) := by
  cases args with
  | cons a as => exact simK_with_cons n hnf hall l c hn cs a as body hd
  | nil =>
  intro s Γ cm mk he hse hai hv hasg hgi hi hgh
  obtain ⟨hbody, hdisj⟩ := codeS1_with_nil.mp he
  have hdb := hd
  simp only [wd, wdL] at hdb
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  refine fun hq => ?_
  have hw := hi.winv
  have heff : ∀ h ∈ s.prog.handlers, (Check.effectDecl s.prog h.effect).isSome = true := by
    rw [hw.prog]; exact hi.effs
  obtain ⟨tr, hfl⟩ := wa_trace (m := m + 1) (l := l) (c := c) (hn := hn) (caps := cs) (body := body)
    hw.mute hw.mutFree.footing (hw.prog ▸ hw.mutFree.prog) heff hq
  exact wm_core hall hnf hd hbody hse (by simpa [W4.argsIn, W4.argsIns] using hai) hv hgi hasg hdisj hi tr
    (hfl (Nat.succ_ne_zero _)) hgh
    (by simp only [wd, wdL] at hd ⊢; omega)

end KW.Refine
