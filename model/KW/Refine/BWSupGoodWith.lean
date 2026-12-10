/-
`with`'s site check (`goodK_with`): without arguments from its trace's site facts (`wa_site`), with
them from the same facts of the trace re-based where the arguments end (`WithTrA.toTr`).
-/
module

public import KW.Refine.SimWithGood
public import KW.Refine.BWConsWithTrQ
public import KW.Refine.BWSupWithTrArgs

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- `with`'s site check for a `with` with arguments: the arguments' run keeps the frame (`CtlA`),
and the install from where they end is a `[]` run's (`wa_site`). -/
theorem goodK_with_cons {p : Program} {C : W2.Cert} (n : Nat) (hall : AllLe p C n)
    (l : Nat) (c hn : String) (cs : List String) (a : Expr) (as : List Expr) (body : Expr)
    (hd : 3 * wd (.with_ l c hn cs (a :: as) body) < n + 2) :
    GoodAt p C (Check.chkKind (n + 1)) (.with_ l c hn cs (a :: as) body) := by
  intro s sc he hse hw hgs hg hcsc hbt
  obtain ⟨hcA, -, -, hbody, -⟩ := codeS1_with.mp he
  have hwd : wd (.with_ l c hn cs (a :: as) body) = max (wdL (a :: as)) (wd body) + 2 := by
    simp only [wd]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by rw [hwd] at hd; omega⟩
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  refine fun hq => ?_
  have heff : ∀ h ∈ s.prog.handlers, (Check.effectDecl s.prog h.effect).isSome = true := by
    rw [hw.prog]; exact hg.effs
  obtain ⟨tr⟩ := wa_traceA (m := m + 1) (l := l) (c := c) (hn := hn) (caps := cs) (a := a) (as := as)
    (body := body) hw.mute (hw.prog ▸ hw.mutFree.prog) heff hq
  have hsy := hse
  simp only [synOK, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hsy
  obtain ⟨⟨⟨hc, hsynA⟩, hsynb⟩, hself⟩ := hsy
  have hse0 : synOK (.with_ l c hn cs [] body) = true := by
    simp only [synOK, synOKL, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, and_true]
    exact ⟨⟨hc, hsynb⟩, hself⟩
  have hng : noGuard (.with_ l c hn cs (a :: as) body) = true →
      noGuardL (a :: as) = true ∧ noGuard (.with_ l c hn cs [] body) = true := fun h => by
    simp only [noGuard, noGuardL, Bool.and_eq_true, Bool.true_and] at h ⊢
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hall1 := hall (m + 1) (by omega)
  have hS := tr.pre
  have hwB : WInv p tr.sB := hw.of_same hS
  have hcA' := hall1.ctlA (tr.h.fields.map fun fp => CTy.of fp.ty) (a :: as) (cs ++ Check.exprNames body)
    l tr.sB hcA hwB ⟨hsynA, by rw [hS.ctx]; exact hgs.nest.imp id fun h => (hng h).1⟩
  unfold QS at hcA'; rw [tr.args.1] at hcA'
  obtain ⟨hcYB, hwY, -, -⟩ := hcA' tr.args.2
  have hcY : Ctl p s tr.sY := (Ctl.of_same hS).trans hcYB
  have hbY : binds tr.sY.ctx = binds s.ctx := by unfold binds; rw [hcY.scopes]
  have hs := wa_site (hall1.goodB body (by rw [hwd] at hd; omega)) hbody hse0
    ⟨hse0, by rw [hcY.guards]; exact hgs.nest.imp id fun h => (hng h).2⟩ hwY
    (wa_glob hg hcY.keeps.known) (by unfold CapScope; rw [hbY]; exact hcsc) (BindTy.ctl hbt hw hcY)
    (tr.toTr hw.mute hbY hcY.keeps)
  dsimp only; rw [tr.value.1]; exact hs.wt

/-- `with`'s site check: a quiet `with` has no error type in its type. -/
theorem goodK_with {p : Program} {C : W2.Cert} (n : Nat) (hall : AllLe p C n)
    (l : Nat) (c hn : String) (cs : List String) (args : List Expr) (body : Expr)
    (hd : 3 * wd (.with_ l c hn cs args body) < n + 2) :
    GoodAt p C (Check.chkKind (n + 1)) (.with_ l c hn cs args body) := by
  cases args with
  | cons a as => exact goodK_with_cons n hall l c hn cs a as body hd
  | nil =>
  intro s sc he hse hw hgs hg hcsc hbt
  obtain ⟨hbody, -⟩ := codeS1_with_nil.mp he
  have hdb := hd
  simp only [wd, wdL] at hdb
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  refine fun hq => ?_
  have heff : ∀ h ∈ s.prog.handlers, (Check.effectDecl s.prog h.effect).isSome = true := by
    rw [hw.prog]; exact hg.effs
  obtain ⟨tr⟩ := wa_trace (m := m + 1) (l := l) (c := c) (hn := hn) (caps := cs) (body := body)
    hw.mute hw.mutFree.footing (hw.prog ▸ hw.mutFree.prog) heff hq
  have hB : GoodAt p C (Check.chkBlock (m + 1)) body :=
    (hall (m + 1) (by omega)).goodB body (by omega)
  have hs := wa_site hB hbody hse hgs hw hg hcsc hbt tr
  dsimp only; rw [tr.value.1]; exact hs.wt

end KW.Refine
