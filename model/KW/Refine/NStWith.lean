/-
The no-stale-name lemma's `with` case (decision 1722), read off a quiet run's trace (`WithTr`):
the body runs from `tr.s3`, which binds the `with`'s capability over the outer bindings, adds two
nodes and keeps the outer flow's dead frame node in the origins (`DeadSt.with3`); every handler's
effect is declared (`HEffs`), so `chkWith` never stops silently (`wa_trace`).
-/
module

public import KW.Refine.NStCall
public import KW.Refine.ConsSWith

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo Eff Cause Summary CTy)

/-- The body's start state keeps a local of a dead frame node the capability does not shadow. -/
theorem DeadSt.with3C {m l : Nat} {c hn : String} {caps : List String} {body : Expr} {s : St}
    {i : Check.Info} {s' : St} (tr : WithTrC m l c hn caps body s i s') {y : String} {id f : Nat}
    (hy : y ≠ c) (h : DeadSt s y id f) : DeadSt tr.s3 y id f := by
  have hf : f < s.ctx.locals.size := h.2.2.2.2.1
  have hid : id < s.ctx.locals.size := h.2.2.2.2.2.2.1
  refine DeadSt.of (s := s) (by rw [with_binds3C tr, find_cons_ne hy]) (by rw [tr.ctx3])
    ⟨by rw [with_size3C tr]; omega, with_locals3C tr⟩ (fun hs => ?_) h
  obtain ⟨os, hf3⟩ := tr.flow3
  refine ⟨?_, fun u F hF => hs.2 u F (by rw [← tr.ab3]; exact hF)⟩
  rw [hf3]
  exact (((hs.1.set (by omega)).setOrig (by omega)).set (by omega)).setOrig (by omega)

set_option maxHeartbeats 16000000 in
theorem nstK_with {p : Program} (n : Nat) (hCA : ∀ m ≤ n, CtlA p m) (hA : ∀ m ≤ n, NStA p m)
    (hB : ∀ m ≤ n, NStB p m)
    (l : Nat) (c hn : String) (cs : List String) (args : List Expr) (body : Expr)
    (hd : 3 * wd (.with_ l c hn cs args body) < n + 2) :
    NStAt p (Check.chkKind (n + 1)) (.with_ l c hn cs args body) := by
  intro s hp he ha hw hgq hgs
  have hdb := hd
  simp only [wd] at hdb
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have heff : ∀ h ∈ s.prog.handlers, (Check.effectDecl s.prog h.effect).isSome = true := by
    rw [hw.prog]; exact hp
  cases args with
  | nil =>
    have hbody := (codeS1_with_nil.mp he).1
    have hab : asgs body = [] := by simpa [asgs, asgsL] using ha
    simp only [Check.chkKind]
    qs_bindc
    apply qs_prog
    intro _ _
    refine fun hq => ?_
    obtain ⟨tr⟩ := wa_trace (m := m + 1) (l := l) (c := c) (hn := hn) (caps := cs) (body := body)
      hw.mute hw.mutFree.footing (hw.prog ▸ hw.mutFree.prog) heff hq
    have hg3 : tr.s3.ctx.guards = s.ctx.guards := by rw [tr.ctx3]
    have hbB := hB (m + 1) (by omega) body (by omega) tr.s3 hp hbody hab (with_winv3 tr hw)
      (fun g hg => hgq g (hg3 ▸ hg)) (with_gsyn3 tr hgs)
    unfold QS at hbB; rw [tr.body_.1] at hbB
    have hnb := hbB tr.body_.2
    intro y hy id f hdy
    simp only [W2.fv, W2.fvs, List.nil_append, List.mem_filter, bne_iff_ne] at hy
    exact hnb y hy.1 id f (hdy.with3C tr.toC hy.2)
  | cons a as =>
    obtain ⟨has, hasA, -, hbody, -⟩ := codeS1_with.mp he
    have hab : asgs body = [] := by
      simp only [asgs, hasA, List.nil_append] at ha; exact ha
    simp only [Check.chkKind]
    qs_bindc
    apply qs_prog
    intro _ _
    refine fun hq => ?_
    obtain ⟨tr⟩ := wa_traceA (m := m + 1) (l := l) (c := c) (hn := hn) (caps := cs) (a := a) (as := as)
      (body := body) hw.mute (hw.prog ▸ hw.mutFree.prog) heff hq
    have hcB : Ctl p s tr.sB := Ctl.of_same tr.pre
    have hwB := hw.of_same tr.pre
    have hgB : GuardsQ tr.sB := hgq.ctl hcB
    have hgA : GSynL tr.sB (a :: as) := hgs.subL hcB.guards (by gpart) (by gpart)
    have hA' := qs_and (hCA (m + 1) (by omega) (tr.h.fields.map fun fp => CTy.of fp.ty) (a :: as)
        (cs ++ Check.exprNames body) l tr.sB has hwB hgA)
      (hA (m + 1) (by omega) (tr.h.fields.map fun fp => CTy.of fp.ty) (a :: as)
        (cs ++ Check.exprNames body) l tr.sB hp (by omega) has hasA hwB hgB hgA)
    unfold QS at hA'; rw [tr.args.1] at hA'
    obtain ⟨⟨hcA, hwY, -, hstA⟩, hnA⟩ := hA' tr.args.2
    have hcY := hcB.trans hcA
    have hstY : StaleK s tr.sY :=
      (StaleK.of_sameJ tr.pre.sameJ).trans hcB (hstA hasA hgB)
    have hg3 : tr.core.s3.ctx.guards = s.ctx.guards := by rw [tr.core.ctx3, hcY.guards]
    have hbB := hB (m + 1) (by omega) body (by omega) tr.core.s3 hp hbody hab (with_winv3C tr.core hwY)
      (fun g hg => hgq g (hg3 ▸ hg)) (with_gsyn3C tr.core (hgs.mv hcY.guards))
    unfold QS at hbB; rw [tr.core.body_.1] at hbB
    have hnb := hbB tr.core.body_.2
    intro y hy id f hdy
    simp only [W2.fv, List.mem_append, List.mem_filter, bne_iff_ne] at hy
    rcases hy with hy | hy
    · exact hnA y hy id f (hdy.stk hcB (StaleK.of_sameJ tr.pre.sameJ))
    · exact hnb y hy.1 id f ((hdy.stk hcY hstY).with3C tr.core hy.2)

end KW.Refine
