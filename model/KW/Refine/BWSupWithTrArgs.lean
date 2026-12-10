/-
A `with` with arguments as a `WithTr` from the state its arguments leave (`WithTrA.toTr`): the
install, body and exit (`WithTrA.core`), the capabilities' resolution, match and bound check re-run
there (they read only the bindings, the program and the known summaries, which the arguments keep),
and the arguments' effect joined into the `with`'s (`WithTr.aeff`). The simulation's core
(`wm_coreT`) then reads one trace shape for a `with` with or without arguments.
-/
module

public import KW.Refine.BWConsWithTr
public import KW.Refine.SimCallSpecs

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-! ## The prefix re-run where the arguments end -/

theorem rr_resolve_loop {l : Nat} {t : St} :
    ∀ (names : List String) (out got : List CapInfo), got.length = names.length →
      (∀ x c, (x, c) ∈ names.zip got → ((binds t.ctx).find? (·.1 == x)).map (·.2) = some (.cap c)) →
      WP (forIn names ((none : Option (Option (List CapInfo))), out) fun x (r : Option (Option (List CapInfo)) × List CapInfo) =>
        have out := r.snd
        do
        let __do_lift ← Check.lookup x
        match __do_lift with
          | some (Binding.cap c) =>
            have out := out ++ [c]
            pure (ForInStep.yield (none, out))
          | some _ => do
            Check.err "W-Cap" l
            pure (ForInStep.done (some none, out))
          | none => do
            Check.err "W-Name" l
            pure (ForInStep.done (some none, out))) t
        fun r t' => r = (none, out ++ got) ∧ t' = t
  | [], out, [], _, _ => by simp only [List.append_nil]; exact ⟨rfl, rfl⟩
  | [], _, _ :: _, h, _ => by simp at h
  | _ :: _, _, [], h, _ => by simp at h
  | x :: names, out, c :: got, hlen, hb => by
    rw [List.forIn_cons]
    apply wp_bind
    apply wp_lookup
    rw [hb x c (by simp)]
    apply wp_pure
    dsimp only
    refine wp_mono (rr_resolve_loop names (out ++ [c]) got (by simpa using hlen)
      fun y d h => hb y d (by simp [h])) fun r t' ⟨h1, h2⟩ => ⟨by rw [h1]; simp, h2⟩

theorem rr_run {α : Type} {m : Check.M α} {t : St} {a : α} (h : WP m t fun r t' => r = a ∧ t' = t) :
    m.run t = (a, t) := Prod.ext h.1 h.2

/-- `resolveCaps` of names the bindings bind to capabilities `got` reports nothing. -/
theorem rr_resolve {names : List String} {got : List CapInfo} {l : Nat} {t : St}
    (hlen : got.length = names.length)
    (hb : ∀ x c, (x, c) ∈ names.zip got → ((binds t.ctx).find? (·.1 == x)).map (·.2) = some (.cap c)) :
    (Check.resolveCaps names l).run t = (some got, t) := by
  apply rr_run
  unfold Check.resolveCaps
  apply wp_bind
  refine wp_mono (rr_resolve_loop (l := l) names [] got hlen hb) fun r t' ⟨h1, h2⟩ => ?_
  subst h1 h2
  exact wp_pure ⟨by simp, rfl⟩

theorem rr_match_loop {l : Nat} {t : St} :
    ∀ (xs : List (CapParam × CapInfo)), (∀ cp c, (cp, c) ∈ xs → cp.effect = c.sig.effect) →
      WP (forIn xs ((none : Option Bool), ()) fun x (_ : Option Bool × Unit) =>
        match x with
        | (cp, c) =>
          if (cp.effect != c.sig.effect) = true then do
            Check.err "W-Cap" l
            pure (ForInStep.done (some false, ()))
          else pure (ForInStep.yield (none, ()))) t
        fun r t' => r.1 = none ∧ t' = t
  | [], _ => ⟨rfl, rfl⟩
  | (cp, c) :: xs, h => by
    rw [List.forIn_cons]
    apply wp_bind
    dsimp only
    rw [if_neg (by simp [h cp c List.mem_cons_self])]
    apply wp_pure
    exact rr_match_loop xs fun cp' c' h' => h cp' c' (List.mem_cons_of_mem _ h')

/-- `matchCapParams` of capabilities of the parameters' effects reports nothing. -/
theorem rr_match {ps : List CapParam} {got : List CapInfo} {l : Nat} {t : St}
    (hlen : ps.length = got.length) (he : ∀ cp c, (cp, c) ∈ ps.zip got → cp.effect = c.sig.effect) :
    (Check.matchCapParams ps got l).run t = (true, t) := by
  apply rr_run
  unfold Check.matchCapParams
  rw [if_neg (by simp [hlen])]
  apply wp_bind
  refine wp_mono (rr_match_loop (l := l) (t := t) _ he) fun r t' ⟨h1, h2⟩ => ?_
  subst h2
  dsimp only
  rw [h1]
  exact wp_pure ⟨rfl, rfl⟩

theorem rr_forIn_id {γ : Type} {f : γ → PUnit → Check.M (ForInStep PUnit)} :
    ∀ (xs : List γ) (t : St), (∀ a ∈ xs, ∀ t1 : St, WP (f a ⟨⟩) t1 fun r t2 => r = .yield ⟨⟩ ∧ t2 = t1) →
      WP (forIn xs ⟨⟩ f) t fun _ t' => t' = t
  | [], _, _ => rfl
  | a :: xs, t, h => by
    rw [List.forIn_cons]
    apply wp_bind
    refine wp_mono (h a List.mem_cons_self t) fun r t1 ⟨hr, ht⟩ => ?_
    subst hr ht
    exact rr_forIn_id xs t1 fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- `supplyCheck` of capabilities that satisfy the bounds reports nothing. -/
theorem rr_supply {w : String} {ps : List CapParam} {got : List CapInfo} {bs : List Check.Bound}
    {l : Nat} {t : St} (hv : ∀ x ∈ (ps.zip got).zip bs, x.2.violations x.1.2.sig true = []) :
    (Check.supplyCheck w ps got bs l).run t = ((), t) := by
  apply rr_run
  unfold Check.supplyCheck
  apply wp_bind
  refine wp_mono (rr_forIn_id _ t fun x hx t1 => ?_) fun _ t' ht => ⟨rfl, ht⟩
  obtain ⟨⟨p, c⟩, b⟩ := x
  dsimp only
  rw [hv _ hx]
  exact ⟨rfl, rfl⟩

/-- A trace with arguments, its prefix re-run where the arguments end (`sY`): the arguments keep
the bindings, the program, the known summaries and the mute counter. -/
noncomputable def WithTrA.toTr {m l : Nat} {c hn : String} {caps : List String} {a : Expr} {as : List Expr}
    {body : Expr} {s : St} {i : Check.Info} {s' : St} (tr : WithTrA m l c hn caps a as body s i s')
    (hm : s.mute = 0) (hb : binds tr.sY.ctx = binds s.ctx) (hk : Keeps s tr.sY) :
    WithTr m l c hn caps body tr.sY i s' :=
  have hr := call_qs_resolveCaps (names := caps) (l := l) hm
  have hsR : tr.sR = s ∧ ∃ got, some tr.inst = some got ∧ got.length = caps.length ∧
      ∀ x c, (x, c) ∈ caps.zip got → ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.cap c) := by
    unfold QS at hr; rw [tr.resolve.1] at hr; exact hr tr.resolve.2
  have hmR : tr.sR.mute = 0 := by rw [hsR.1]; exact hm
  have hmt := call_qs_matchCapParams (ps := tr.h.caps) (got := tr.inst) (l := l) hmR
  have hM : tr.sM = tr.sR ∧ true = true ∧ tr.h.caps.length = tr.inst.length ∧
      ∀ cp c, (cp, c) ∈ tr.h.caps.zip tr.inst → cp.effect = c.sig.effect := by
    unfold QS at hmt; rw [tr.match_.1] at hmt; exact hmt tr.match_.2
  have hsup : ∃ w, ∀ x ∈ (tr.h.caps.zip tr.inst).zip (with_ifaceOf s tr.h).bounds,
      x.2.violations x.1.2.sig true = [] := by
    obtain ⟨w, sH, hSH, hrun, hq⟩ := tr.supply
    have hmH : sH.mute = 0 := by rw [hSH.keeps.mute, hM.1, hmR]
    have hs := call_qs_supplyCheck (w := w) (ps := tr.h.caps) (got := tr.inst)
      (bs := (with_ifaceOf s tr.h).bounds) (l := l) hmH
    unfold QS at hs; rw [hrun] at hs
    exact ⟨w, (hs hq).2⟩
  have hif : with_ifaceOf tr.sY tr.h = with_ifaceOf s tr.h := by
    unfold with_ifaceOf; rw [hk.known, hk.prog]
  have hcH : tr.core.h = tr.h := tr.hcore.1
  have hcI : tr.core.inst = tr.inst := tr.hcore.2
  { tr.core with
    sR := tr.sY, sM := tr.sY, sB := tr.sY, sS := tr.sigRun.choose, aeff := tr.aeff,
    resolve := ⟨by
        obtain ⟨-, got, hg, hlen, hbn⟩ := hsR
        cases hg
        rw [hcI]
        exact rr_resolve hlen fun x c h => by rw [hb]; exact hbn x c h, rfl⟩,
    match_ := ⟨by rw [hcH, hcI]; exact rr_match hM.2.2.1 hM.2.2.2, rfl⟩,
    supply := ⟨hsup.choose, tr.sY, Same.refl _, by
        rw [hcH, hcI, hif]; exact rr_supply hsup.choose_spec, rfl⟩,
    sigRun := by rw [hcH, hcI]; exact tr.sigRun.choose_spec,
    value := tr.value }

end KW.Refine
