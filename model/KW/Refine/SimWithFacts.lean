/-
What a `with` reads of its handler's published facts (decision 334): the signatures W₂ supplies
are narrower than the handler's bounds when R-Bound is quiet (`sigsLe_of_supply`), the signature
`handlerSig` gives whatever it reports, and the `with`'s type against a fixed answer; where its
escapes are recorded is `SimWithEsc.lean`'s.
-/
module

public import KW.Refine.SimWithTraceQuiet
public import KW.Refine.SimWithGoodBase
public import KW.Refine.SimWithEsc

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy Summary Bound Cause)

section
variable {γ δ β : Type}
theorem wp_forIn_pre {xs : List γ} {init : δ} {f : γ → δ → Check.M (ForInStep δ)}
    {g : δ → Check.M β} {s : St} {Q : β → St → Prop} (I : List γ → δ → Prop)
    (hf : ∀ a ∈ xs, ∀ pre b t, I pre b → WP (f a b) t fun r _ => ∃ b', r = .yield b' ∧ I (pre ++ [a]) b')
    (hi : I [] init) (hg : ∀ b t, I xs b → WP (g b) t Q) : WP (forIn xs init f >>= g) s Q := by
  have key : ∀ (ys pre : List γ) (b : δ) (s : St), pre ++ ys = xs → I pre b →
      WP (forIn ys b f >>= g) s Q := by
    intro ys
    induction ys with
    | nil => intro pre b s hp hb; simp only [List.append_nil] at hp; subst hp; exact hg b s hb
    | cons a ys ih =>
      intro pre b s hp hb
      rw [List.forIn_cons, bind_assoc]
      apply wp_bind
      refine wp_mono (hf a (by rw [← hp]; simp) pre b s hb) fun r t ⟨b', hr, hI⟩ => ?_
      subst hr
      exact ih (pre ++ [a]) b' t (by rw [← hp]; simp) hI
  exact key xs [] init s rfl hi
end

/-- The signature `handlerSig` gives, whatever it reports: the handler's effect and, when every op
has a clause, each op at its clause's kind. -/
theorem wa_handlerSig_val {h : HandlerDecl} {ed : EffectDecl} {inst : List CapInfo} (t : St)
    (hcl : ∀ o ∈ ed.ops, (h.clauses.find? (·.op == o.name)).isSome = true) :
    WP (Check.handlerSig h ed inst) t fun sig _ =>
      sig.effect = h.effect ∧ sig.kinds = ed.ops.map (wa_kindOf h) := by
  unfold Check.handlerSig
  refine wp_forIn_pre (fun pre (k : List (String × Kind)) => k = pre.map (wa_kindOf h)) ?_ rfl ?_
  · intro o ho pre k t hk
    have hval : ∀ cl, h.clauses.find? (·.op == o.name) = some cl →
        k ++ [(o.name, cl.kind)] = List.map (wa_kindOf h) (pre ++ [o]) := by
      intro cl hf; rw [hk]; simp [wa_kindOf, hf]
    wp_let
    split
    · rename_i hn
      have := hcl o ho; rw [hn] at this; cases this
    · rename_i cl hf
      wp_let
      · intro _ _; exact ⟨_, rfl, hval cl hf⟩
      · intro jp hjp
        refine wp_ite (fun _ => ?_) (fun _ => ?_)
        · apply wp_bind; exact hjp _ _
        · exact hjp _ _
  · intro k t hk
    wp_let
    apply wpi_bind (inert_diverges _); intro _ _ _ _
    wp_let; wp_let
    exact ⟨rfl, hk⟩

theorem same_of_w4 : ∀ {a : Ty}, W4.tyW4 a = true → ∀ {w : CTy}, (CTy.of a).same w = true →
    w = CTy.of a
  | .ref u, ha, w, h => by
    cases w with
    | ref w' =>
      simp only [CTy.of, CTy.same] at h
      rw [same_of_w4 (by simpa [W4.tyW4] using ha) h]; rfl
    | _ => simp [CTy.of, CTy.same] at h
  | .unit, _, w, h | .int, _, w, h | .bool, _, w, h | .str, _, w, h | .struct _, _, w, h
  | .enum _, _, w, h => by cases w <;> simp_all [CTy.same, CTy.of]
  | .never, ha, _, _ | .cont .., ha, _, _ | .queue .., ha, _, _ => by
    simp [W4.tyW4, W2.tyW2] at ha

set_option maxHeartbeats 4000000 in
/-- A quiet `answerCheck` against a fixed W₄ answer type: the `with` takes it, and a body that
completes has it. -/
theorem wa_qs_answerFixed {hi : Check.HandlerIface} {a : Ty} (hfix : hi.answer = .fixed (CTy.of a))
    (ha : W4.tyW4 a = true) {hn : String} {bty : CTy} {l : Nat} {t : St} (hm : t.mute = 0)
    (hb : bty.hasErr = false) :
    QS (Check.answerCheck hi hn bty l) t fun w _ => w = CTy.of a ∧ (bty ≠ .never → bty = CTy.of a) := by
  have hu : (CTy.of a).hasErr = false := CTy.of_hasErr a
  unfold Check.answerCheck
  simp only [hfix]
  qs_bindc
  apply qs_prog
  intro _ _
  by_cases hn : bty = .never
  · subst hn
    have hj : CTy.never.join (CTy.of a) = some (CTy.of a) := by
      cases a <;> simp_all [W4.tyW4, W2.tyW2, CTy.join, CTy.of]
    have hc : ((CTy.never == CTy.never || CTy.never == CTy.fresh) && (CTy.never.join (CTy.of a)).isSome) = true := by
      rw [hj]; rfl
    rw [if_pos hc]
    exact qs_pure ⟨by simp [hj], fun h => absurd rfl h⟩
  · by_cases hf : bty = .fresh
    · subst hf
      have hj : CTy.fresh.join (CTy.of a) = none := by
        cases a <;> simp_all [W4.tyW4, W2.tyW2, CTy.join, CTy.of, CTy.same, CTy.ownedIn]
      have hc : ¬ ((CTy.fresh == CTy.never || CTy.fresh == CTy.fresh) && (CTy.fresh.join (CTy.of a)).isSome) = true := by
        rw [hj]; simp
      rw [if_neg hc]
      have hs : (!(CTy.of a).hasErr && !CTy.fresh.hasErr && !(CTy.of a).same CTy.fresh) = true := by
        rw [hu]; cases a <;> simp_all [W4.tyW4, W2.tyW2, CTy.of, CTy.same, CTy.hasErr]
      rw [if_pos hs]; exact qs_err_bind hm (fun _ => by fr_tac)
    · have hc : ¬ ((bty == CTy.never || bty == CTy.fresh) && (bty.join (CTy.of a)).isSome) = true := by
        simp [hn, hf]
      rw [if_neg hc]
      by_cases hs : (!(CTy.of a).hasErr && !bty.hasErr && !(CTy.of a).same bty) = true
      · rw [if_pos hs]; exact qs_err_bind hm (fun _ => by fr_tac)
      · rw [if_neg hs]
        have hsm : (CTy.of a).same bty = true := by simpa [hu, hb] using hs
        have := same_of_w4 ha hsm
        exact qs_pure ⟨this, fun _ => this⟩

theorem fx_conf_trans {a b c : Kind} (h1 : Check.kindConforms a b = true) (h2 : W2.kindLe b c = true) :
    W2.kindLe a c = true := by
  cases a <;> cases b <;> cases c <;> revert h1 h2 <;> decide

/-- No violation of a bound `b` by `ci` (R-Bound quiet): every op `b` lists that `ci` serves, it
serves at `b`'s kind or a stricter one. -/
theorem fx_conforms {b : Bound} {ci : CapSig} (hv : b.violations ci true = []) {op : String}
    {bk kc : Kind} (hb : b.sig.kinds.lookup op = some bk) (hc : ci.kinds.lookup op = some kc) :
    Check.kindConforms bk kc = true := by
  unfold Check.Bound.violations at hv
  simp only [List.append_eq_nil_iff] at hv
  have h0 := hv.1.1.1.1.1
  rw [List.filterMap_eq_nil_iff] at h0
  have := h0 (op, bk) (W2.lookup_mem hb)
  simp only [hc] at this
  cases h : Check.kindConforms bk kc
  · rw [h] at this; simp at this
  · rfl

/-- Capabilities narrower than those supplied, which satisfy the handler's bounds (R-Bound quiet),
are narrower than the bounds. -/
theorem sigsLe_of_supply {p : Program} {caps : List CapParam} {inst : List CapInfo}
    {sigs : List W2.Sig} {bs : List Bound}
    (hl1 : sigs.length = inst.length) (hl2 : caps.length = inst.length) (hl3 : bs.length = caps.length)
    (hrel : ∀ (j : Nat) sg (ci : CapInfo), sigs[j]? = some sg → inst[j]? = some ci → SigRel p sg ci.sig ∧
      ∀ op ∈ sg.kinds.map (·.1), op ∈ (W2.effOps p sg.effect).map (·.name))
    (heff : ∀ cp ci, (cp, ci) ∈ caps.zip inst → cp.effect = ci.sig.effect)
    (hb : ∀ cb ∈ caps.zip bs, cb.2.sig.effect = cb.1.effect ∧
      (∀ op ∈ cb.2.sig.kinds.map (·.1), op ∈ (W2.effOps p cb.1.effect).map (·.name)) ∧
      ∀ od ∈ W2.effOps p cb.1.effect, (cb.2.sig.kinds.lookup od.name).isSome = true)
    (hv : ∀ x ∈ (caps.zip inst).zip bs, x.2.violations x.1.2.sig true = []) :
    SigsLe sigs bs := by
  refine ⟨by omega, fun j sg b hsg hbj => ?_⟩
  have hj : j < inst.length := by rw [← hl1]; exact (List.getElem?_eq_some_iff.mp hsg).1
  obtain ⟨ci, hci⟩ : ∃ ci, inst[j]? = some ci := ⟨inst[j], List.getElem?_eq_getElem hj⟩
  obtain ⟨cp, hcp⟩ : ∃ cp, caps[j]? = some cp := ⟨caps[j]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  have hz1 : (cp, ci) ∈ caps.zip inst :=
    List.mem_iff_getElem?.mpr ⟨j, List.getElem?_zip_eq_some.mpr ⟨hcp, hci⟩⟩
  have hz2 : (cp, b) ∈ caps.zip bs :=
    List.mem_iff_getElem?.mpr ⟨j, List.getElem?_zip_eq_some.mpr ⟨hcp, hbj⟩⟩
  have hz3 : ((cp, ci), b) ∈ (caps.zip inst).zip bs :=
    List.mem_iff_getElem?.mpr ⟨j, List.getElem?_zip_eq_some.mpr
      ⟨List.getElem?_zip_eq_some.mpr ⟨hcp, hci⟩, hbj⟩⟩
  obtain ⟨⟨hok, hle⟩, hops⟩ := hrel j sg ci hsg hci
  have he1 := heff cp ci hz1
  obtain ⟨hbe, hbops, hball⟩ := hb (cp, b) hz2
  have hvj := hv _ hz3
  dsimp only at hbe hbops hball hvj
  refine ⟨by rw [hle.1, ← he1, hbe], fun op k hk => ?_, fun op kw hk => ?_⟩
  · obtain ⟨kc, hkc, hlek⟩ := hle.2.1 op k hk
    have hop : op ∈ (W2.effOps p cp.effect).map (·.name) := by
      rw [he1, ← hle.1]; exact hops op (List.mem_map.mpr ⟨(op, k), W2.lookup_mem hk, rfl⟩)
    obtain ⟨od, hod, rfl⟩ := List.mem_map.mp hop
    obtain ⟨bk, hbk⟩ := Option.isSome_iff_exists.mp (hball od hod)
    exact ⟨bk, hbk, fx_conf_trans (fx_conforms hvj hbk hkc) hlek⟩
  · have hop := hbops op (List.mem_map.mpr ⟨(op, kw), W2.lookup_mem hk, rfl⟩)
    obtain ⟨od, hod, rfl⟩ := List.mem_map.mp hop
    rw [he1] at hod
    obtain ⟨kc, hkc⟩ := Option.isSome_iff_exists.mp (hok od hod)
    exact hle.2.2 od.name kc hkc

theorem with_ifaceOf_known {s : St} {h : HandlerDecl} {sm : Summary}
    (hk : s.known.lookup (.handler h.name) = some sm) : with_ifaceOf s h = sm := by
  unfold with_ifaceOf; rw [hk]; rfl

theorem with_hi_known {s : St} {h : HandlerDecl} {sm : Summary} {hi : Check.HandlerIface}
    (hk : s.known.lookup (.handler h.name) = some sm) (hh : sm.handler = some hi) : with_hi s h = hi := by
  unfold with_hi; rw [with_ifaceOf_known hk, hh]; rfl

/-- The ops of a signature W₂ binds are its effect's. -/
theorem sigU_ops {p : Program} {C : W2.Cert} {K : List (Check.Inst × Summary)} (hk : KnownOK p C K)
    {sg : W2.Sig} (hs : sg ∈ SigU p C) : ∀ op ∈ sg.kinds.map (·.1), op ∈ (W2.effOps p sg.effect).map (·.name) := by
  intro op hop
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨fd, hfd, hsg⟩ := List.mem_flatMap.mp hs
    obtain ⟨sm, -, hfs, -, hlen, hcb⟩ := hk.fns fd hfd
    rw [hfs] at hsg
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hsg
    obtain ⟨b, hb, rfl⟩ := pauseB_get hj
    have hjl : j < fd.caps.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hb).1
    have hz : (fd.caps[j], b) ∈ fd.caps.zip sm.bounds :=
      List.mem_iff_getElem?.mpr ⟨j, List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem hjl, hb⟩⟩
    obtain ⟨he, -, hops⟩ := hcb _ hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hop
    replace hx := (mem_sigPause.mp hx).1
    show x.1 ∈ (W2.effOps p b.sig.effect).map (·.name)
    rw [he]; exact hops x.1 (List.mem_map_of_mem hx)
  · rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨h, -, rfl⟩ := List.mem_map.mp hs
      simp only [W2.handlerSig, List.map_map] at hop ⊢
      obtain ⟨od, hod, rfl⟩ := List.mem_map.mp hop
      exact List.mem_map_of_mem hod
    · rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨h, -, rfl⟩ := List.mem_map.mp hs
        simp only [W2.finSig, W2.handlerSig] at hop ⊢
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hop
        obtain ⟨od, hod, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
        exact List.mem_map_of_mem hod
      · obtain ⟨e, he, hsg⟩ := List.mem_flatMap.mp hs
        exact hk.ops e he sg hsg op hop

/-- A cause of an edge kept by a level filter. -/
theorem abortsWhy_filter {e : Check.Eff} {t lv : Int} {c : Cause} (h : c ∈ e.abortsWhy (· == t))
    (ht : t < lv) (S : List (Int × Option Nat)) :
    c ∈ ({ e with aborts := e.aborts.filter (·.1 < lv), susp := S } : Check.Eff).abortsWhy (· == t) := by
  obtain ⟨⟨s, hm⟩, hc⟩ := mem_abortsWhy.mp h
  exact mem_abortsWhy.mpr ⟨⟨s, List.mem_filter.mpr ⟨hm, by simpa using ht⟩⟩, hc⟩

/-- The signatures of capability arguments weir resolves to capabilities it binds: each narrower
than the capability bound, found as a capability or an instance (decision 2483: by `capSig`). -/
theorem corr_capSigs {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} (h : Corr p s f G cm bs Γ mk) :
    ∀ (cs : List String) (inst : List CapInfo), cs.length = inst.length →
      (∀ x ci, (x, ci) ∈ cs.zip inst → (bs.find? (·.1 == x)).map (·.2) = some (.cap ci)) →
      (∀ x ∈ cs, x ≠ "self") → ∃ sigs, W2.capSigs Γ cs = some sigs ∧ sigs.length = inst.length ∧
        ∀ (j : Nat) (sg : W2.Sig) (ci : CapInfo), sigs[j]? = some sg → inst[j]? = some ci →
          SigRel p sg ci.sig ∧ ∃ x, cs[j]? = some x ∧ capSig (Γ.find x) = some sg
  | [], [], _, _, _ => ⟨[], rfl, rfl, fun j sg ci h => by simp at h⟩
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | x :: cs, ci :: inst, hl, hb, hs => by
    obtain ⟨sg, h1, hr⟩ := call_corr_find_cap h (hs x (by simp)) (hb x ci (by simp))
    obtain ⟨sigs, h2, hlen, hrel⟩ := corr_capSigs h cs inst (by simpa using hl)
      (fun y d hy => hb y d (by simp [hy])) (fun y hy => hs y (by simp [hy]))
    refine ⟨sg :: sigs, ?_, by simp [hlen], fun j sg' ci' hj hc => ?_⟩
    · rcases capSig_cases h1 with he | ⟨i, he, rfl⟩ <;> simp [W2.capSigs, he, h2]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj hc
      subst hj hc; exact ⟨hr, x, rfl, h1⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj hc
      obtain ⟨a, y, hy, hf⟩ := hrel j sg' ci' hj hc
      exact ⟨a, y, by simpa using hy, hf⟩

end KW.Refine
