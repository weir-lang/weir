/-
A handler's body instance (`chkHandlerBody`): a quiet run gives R-Conform for its clauses and,
under the units' invariants, the certificate pair of every list of signatures W₂ may supply that
is narrower than its bounds (`handler_qs`, decision 334): Δ_inst bound at their
indices with fresh consecutive uids, its clauses and `finally` checked under them (`ClauseAt`,
`fin_site`), and their escapes published by index (`cert_ok`).
-/
module

public import KW.Refine.SimHandlerBase
public import KW.Refine.SimWithGood

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy Summary Bound)

/-- A capability's info re-levelled at its index (`chkHandlerBody`'s Δ_inst). -/
def hRelevel (k : Nat) : List CapInfo → List CapInfo
  | [] => []
  | c :: cs => { c with level := (k : Int) } :: hRelevel (k + 1) cs

theorem capRel_shape : ∀ {L : List (CapParam × CapSig)} {bs : List (String × Binding)},
    UnitF2 CapRel L bs → ∃ cis : List CapInfo, bs = (L.zip cis).map (fun x => (x.1.1.name, Binding.cap x.2)) ∧
      cis.length = L.length ∧ ∀ (j : Nat) q c, L[j]? = some q → cis[j]? = some c → c.sig = q.2
  | _, _, .nil => ⟨[], rfl, rfl, fun j q c h => by simp at h⟩
  | q :: L, (n, b) :: bs, .cons ⟨h1, ci, h2, h3, _⟩ h => by
    obtain ⟨cis, e, hl, hs⟩ := capRel_shape h
    dsimp only at h1 h2
    subst h1 h2
    refine ⟨ci :: cis, by simp [e], by simp [hl], fun j q' c hq hc => ?_⟩
    cases j with
    | zero => simp at hq hc; subst hq hc; exact h3
    | succ j => exact hs j q' c (by simpa using hq) (by simpa using hc)

theorem reidx_shape (names : List String) : ∀ (cis : List CapInfo) (k : Nat),
    names.length = cis.length →
    (((names.zip cis).map (fun x => (x.1, Binding.cap x.2))).zipIdx k).map (fun x =>
      match x.1.2 with
      | Binding.cap c => (x.1.1, Binding.cap { c with level := (x.2 : Int) })
      | b => (x.1.1, b)) = (names.zip (hRelevel k cis)).map (fun x => (x.1, Binding.cap x.2)) := by
  induction names with
  | nil => intro cis k h; cases cis <;> simp_all [hRelevel]
  | cons n names ih =>
    intro cis k h
    cases cis with
    | nil => simp at h
    | cons c cis =>
      simp only [List.zip_cons_cons, List.map_cons, List.zipIdx_cons, hRelevel]
      rw [ih cis (k + 1) (by simpa using h)]

theorem hCaps_shape (names : List String) (cis : List CapInfo) :
    ((names.zip cis).map (fun x => (x.1, Binding.cap x.2))).filterMap (fun x =>
      match x.2 with
      | Binding.cap c => some (x.1, c)
      | _ => none) = names.zip cis := by
  induction names generalizing cis with
  | nil => simp
  | cons n names ih =>
    cases cis with
    | nil => simp
    | cons c cis => simp [ih]

theorem hRelevel_length : ∀ (cis : List CapInfo) (k : Nat), (hRelevel k cis).length = cis.length
  | [], _ => rfl
  | _ :: cis, k => by simp [hRelevel, hRelevel_length cis (k + 1)]

theorem hRelevel_get : ∀ (cis : List CapInfo) (k j : Nat) (c : CapInfo), (hRelevel k cis)[j]? = some c →
    ∃ c0, cis[j]? = some c0 ∧ c = { c0 with level := ((k + j : Nat) : Int) }
  | [], _, _, _, h => by simp [hRelevel] at h
  | c0 :: cis, k, 0, c, h => by simp [hRelevel] at h; exact ⟨c0, rfl, h.symm⟩
  | c0 :: cis, k, j + 1, c, h => by
    simp only [hRelevel, List.getElem?_cons_succ] at h
    obtain ⟨c1, h1, e⟩ := hRelevel_get cis (k + 1) j c h
    exact ⟨c1, by simpa using h1, by rw [e]; congr 2; omega⟩

theorem hRelevel_uid : ∀ (cis : List CapInfo) (k : Nat), (hRelevel k cis).map (·.uid) = cis.map (·.uid)
  | [], _ => rfl
  | _ :: cis, k => by simp [hRelevel, hRelevel_uid cis (k + 1)]

theorem names_zip_map {α β γ : Type} (f : α → γ) : ∀ (L : List (α × β)) (cis : List CapInfo),
    (L.zip cis).map (fun x => (f x.1.1, Binding.cap x.2)) =
      ((L.map fun x => f x.1).zip cis).map (fun x => (x.1, Binding.cap x.2))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: L, c :: cis => by simp [names_zip_map f L cis]

/-- `chkClauses`' clause effects, listed by clause: one that does not run on its perform site, or
that resumes a body, is part of the `with`'s own effect (`at_with`). -/
theorem clauses_atWith {n : Nat} {h : HandlerDecl} {ed : EffectDecl} {inst : List (String × CapInfo)}
    {withTy : CTy} {rE : Check.Eff} {effs : List (Option Check.Eff)} {t : St} :
    QS (Check.chkClauses (n + 1) h ed inst withTy rE effs) t fun r _ =>
      ∀ (k : Nat) cl e, h.clauses[k]? = some cl → r.2.2.1[k]? = some (some e) →
        (Check.isTailLike cl.kind = false ∨ Check.writesResume cl.body = true) → EffLe e r.2.1 := by
  rw [Check.chkClauses]
  refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac) (qs_mono (unit_qs_forIn h.clauses
    (fun done (b : Check.Eff × Check.Eff × List (Option Check.Eff) × Bool × Bool × Nat) _ =>
      b.2.2.1.length = done.length ∧ ∀ (k : Nat) cl e, done[k]? = some cl → b.2.2.1[k]? = some (some e) →
        (Check.isTailLike cl.kind = false ∨ Check.writesResume cl.body = true) → EffLe e b.2.1)
    (fun _ _ => by fr_tac) ?_ h.clauses [] rfl _ t ⟨rfl, fun _ _ _ h => nomatch h⟩)
    fun b _ hI _ _ => qs_pure hI.2)
  intro done cl rest b st _ ⟨hlenI, hdone⟩
  obtain ⟨esc, atw, cls, rd, ri, i⟩ := b
  dsimp only at hlenI hdone ⊢
  -- a step appends the clause's effect, or `none` for a clause of no op
  have hstep : ∀ (x : Option Check.Eff) (a' : Check.Eff),
      (∀ e, x = some e → (Check.isTailLike cl.kind = false ∨ Check.writesResume cl.body = true) →
        EffLe e a') → EffLe atw a' →
      (cls ++ [x]).length = (done ++ [cl]).length ∧
      ∀ (k : Nat) c e, (done ++ [cl])[k]? = some c → (cls ++ [x])[k]? = some (some e) →
        (Check.isTailLike c.kind = false ∨ Check.writesResume c.body = true) → EffLe e a' := by
    intro x a' hx ha
    refine ⟨by simp [hlenI], fun k c e hk he hc => ?_⟩
    rcases Nat.lt_or_ge k done.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hk
      rw [List.getElem?_append_left (by omega)] at he
      exact (hdone k c e hk he hc).trans ha
    · rw [List.getElem?_append_right hge] at hk
      have hk0 : k - done.length = 0 := by
        rcases Nat.eq_zero_or_pos (k - done.length) with h0 | h0
        · exact h0
        · rw [List.getElem?_eq_none (by simp; omega)] at hk; cases hk
      rw [hk0] at hk; simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
      rw [List.getElem?_append_right (by omega), hlenI, hk0] at he
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      exact hx e he hc
  split
  · rename_i op hop
    refine qs_bind' (inert_chkClause _ _ _ _ _ _ _ _).fr (fun _ => by fr_tac)
      (qs_mono (show QS (Check.chkClause n h cl op inst withTy rE (effs[i]?).join) st (fun _ _ => True)
        from fun _ => trivial) fun r _ _ _ _ => ?_)
    have hI := hstep (some r.eff)
      (atw.join (if (Check.isTailLike cl.kind && !Check.writesResume cl.body) = true then
        { r.eff with aborts := [] } else r.eff))
      (fun e he hc => by
        cases he
        have : (Check.isTailLike cl.kind && !Check.writesResume cl.body) = false := by
          rcases hc with hc | hc <;> simp [hc]
        rw [this]; exact effLe_join_right _ _)
      (effLe_join_left _ _)
    split
    · exact qs_pure ⟨_, rfl, hI⟩
    · exact qs_pure ⟨_, rfl, hI⟩
  · exact qs_pure ⟨_, rfl, hstep none atw (fun e he => nomatch he) (EffLe.refl _)⟩

/-- What a quiet run of a handler's body instance gives: R-Conform for its clauses, the `with`'s
own part of its facts (`CertOK.atWith`), and, under the invariants of the units, the certificate
pair of every list of signatures narrower than its bounds (decision 334) under which `finally`
converts to `check₂`'s context (`FinConv`) and the certificate's pair states the permissive op
results (`certResults`, decision 1512). -/
def HPost (p : Program) (C : W2.Cert) (h : HandlerDecl) (b : Check.UnitBounds) (s : St)
    (sm : Summary) : Prop :=
  (∀ ed, Check.effectDecl p h.effect = some ed → ∀ o ∈ ed.ops, ∃ cl,
    h.clauses.find? (·.op == o.name) = some cl ∧ Check.kindConforms o.kind cl.kind = true) ∧
  ∃ hi, sm.handler = some hi ∧ sm.bounds = b.caps ∧
    (∀ (k : Nat) cl e, h.clauses[k]? = some cl → hi.facts.clauses[k]? = some (some e) →
      (Check.isTailLike cl.kind = false ∨ Check.writesResume cl.body = true) →
      ∀ (t : Int) c, c ∈ e.abortsWhy (· == t) → c ∈ hi.facts.esc.abortsWhy (· == t)) ∧
    (Glob p C s → (∀ t, hi.answer = .fixed t → t.hasErr = false ∧ t ≠ .never) → ∀ sigs : List W2.Sig,
      (∀ sg ∈ sigs, sg ∈ SigU p C) → SigsLe sigs b.caps →
      (∀ fb, h.finBody = some fb → FinConv p C h fb sigs) →
      ((W2.findCert C h.name sigs).map (·.results)).getD [] = certResults h →
      W2.certOk p C (certEntry h sigs hi) = true)

set_option maxHeartbeats 16000000 in
theorem handler_qs {p : Program} {C : W2.Cert} {h : HandlerDecl} {b : Check.UnitBounds} {s : St}
    (hall : ∀ m ≤ Check.fuel, All p C m) (htail : ∀ m ≤ Check.fuel, TailB p C m)
    (hside : W3.W3Side p) (hp : s.prog = p) (hm : s.mute = 0)
    (hh : Check.handlerDecl p h.name = some h) (hbl : b.caps.length = h.caps.length)
    (hbok : ∀ x ∈ b.caps, CapOK p x.sig) (hfuel : FuelOK p) :
    QS (Check.chkHandlerBody Check.fuel h b) s fun sm _ => HPost p C h b s sm := by
  have hhm : h ∈ p.handlers := List.mem_of_find?_eq_some hh
  apply wp_qs
  unfold Check.chkHandlerBody
  apply wp_modify
  apply wp_prog
  wp_let
  split
  next ed hed =>
    apply wpk_bind (fr_bindCaps _ _)
    intro r s1 hr hk1
    obtain ⟨scope0, capNodes⟩ := r
    dsimp -zeta only
    wp_leq; intro sc0 hsc0
    apply wpk_bind (fr_pushScope _)
    intro _ s2 h2 hk2
    apply wpk_bind (fr_modifyCtx _)
    intro _ s3 h3 hk3
    wp_leq; intro instCaps hic
    wp_leq; intro inst hinst
    apply wp_getCtx
    wp_leq; intro myLevel hml
    apply wpi_bind (inert_handlerSig _ _ _)
    intro sig s4 h4 hs4
    apply wpi_bind (inert_precheck _ _ _ _)
    intro x s5 h5 hs5
    obtain ⟨results, effs, excess⟩ := x
    dsimp -zeta only
    apply wpk_bind (fr_newLocal _ _ _)
    intro node s6 h6 hk6
    apply wpk_bind (fr_newLocal _ _ _)
    intro state s7 h7 hk7
    apply wpk_bind fr_freshUid
    intro uid s8 h8 hk8
    apply wpi_bind (inert_sigWhy _ _)
    intro why s9 h9 hs9
    wp_leq; intro info hinfo
    wp_leq; intro env henv
    wp_leq; intro only honly
    wp_leq; intro rE0 hrE0
    apply wpi_bind (inert_forIn fun _ _ => by in_tac)
    intro rE s10 hrE hs10
    wp_leq; intro rE' hrE'
    apply wpi_bind (inert_clauseWithTy _ _ _ _)
    intro cw s11 hcw hs11
    wp_jpi (fun _ (hiW : Check.HandlerIface) s12 => s12 = s11 ∧
      ((∃ t, cw = some t ∧ hiW.answer = .fixed t) ∨ (cw = none ∧ hiW.answer = .open_ b.answer)))
    · intro _ hiW s12 ⟨e12, hansW⟩
      wp_leq; intro withTy hwt
      wp_let
      wp_jpi (fun _ (fin? : Option (Check.Eff × Nat)) t0 => Same s12 t0 ∧
        ((h.finBody = none ∧ fin? = none) ∨ ∃ fb fe fo, h.finBody = some fb ∧
          (Check.chkFinally Check.fuel h fb info instCaps withTy rE').run s12 = ((fe, fo), t0) ∧
          fin? = some (fe, h.finLine)))
      · intro _ fin? t0 ⟨hS0, hfin⟩
        apply wpk_bind (fr_chkClauses _ _ _ _ _ _ _)
        intro x t1 hcls hk1'
        obtain ⟨esc, atw, cls, rD, rI⟩ := x
        dsimp -zeta only
        wp_leq; intro facts hfacts
        wp_leq; intro hiF hhiF
        wp_jpi (fun _ t2 => t2 = t1 ∨ (Keeps t1 t2 ∧ t1.diags.length < t2.diags.length))
        · intro _ t2 ht2
          refine wpk_takeWithin (P := HPost p C h b s) fun _ hq => ?_
          subst e12
          -- every step reported nothing
          have hl0 : ({ s with ctx := {}, flow := {}, aborted := [], handed := [] } : St).diags = s.diags := rfl
          have hl0' : ({ s with ctx := {}, flow := {}, aborted := [], handed := [] } : St).diags.length =
            s.diags.length := rfl
          have hq1 := hq.len
          len_facts
          have ht2' : t2 = t1 := by
            rcases ht2 with h | ⟨_, hlt⟩
            · exact h
            · exfalso; omega
          subst ht2'
          have q01 : Quiet { s with ctx := {}, flow := {}, aborted := [], handed := [] } s1 :=
            quiet_of_len hk1 (by rw [hl0]; omega)
          have q34 : Quiet s3 s4 := quiet_of_len hs4.keeps (by omega)
          have qF : Quiet s12 t0 := quiet_of_len hS0.keeps (by omega)
          have qC : Quiet t0 t2 := quiet_of_len hk1' (by omega)
          -- mute, program and known summaries along the run
          have hm3 : s3.mute = 0 := by rw [hk3.mute, hk2.mute, hk1.mute]; exact hm
          have hm11 : s12.mute = 0 := by
            rw [hs11.keeps.mute, hs10.keeps.mute, hs9.keeps.mute, hk8.mute, hk7.mute, hk6.mute,
              hs5.keeps.mute, hs4.keeps.mute]; exact hm3
          have hp3 : s3.prog = p := by rw [hk3.prog, hk2.prog, hk1.prog]; exact hp
          have hp11 : s12.prog = p := by
            rw [hs11.keeps.prog, hs10.keeps.prog, hs9.keeps.prog, hk8.prog, hk7.prog, hk6.prog,
              hs5.keeps.prog, hs4.keeps.prog]; exact hp3
          have hk11 : s12.known = s.known := by
            rw [hs11.keeps.known, hs10.keeps.known, hs9.keeps.known, hk8.known, hk7.known, hk6.known,
              hs5.keeps.known, hs4.keeps.known, hk3.known, hk2.known, hk1.known]
          -- the context: Δ_inst bound at levels below `n`, the current level `n`
          have e3 : s3 = _ := (congrArg Prod.snd h3).symm
          rw [run_modifyCtx_snd] at e3
          have hl3 : s3.ctx.level = h.caps.length := by rw [e3]
          have e6 : s6 = _ := (congrArg Prod.snd h6).symm
          rw [run_newLocal] at e6
          have e7 : s7 = _ := (congrArg Prod.snd h7).symm
          rw [run_newLocal] at e7
          have e8 : s8 = _ := (congrArg Prod.snd h8).symm
          have eu : uid = s7.nextUid := (congrArg Prod.fst h8).symm
          have hl11 : s12.ctx.level = h.caps.length := by
            rw [hs11.ctx, hs10.ctx, hs9.ctx, e8]; show s7.ctx.level = _
            rw [e7]; show s6.ctx.level = _
            rw [e6]; show s5.ctx.level = _
            rw [hs5.ctx, hs4.ctx, hl3]
          have hlt0 : t0.ctx.level = h.caps.length := by rw [hS0.ctx, hl11]
          -- Δ_inst
          have hb1 := unit_qs_bindCaps h.caps (b.caps.map (·.sig))
            ({ s with ctx := {}, flow := {}, aborted := [], handed := [] } : St)
          unfold QS at hb1; rw [hr] at hb1
          obtain ⟨hcapsR, -, -⟩ := hb1 q01
          have hb1' := unit_qs_bindCaps' h.caps (b.caps.map (·.sig))
            ({ s with ctx := {}, flow := {}, aborted := [], handed := [] } : St)
          unfold QS at hb1'; rw [hr] at hb1'
          obtain ⟨-, -, -, hesc0, -⟩ := hb1' q01
          have hu := bindCaps_uids h.caps (b.caps.map (·.sig))
            ({ s with ctx := {}, flow := {}, aborted := [], handed := [] } : St)
          unfold WP at hu; rw [hr] at hu
          obtain ⟨hu1, hu2⟩ := hu
          have hcaps : UnitF2 CapRel (h.caps.zip (b.caps.map (·.sig))) scope0 := by
            simpa using fin_f2_rev hcapsR
          obtain ⟨cis, hsc, hcisl, hcis⟩ := capRel_shape hcaps
          have hzl : (h.caps.zip (b.caps.map (·.sig))).length = h.caps.length := by simp [hbl]
          have hnm : (h.caps.zip (b.caps.map (·.sig))).map (fun x => x.1.name) = h.caps.map (·.name) := by
            rw [show (fun x : CapParam × CapSig => x.1.name) = (fun c : CapParam => c.name) ∘ Prod.fst from rfl,
              ← List.map_map, List.map_fst_zip (by simp [hbl])]
          rw [names_zip_map (fun c : CapParam => c.name), hnm] at hsc
          have hcl' : (h.caps.map (·.name)).length = cis.length := by simp [hcisl, hzl]
          have hsc0' : sc0 = ((h.caps.map (·.name)).zip (hRelevel 0 cis)).map (fun x => (x.1, Binding.cap x.2)) := by
            rw [hsc0, hsc]; exact reidx_shape _ cis 0 hcl'
          have hicE : instCaps = (h.caps.map (·.name)).zip (hRelevel 0 cis) := by
            rw [hic, hsc0']; exact hCaps_shape _ _
          have hinstE : inst = hRelevel 0 cis := by
            rw [hinst, hicE, List.map_snd_zip (by simp [hRelevel_length, hcisl, hzl])]
          have hicE' : instCaps = (h.caps.map (·.name)).zip inst := by rw [hicE, hinstE]
          have hilen : inst.length = h.caps.length := by rw [hinstE, hRelevel_length, hcisl, hzl]
          have hlev : ∀ (j : Nat) ci, inst[j]? = some ci → ci.level = j ∧ ci.sig = (b.caps[j]?.map (·.sig)).getD ci.sig := by
            intro j ci hci
            rw [hinstE] at hci
            obtain ⟨c0, hc0, rfl⟩ := hRelevel_get cis 0 j ci hci
            have hjl : j < (h.caps.zip (b.caps.map (·.sig))).length := by
              rw [← hcisl]; exact (List.getElem?_eq_some_iff.mp hc0).1
            have hq0 := hcis j _ c0 (List.getElem?_eq_getElem hjl) hc0
            refine ⟨by simp, ?_⟩
            have hjb : j < b.caps.length := by simp at hjl; omega
            simp only [List.getElem?_eq_getElem hjb, Option.map_some, Option.getD_some]
            rw [hq0]; simp
          have hcu : scope0.map capUid = cis.map (·.uid) := by
            rw [hsc, List.map_map]
            have e : (capUid ∘ fun x : String × CapInfo => (x.1, Binding.cap x.2)) = (fun x : CapInfo => x.uid) ∘ Prod.snd := rfl
            rw [e, ← List.map_map, List.map_snd_zip (by rw [hcl']; exact Nat.le_refl _)]
          have huidN : inst.map (·.uid) = List.range' s.nextUid h.caps.length := by
            rw [hinstE, hRelevel_uid, ← hcu, hu1, hzl]
          -- Δ_inst's capabilities are given no escapes
          have hinstEsc : ∀ ci ∈ inst, ci.escapes = [] := by
            intro ci hci
            obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hci
            rw [hinstE] at hj
            obtain ⟨c0, hc0, rfl⟩ := hRelevel_get cis 0 j ci hj
            obtain ⟨n, hn⟩ : ∃ n, (h.caps.map (·.name))[j]? = some n :=
              ⟨_, List.getElem?_eq_getElem (by rw [hcl']; exact (List.getElem?_eq_some_iff.mp hc0).1)⟩
            exact hesc0 _ (by
              rw [hsc]
              exact List.mem_map.mpr ⟨(n, c0), List.mem_iff_getElem?.mpr
                ⟨j, List.getElem?_zip_eq_some.mpr ⟨hn, hc0⟩⟩, rfl⟩) c0 rfl
          -- the `with`'s own part of the facts
          have hAW := clauses_atWith (n := 9999) (h := h) (ed := ed) (inst := instCaps) (withTy := withTy)
            (rE := rE') (effs := effs) (t := t0)
          have hcl2 : (Check.chkClauses (9999 + 1) h ed instCaps withTy rE' effs).run t0 =
              ((esc, atw, cls, rD, rI), t2) := hcls
          unfold QS at hAW; rw [hcl2] at hAW
          have hAW2 := hAW qC
          have hfc : hiF.facts = Check.exportFacts facts (inst.map (·.uid)) uid := by rw [hhiF]
          have hfcl : facts.clauses = cls := by rw [hfacts]
          have hfesc : facts.esc = atw := by rw [hfacts]
          have hatw : ∀ (k : Nat) cl e, h.clauses[k]? = some cl → hiF.facts.clauses[k]? = some (some e) →
              (Check.isTailLike cl.kind = false ∨ Check.writesResume cl.body = true) →
              ∀ (t : Int) c, c ∈ e.abortsWhy (· == t) → c ∈ hiF.facts.esc.abortsWhy (· == t) := by
            intro k cl e hk he hn t c hc
            rw [hfc, exportFacts_clauses, hfcl, List.getElem?_map] at he
            rw [hfc, exportFacts_esc, hfesc]
            obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp he
            obtain ⟨e0, rfl, rfl⟩ := Option.map_eq_some_iff.mp hxe
            exact mem_abortsWhy_canon.mpr
              (export_effLe (hAW2 k cl e0 hk hx hn) t c (mem_abortsWhy_canon.mp hc))
          -- R-Conform: the handler signature, checked quietly
          have hed' : Check.effectDecl p h.effect = some ed := by rw [← hp]; exact hed
          have r3 := wa_qs_handlerSig (h := h) (ed := ed) (inst := inst) hm3
          unfold QS at r3; rw [h4] at r3
          obtain ⟨hse, hsk, hcon⟩ := r3 q34
          refine ⟨fun ed2 hed2 => by rw [hed'] at hed2; cases hed2; exact hcon, hiF, rfl, rfl, hatw,
            fun hgS hans sigs hU hsle hconv hres => ?_⟩
          -- the pair: the clauses and `finally` under `sigs`
          have hsig' : toSig info.sig = W2.handlerSig p h ∧ CapOK p info.sig := by
            obtain ⟨hok, hsig⟩ := wa_sig hed' hse hsk
            rw [hinfo]; exact ⟨hsig, hok⟩
          have hlenS : sigs.length = h.caps.length := hsle.1.trans hbl
          have hbj : ∀ (j : Nat) (ci : CapInfo), inst[j]? = some ci → ∃ bj, b.caps[j]? = some bj ∧ ci.sig = bj.sig := by
            intro j ci hci
            obtain ⟨-, hcs⟩ := hlev j ci hci
            have hjb : j < b.caps.length := by rw [hbl, ← hilen]; exact (List.getElem?_eq_some_iff.mp hci).1
            refine ⟨b.caps[j], List.getElem?_eq_getElem hjb, ?_⟩
            rw [List.getElem?_eq_getElem hjb] at hcs; simpa using hcs
          have hsigsR : SigsRel p sigs inst := by
            refine ⟨hlenS.trans hilen.symm, fun j sg ci hsg hci => ?_⟩
            obtain ⟨bj, hbj', hcs⟩ := hbj j ci hci
            exact ⟨hcs ▸ hbok _ (List.mem_of_getElem? hbj'), hcs ▸ hsle.2 j sg bj hsg hbj'⟩
          have hci : ∀ ci ∈ inst, CapOK p ci.sig ∧ ci.level < h.caps.length := by
            intro ci hci
            obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hci
            obtain ⟨bj, hbj', hcs⟩ := hbj j ci hj
            refine ⟨hcs ▸ hbok _ (List.mem_of_getElem? hbj'), ?_⟩
            rw [(hlev j ci hj).1]
            have := (List.getElem?_eq_some_iff.mp hj).1
            omega
          have hwT : withTy.hasErr = false ∧ withTy ≠ .never := by
            rw [hwt]
            rcases hansW with ⟨t, -, ht⟩ | ⟨-, ht⟩
            · rw [ht]; exact hans t (by rw [hhiF]; exact ht)
            · rw [ht]; exact ⟨rfl, nofun⟩
          have hops' : ∀ od ∈ W2.effOps p h.effect, (h.clauses.find? (·.op == od.name)).isSome = true :=
            fun od hod => by
              rw [wa_effOps hed'] at hod
              obtain ⟨cl, hf, -⟩ := hcon od hod
              rw [hf]; rfl
          have hmemC : ∀ cl ∈ h.clauses, cl.body ∈ unitBodies p := fun cl hcl =>
            List.mem_append_right _ (List.mem_flatMap.mpr ⟨h, hhm,
              List.mem_append_left _ (List.mem_map.mpr ⟨cl, hcl, rfl⟩)⟩)
          have hfuelC : ∀ cl ∈ h.clauses, 3 * wd cl.body + 4 < 9999 := fun cl hcl => by
            have := hfuel cl.body (hmemC cl hcl); simp only [Check.fuel] at this; omega
          -- the clauses
          have r5 := with_site_clauses (m := 9999) (t := t0) (sigs := sigs) (rE := rE)
            (effs := effs) (withTy := withTy) (fun m' h' => hall m' h') (fun m' h' => htail m' h')
            hside (wa_glob hgS (by rw [hS0.keeps.known, hk11])) (by rw [hS0.keeps.prog]; exact hp11)
            (by rw [hS0.keeps.mute]; exact hm11) hh hed' hsigsR hU hilen.symm
            (fun ci h' => ⟨(hci ci h').1, by rw [hlt0]; exact Int.le_of_lt (hci ci h').2⟩)
            (fun ci h' => by
              obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h'
              rw [(hlev j ci hj).1]; omega) hwT.1 hwT.2
            hfuelC (fun cl hcl => wa_syn_cl hgS.syn hhm hcl)
            (fun cl hcl => ((hgS.ops h hhm).2 cl hcl).1) (by rw [hlt0]; simp [Check.OUTER])
            hinstEsc
          have hcls' : (Check.chkClauses (9999 + 1) h ed ((h.caps.map (·.name)).zip inst) withTy rE effs).run t0 =
              ((esc, atw, cls, rD, rI), t2) := by rw [← hicE', ← hrE']; exact hcls
          unfold QS at r5; rw [hcls'] at r5
          have hclAt := r5 qC
          -- `finally`
          have hfinF : ∀ fb, h.finBody = some fb → ∃ fe, facts.fin = some fe ∧ ∃ o,
              W2.chk p C (W2.finCtxW p C h sigs) fb = some o ∧ (o.ty = .never ∨ W2.md p o.ty = false) ∧
              ∀ a ∈ o.arr, a.cap ≠ "self" ∧ a.val = .never ∧ h.finallyCap ≠ some a.cap ∧
                (∃ (j : Nat) (x : CapParam), h.caps[j]? = some x ∧ x.name = a.cap) ∧
                ∀ (j : Nat) (x : CapParam), h.caps[j]? = some x → x.name = a.cap →
                  ∃ ci sg, inst[j]? = some ci ∧ sigs[j]? = some sg ∧
                    ∃ O, (∀ op ∈ a.ops, op ∈ O) ∧ CauseOps fe ci sg O := by
            intro fb hfb
            rcases hfin with ⟨hnone, -⟩ | ⟨fb', fe, fo, hfb', hfr, hfin'⟩
            · rw [hnone] at hfb; cases hfb
            · rw [hfb] at hfb'; cases hfb'
              refine ⟨fe, by rw [hfacts, hfin']; rfl, ?_⟩
              have hmemF : fb ∈ unitBodies p := List.mem_append_right _ (List.mem_flatMap.mpr ⟨h, hhm,
                List.mem_append_right _ (by simp [hfb])⟩)
              have r6 := fin_site (m := 9999) (t := s12) (sigs := sigs) (info := info)
                (withTy := withTy) (rE := rE) (hall 9999 (by decide)) (wa_glob hgS hk11) hp11 hm11 hh hfb
                hsigsR hU hilen.symm
                (fun ci h' => ⟨(hci ci h').1, by rw [hl11]; exact Int.le_of_lt (hci ci h').2⟩)
                (by rw [hinfo, hml, hl3, hl11]) hsig'.1 hsig'.2 (hconv fb hfb)
                (by have := hfuel fb hmemF; simp only [Check.fuel] at this; omega)
                (wa_syn_fin hgS.syn hhm hfb) (by rw [hl11]; simp [Check.OUTER]) hinstEsc (by rw [hinfo])
              have hfr' : (Check.chkFinally (9999 + 1) h fb info ((h.caps.map (·.name)).zip inst) withTy rE).run s12 =
                  ((fe, fo), t0) := by rw [← hicE', ← hrE']; exact hfr
              unfold QS at r6; rw [hfr'] at r6
              exact r6 qF
          -- the uids: Δ_inst's fresh and consecutive, the own instance's later
          have hup : s.nextUid + h.caps.length ≤ uid := by
            rw [eu]
            have := hk7.uid; have := hk6.uid; have := hs5.keeps.uid; have := hs4.keeps.uid
            have := hk3.uid; have := hk2.uid
            rw [hzl] at hu2
            have e1 : s1.nextUid = s.nextUid + h.caps.length := hu2
            omega
          refine cert_ok (inst := inst) (withTy := withTy) (own := uid) (F := facts)
            hgS.decl (fun ce hce => (hgS.cert.pairs ce hce).1) hgS.frag hgS.cert.borrows hh hres
            (hgS.cert.pairLM h.name sigs) hlenS
            hilen hops'
            (wa_kind hed' (hgS.ops h hhm).1 hcon) (fun k cl hk => by rw [hfcl]; exact hclAt k cl hk)
            hfinF (fun j ci hj => (hlev j ci hj).1)
            (by rw [huidN]; exact List.nodup_range')
            (by
              rw [huidN]; intro hmem
              have := List.mem_range'_1.mp hmem
              omega)
            (by rw [hhiF]) ?_ ?_
          · intro t ht; rw [hhiF] at ht; rw [hwt, ht]; rfl
          · intro k ht; rw [hhiF] at ht; exact ⟨k, by rw [hwt, ht]; rfl⟩

        · intro jp hjp
          split
          · rename_i fe finLine
            refine wp_ite (fun hc => ?_) (fun hc => ?_)
            · apply wpk_bind (fr_errBlamed _ _ _ _); intro _ t2 he2 hk2'
              refine hjp () t2 (.inr ⟨hk2', ?_⟩)
              have h1 := errBlamed_len (r := "R-OnAbort") (l := (fe.edgeSite Check.ONLY_A).getD finLine)
                (m := toString "`finally` of `" ++ toString h.name ++ toString "` aborts")
                (b := [fe.abortsWhy fun x => true, esc.abortsWhy fun x => decide (x < myLevel)])
                (s := t1) (by
                  rw [hk1'.mute, hS0.keeps.mute, e12, hs11.keeps.mute, hs10.keeps.mute, hs9.keeps.mute,
                    hk8.mute, hk7.mute, hk6.mute, hs5.keeps.mute, hs4.keeps.mute, hk3.mute, hk2.mute,
                    hk1.mute]; exact hm)
              rw [he2] at h1; dsimp only at h1; omega
            · exact hjp () t1 (.inl rfl)
          · exact hjp () t1 (.inl rfl)
      · intro jp2 hjp2
        split
        next fb hfb =>
          apply wpi_bind (inert_chkFinally _ _ _ _ _ _ _)
          intro x t0 hfr hs0
          obtain ⟨fe, fo⟩ := x
          dsimp -zeta only
          wp_let
          exact hjp2 () _ t0 ⟨hs0, .inr ⟨fb, fe, fo, hfb, hfr, rfl⟩⟩
        next hfb =>
          wp_jpi (fun _ t0 => Same s12 t0)
          · intro _ t0 hs0
            refine wp_ite (fun _ => ?_) (fun _ => ?_)
            · apply wpi_bind (inert_err _ _); intro _ t0' _ hs0'
              exact hjp2 () _ t0' ⟨hs0.trans hs0', .inl ⟨hfb, rfl⟩⟩
            · exact hjp2 () _ t0 ⟨hs0, .inl ⟨hfb, rfl⟩⟩
          · intro jp3 hjp3
            refine wp_ite (fun _ => ?_) (fun _ => ?_)
            · apply wpi_bind (inert_err _ _); intro _ t0' _ hs0'
              exact hjp3 () t0' hs0'
            · exact hjp3 () s12 (Same.refl _)
    · intro jp1 hjp1
      split
      next _ t => wp_let; exact hjp1 () _ s11 ⟨rfl, .inl ⟨t, rfl, rfl⟩⟩
      next hn =>
        refine hjp1 () _ s11 ⟨rfl, .inr ⟨?_, rfl⟩⟩
        cases e : cw with
        | none => rfl
        | some t => exact absurd e (hn t)
  next hnone =>
    apply wp_pure
    intro _
    refine ⟨fun ed hed => absurd (hp ▸ hed) (hnone ed), _, rfl, rfl,
      fun k cl e _ he => by simp at he, fun hg => ?_⟩
    exfalso
    obtain ⟨ed, hed⟩ := Option.isSome_iff_exists.mp (hg.effs h hhm)
    exact hnone ed (by rw [hp]; exact hed)

end KW.Refine
