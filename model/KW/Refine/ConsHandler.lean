/-
What a handler's body instance publishes suspends through Δ_inst wherever its clauses and
`finally` may: the S covering lemma (`scov_fuel`) at each clause body and `finally`, under Δ_inst
bound at its indices, carried to the published facts by `exportFacts`' renaming (`handler_cov`);
`finally` does not suspend through its own capability (R-Conform).
-/
module

public import KW.Refine.ConsSAll
public import KW.Refine.SimHandler

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy Summary Bound Cause HandlerIface Eff)

/-- The facts of a handler's body instance have a `finally` only when the handler has one. -/
theorem handler_fin (h : HandlerDecl) (b : Check.UnitBounds) (s : St) :
    ∀ hi, ((Check.chkHandlerBody Check.fuel h b).run s).1.handler = some hi →
      hi.facts.fin.isSome = true → h.finBody.isSome = true := by
  cases hf : h.finBody with
  | some fb => intro _ _ _; rfl
  | none =>
    have : Ret (Check.chkHandlerBody Check.fuel h b)
        (fun sm => ∀ hi, sm.handler = some hi → hi.facts.fin.isSome = true → False) := by
      unfold Check.chkHandlerBody
      simp only [hf]
      repeat'
        first
        | refine ret_bind fun _ => ?_
        | exact ret_pure (fun _ e hs => by
            cases e; first | (rw [exportFacts_fin] at hs; simp at hs) | simp at hs)
        | split
        | dsimp only
    exact fun hi e hs => absurd (this s hi e hs) id

/-! ## From the body instance's effects to its published facts -/

section
variable {p : Program} {K : List (Check.Inst × Summary)}

/-- `SCovC` reads only a capability's signature, level and uid. -/
theorem SCovC.congr {ci ci' : CapInfo} {u : SK} {e : Eff}
    (hs : ci'.sig = ci.sig) (hl : ci'.level = ci.level) (hu : ci'.uid = ci.uid) (h : SCovC p K ci u e) :
    SCovC p K ci' u e := by
  simpa only [SCovC, PauseBy, hs, hl, hu] using h

/-- Removing the edges to another level keeps an S covering. -/
theorem SCovC.without {ci : CapInfo} {u : SK} {e : Eff} {l : Int}
    (hne : ci.level ≠ l) (hc : SCovC p K ci u e) : SCovC p K ci u (e.withoutLevel l) :=
  hc.mono_at fun _ h => h.without hne

end

theorem export_fixedS {e : Eff} {uids : List Nat} {own j : Nat}
    (hc : Cause.fixed ∈ e.suspWhy (· == (j : Int))) :
    Cause.fixed ∈ (e.rename (exportRen uids own)).suspWhy (· == (j : Int)) :=
  rename_suspWhy (level_of_suspWhy hc) (siteEff_outer j) rfl
    (uniq_mem.mpr (List.mem_map.mpr ⟨_, hc, rfl⟩))

/-- Published facts name an op by its capability's index (`exportFacts`). -/
theorem export_pauses {e : Eff} {uids : List Nat} {own j u : Nat} {o : String} (hnd : uids.Nodup)
    (hown : own ∉ uids) (hj : uids[j]? = some u) (h : (u, o) ∈ e.pauses) :
    (j, o) ∈ (e.rename (exportRen uids own)).canon.pauses := by
  have hne : (u == own) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact fun h => hown (h ▸ List.mem_of_getElem? hj)
  have h1 := rename_pauses (r := exportRen uids own) (v := j) h (by
    simp only [exportRen, hne, Bool.false_eq_true, ite_false]
    exact cert_idxOf hnd hj)
  unfold Check.Eff.canon
  exact List.mem_mergeSort.mpr h1

theorem suspAt_of {hi : HandlerIface} {j : Nat}
    (h : Cause.fixed ∈ hi.facts.esc.suspWhy (· == (j : Int)) ∨
      Cause.fixed ∈ (hi.facts.fin.getD {}).suspWhy (· == (j : Int))) : suspAt hi j = true := by
  unfold suspAt
  rcases h with h | h <;> simp [h]

/-- An op looked up at some kind is listed. -/
theorem key_of_any {l : List (String × Kind)} {o : String} {f : Kind → Bool}
    (h : (l.lookup o).any f = true) : o ∈ l.map (·.1) := by
  cases hl : l.lookup o with
  | none => rw [hl] at h; cases h
  | some k => exact List.mem_map.mpr ⟨_, W2.lookup_mem hl, rfl⟩

/-- An S covering by an effect whose pauses through `ci` the facts publish at index `j`, of a
capability at bound `bd` listing only its effect's ops. -/
theorem scovH_of {p : Program} {K : List (Check.Inst × Summary)} {hi : HandlerIface} {j : Nat}
    {ci : CapInfo} {u : SK} {bd : Bound} {e : Eff} (hsig : ci.sig = bd.sig)
    (hops : ∀ op ∈ bd.sig.kinds.map (·.1), op ∈ (W2.effOps p bd.sig.effect).map (·.name))
    (hfx : ∀ o, PauseBy e ci o → pauseAt hi j o = true)
    (hc : SCovC p K ci u e) : SCovH K (pauseAt hi j) bd u := by
  obtain ⟨h1, h2⟩ := hc
  rw [hsig] at h1 h2
  exact ⟨fun o hp hs => hfx o (h1 o hp hs), h2.confK hops⟩

/-! ## Δ_inst in a clause or `finally` -/

/-- What a clause or `finally` body may suspend through of Δ_inst capability `j` (names not
bound by `bound`) is covered by `e` at that capability. -/
def InstSCov (p : Program) (K : List (Check.Inst × Summary)) (h : HandlerDecl) (inst : List CapInfo)
    (bound : List String) (body : Expr) (e : Eff) : Prop :=
  ∀ u ∈ suses body, u.1 ∉ bound → ∀ (j : Nat) cp ci, h.caps[j]? = some cp →
    cp.name = u.1 → inst[j]? = some ci → SCovC p K ci u.2 e

theorem InstSCov.mono {p : Program} {K : List (Check.Inst × Summary)} {h : HandlerDecl}
    {inst : List CapInfo} {bound : List String} {body : Expr} {e e' : Eff} (hle : SLe e e')
    (hc : InstSCov p K h inst bound body e) : InstSCov p K h inst bound body e' :=
  fun u hu hb j cp ci h1 h2 h3 => (hc u hu hb j cp ci h1 h2 h3).mono hle

theorem find_skip {A B : List (String × Binding)} {x : String} (h : ∀ a ∈ A, a.1 ≠ x) :
    (A ++ B).find? (·.1 == x) = B.find? (·.1 == x) := by
  rw [List.find?_append, List.find?_eq_none.mpr (fun a ha => by simpa using h a ha)]
  simp

/-- The capability a handler-local scope binds to a name of its Δ_inst (names distinct). -/
theorem hl_find {L : List (String × CapInfo)} {bs : List (String × Binding)}
    (hr : UnitF2 HLRel L bs) (hnd : (L.map (·.1)).Nodup) {j : Nat} {q : String × CapInfo}
    (hq : L[j]? = some q) :
    ∃ ci, (bs.reverse.find? (·.1 == q.1)).map (·.2) = some (.cap ci) ∧ ci.sig = q.2.sig ∧
      ci.level = q.2.level ∧ ci.uid = q.2.uid := by
  have hlen := fin_f2_length hr
  have hjb : j < bs.length := hlen ▸ (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨a, ha, hab⟩ := fin_f2_get hr j bs[j] (List.getElem?_eq_getElem hjb)
  rw [hq] at ha; cases ha
  have hs : (bs.reverse.find? (·.1 == q.1)).isSome := by
    rw [List.find?_isSome]
    exact ⟨bs[j], List.mem_reverse.mpr (List.getElem_mem _), by simp [hab.1]⟩
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hs
  have hem := List.mem_reverse.mp (List.mem_of_find?_eq_some he)
  have hep : e.1 = q.1 := by simpa using List.find?_some he
  obtain ⟨q', hq', h1, ci, h2, h3, h4, h5⟩ := hr.mem_right e hem
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq'
  have : i = j := site_nodup_idx (a := q.1) hnd (by rw [List.getElem?_map, hi]; simp [← h1, hep])
    (by rw [List.getElem?_map, hq]; rfl)
  subst this
  rw [hi] at hq; cases hq
  exact ⟨ci, by rw [he]; simp [h2], h3, h4, h5.1⟩

/-- A Δ_inst name the body does not rebind: weir's bindings find Δ_inst's capability there. -/
theorem inst_scovC {p : Program} {K : List (Check.Inst × Summary)} {names : List String} {inst : List CapInfo}
    {sc A : List (String × Binding)} {L : List SUse} {e : Eff}
    (hr : UnitF2 HLRel (names.zip inst) sc) (hnd : names.Nodup)
    (hlen : names.length = inst.length) (hc : SCov p K (A ++ sc.reverse) L e) {u : SUse} (hu : u ∈ L)
    (hA : ∀ a ∈ A, a.1 ≠ u.1) {j : Nat} {ci : CapInfo} (hj : names[j]? = some u.1)
    (hci : inst[j]? = some ci) : SCovC p K ci u.2 e := by
  have hnd' : ((names.zip inst).map (·.1)).Nodup := by
    rw [List.map_fst_zip (by omega)]; exact hnd
  obtain ⟨ci', hf, h1, h2, h3⟩ := hl_find hr hnd' (q := (u.1, ci)) (j := j)
    (List.getElem?_zip_eq_some.mpr ⟨hj, hci⟩)
  exact (hc u hu ci' (by rw [find_skip hA]; exact hf)).congr h1.symm h2.symm h3.symm

/-- An action whose returned values satisfy `P` and that keeps `Keeps`' fields. -/
theorem wp_of_ret {α} {m : Check.M α} {s : St} {P : α → Prop} {Q : α → St → Prop} (hf : Fr m)
    (hr : Ret m P) (h : ∀ a s', Keeps s s' → P a → Q a s') : WP m s Q := h _ _ (hf s) (hr s)

theorem qs_of_ret {α} {m : Check.M α} {s : St} {P : α → Prop} (hr : Ret m P) :
    QS m s fun a _ => P a := fun _ => hr s

theorem ret_ite {α} {c : Prop} [Decidable c] {a b : Check.M α} {P : α → Prop} (h1 : c → Ret a P)
    (h2 : ¬ c → Ret b P) : Ret (if c then a else b) P := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1 hc
  · rw [if_neg hc]; exact h2 hc

macro "ret_tac" : tactic => `(tactic| repeat' first
  | refine ret_bind fun _ => ?_
  | (refine ret_pure ?_; first
      | rfl
      | (split <;> rfl)
      | (exfalso; simp only [Bool.and_false, Bool.false_eq_true] at *; done))
  | refine ret_ite (fun _ => ?_) (fun _ => ?_)
  | split
  | dsimp only)

set_option maxHeartbeats 1000000 in
/-- A clause body's S covering, from the state its quiet run starts it at: its binders `qs` (the
parameters, and a suspending clause's `cont k`) in front of one scope holding Δ_inst, at the
levels of `inst`. -/
theorem cov_clause_leaf {p : Program} {K : List (Check.Inst × Summary)} {m : Nat}
    {h : HandlerDecl} {inst : List CapInfo} {cl : Clause} {qs : List Param} {s sE s4' s5 : St}
    {ps sc : List (String × Binding)} {bi : Check.Info}
    (hscov : SCovB p K m) (hp : s.prog = p) (hm : s.mute = 0)
    (hk : s.known = K) (hlen : h.caps.length = inst.length)
    (hnd : (h.caps.map (·.name)).Nodup) (hci : ∀ ci ∈ inst, ci.level ≤ s.ctx.level)
    (hT : codeT cl.body = true) (hsyn : synOK cl.body = true) (hwd : 3 * wd cl.body + 1 < m)
    (hout : Check.OUTER ≤ s.ctx.level)
    (kE : Keeps s sE) (lE : sE.ctx.level = s.ctx.level + 1)
    (wE : sE.ctx.withs = []) (gE : sE.ctx.guards = []) (pE : sE.ctx.pending = [])
    (aE : sE.aborted = []) (zE : sE.flow.owned.size ≤ sE.ctx.locals.size)
    (fE : ∀ f, sE.ctx.frame = some f → f < sE.ctx.locals.size ∧ FrameNode sE.ctx f)
    (oE : sE.ctx.ownWrites = false) (bE : sE.ctx.keepBlock = false) (lnE : sE.ctx.loans = [])
    (vnE : sE.ctx.variants = [])
    (ngE : ∀ j < sE.ctx.locals.size, (sE.ctx.locals.getD j default).kind ≠ .generation)
    (mE : MutFree p sE.ctx) (yE : sE.ctx.selfFields = none)
    (hcaps : UnitF2 HLRel ((h.caps.map (·.name)).zip inst) sc)
    (G : UnitGrow sE s4') (hsc4 : s4'.ctx.scopes = [ps, sc])
    (hpars' : UnitF2 (SPar s4' (s.ctx.level + 1)) qs.reverse ps.reverse)
    (hrng : ∀ id ∈ locIds ps, sE.ctx.locals.size ≤ id)
    (hB : (Check.chkBlock m cl.body).run s4' = (bi, s5)) (qB : Quiet s4' s5) :
    InstSCov p K h inst ("self" :: qs.map (·.name)) cl.body bi.eff := by
  have kq : Keeps s s4' := kE.trans G.keeps
  have hlvl : s4'.ctx.level = s.ctx.level + 1 := G.level.trans lE
  have hbinds : binds s4'.ctx = ps.reverse ++ sc.reverse := by simp [binds, hsc4]
  have hcapsR := fin_f2_rev hcaps
  have hpar : ∀ id ∈ locIds (binds s4'.ctx), id < s4'.ctx.locals.size ∧
      lvlOf s4' id = s.ctx.level + 1 := by
    intro id hid
    rw [hbinds, unit_locIds_append, site_locIds_caps hcapsR, List.append_nil] at hid
    obtain ⟨x, hx⟩ := unit_mem_locIds hid
    obtain ⟨q, -, -, id', h2, h3, h4⟩ := hpars'.mem_right _ hx
    cases h2
    exact ⟨h3.size, h4⟩
  have hcapl : ∀ x ci, ((binds s4'.ctx).find? (·.1 == x)).map (·.2) = some (.cap ci) →
      ci.level ≤ s.ctx.level := by
    intro x ci hf
    obtain ⟨e, he, -, he2⟩ := unit_find_mem hf
    rw [hbinds] at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨q, -, -, id, h2, -⟩ := hpars'.mem_right _ he
      rw [he2] at h2; cases h2
    · obtain ⟨x, hx, -, ci', h2, -, h4, -⟩ := hcapsR.mem_right _ he
      rw [he2] at h2; cases h2
      rw [h4]; exact hci _ (List.of_mem_zip (List.mem_reverse.mp hx)).2
  have hw4 : s4'.ctx.withs = [] := G.withs.trans wE
  have hg4 : s4'.ctx.guards = [] := G.guards.trans gE
  have hp4 : s4'.ctx.pending = [] := G.pending.trans pE
  have ha4 : s4'.aborted = [] := G.aborted.trans aE
  have hpend : ∀ id, id ∉ s4'.ctx.pending := by rw [hp4]; exact fun _ h => nomatch h
  have hguard : ∀ g, g ∉ s4'.ctx.guards := by rw [hg4]; exact fun _ h => nomatch h
  have hwith : ∀ t, t ∉ s4'.ctx.withs := by rw [hw4]; exact fun _ h => nomatch h
  have habs : ∀ u F, s4'.aborted.lookup u ≠ some F := by rw [ha4]; exact fun _ _ h => nomatch h
  have hwinv : WInv p s4' :=
    { prog := kq.prog.trans hp, mute := kq.mute.trans hm
      abKeys := fun u F h => absurd h (habs u F)
      withsLt := fun t h => absurd h (hwith t)
      pendLe := fun id h => absurd h (hpend id)
      pendSz := fun id h => absurd h (hpend id)
      pendFresh := fun id h => absurd h (hpend id)
      pendNG := fun id h => absurd h (hpend id)
      abPend := fun u F h => absurd h (habs u F)
      guardIds := fun g h => absurd h (hguard g)
      flowSz := G.flowSz zE
      bindSz := fun id h => (hpar id h).1
      bindLe := fun id h => by rw [(hpar id h).2, hlvl]; exact Int.le_refl _
      guardLe := fun g h => absurd h (hguard g)
      abSz := fun u F h => absurd h (habs u F)
      outer := by rw [hlvl]; omega
      capsLe := fun x ci h => by have := hcapl x ci h; rw [hlvl]; omega
      frame := fun f hf => by
        rw [G.frame] at hf
        have h1 := (fE f hf).1
        refine ⟨Nat.lt_of_lt_of_le h1 G.locals.size, fun hm => ?_, hpend f,
          G.frameNode h1 (fE f hf).2⟩
        rw [hbinds, unit_locIds_append, site_locIds_caps hcapsR, List.append_nil,
          unit_locIds_reverse] at hm
        have := hrng f (List.mem_reverse.mp hm)
        omega
      selfIds := fun ws hw => by rw [G.selfFields.trans yE] at hw; cases hw
      ownW := G.ownWrites.trans oE
      mutFree := G.mutFree p mE
      stack := .inl hg4
      kb := G.keepBlock.trans bE
      loanK := fun q h => by rw [G.loans.trans lnE] at h; cases h
      varK := fun q h => by rw [G.variants.trans vnE] at h; cases h
      genU := fun j hj hk => by
        by_cases h : j < sE.ctx.locals.size
        · exact absurd ((congrArg (·.kind) (G.locals.getD h)).symm.trans hk) (ngE j h)
        · exact absurd hk (G.newK j (by omega) hj) }
  have hscov' := hscov cl.body hwd s4' hT hwinv ⟨hsyn, .inl hg4⟩
    (kq.known.trans hk)
    (fun x ci hf => by have := hcapl x ci hf; rw [hlvl]; omega)
  unfold QS at hscov'
  rw [hB] at hscov'
  have hS := hscov' qB
  rw [hbinds] at hS
  have hA : ∀ (x : String), x ∉ "self" :: qs.map (·.name) → ∀ a ∈ ps.reverse, a.1 ≠ x := by
    intro x hb a ha e
    obtain ⟨q, hq, h1, -⟩ := hpars'.mem_right _ ha
    exact hb (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, List.mem_reverse.mp hq, by rw [← h1]; exact e⟩))
  intro u hu hb j cp ci hj hn hci'
  exact inst_scovC hcaps hnd (by simp [hlen]) hS hu (hA u.1 hb) (by simp [List.getElem?_map, hj, hn]) hci'

/-- An S covering reads only the ops paused through and `fixed` S causes at the capability's level,
at or above `0`. -/
theorem SCovC.mono_nonneg {p : Program} {K : List (Check.Inst × Summary)} {ci : CapInfo} {u : SK} {e e' : Eff}
    (h0 : 0 ≤ ci.level)
    (h : (∀ t x, 0 ≤ t → x ∈ e.suspWhy (· == t) → x ∈ e'.suspWhy (· == t)) ∧
      ∀ x ∈ e.pauses, x ∈ e'.pauses) (hc : SCovC p K ci u e) :
    SCovC p K ci u e' :=
  hc.mono_at fun _ hc' => ⟨h.1 _ _ h0 hc'.1, h.2 _ hc'.2⟩

theorem edgesTo_whyS {e : Eff} {pick : Int → Bool} {t : Int} {c : Cause}
    (hp : pick t = true) (h : c ∈ e.suspWhy (· == t)) : c ∈ (e.edgesTo pick).suspWhy (· == t) :=
  edgesTo_why (e := swapE e) hp h

/-- `esc_why` for S causes. -/
theorem esc_whyS {c : Bool} {e b : Eff} {t : Int} {x : Cause} (h0 : 0 ≤ t)
    (hb : x ∈ b.suspWhy (· == t)) (he : c = false → e = b) :
    x ∈ (if c = true then e.join (b.edgesTo fun l => decide (0 ≤ l)) else e).suspWhy (· == t) := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [he rfl]; exact hb
  · exact (sle_join_right _ _).1 t x (edgesTo_whyS (by simpa using h0) hb)

/-- `esc_whyS` for the ops paused through: `edgesTo` takes them along. -/
theorem esc_pauses {c : Bool} {e b : Eff} {x : Nat × String} (hb : x ∈ b.pauses) (he : c = false → e = b) :
    x ∈ (if c = true then e.join (b.edgesTo fun l => decide (0 ≤ l)) else e).pauses := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [he rfl]; exact hb
  · exact (sle_join_right _ _).2 x hb

set_option maxHeartbeats 4000000 in
/-- A walk of `chkClause`'s run: quiet, its effect covers what its body may suspend through of
Δ_inst (a suspending clause's escapes keep its body's edges to Δ_inst's levels, `≥ 0`). -/
theorem cov_clause_walk {p : Program} {K : List (Check.Inst × Summary)} {m : Nat}
    {h : HandlerDecl} {ed : EffectDecl} {inst : List CapInfo} {withTy : CTy} {rE : Eff}
    {own : Option Eff} {cl : Clause} {op : OpDecl} {s : St}
    (hscov : SCovB p K m) (hfR : FragW4R p) (hw : DeclW3 p) (hops : ClauseOps p) (hsy : SynOK p)
    (hp : s.prog = p)
    (hm : s.mute = 0)
    (hk : s.known = K) (hhm : h ∈ p.handlers) (hed : Check.effectDecl p h.effect = some ed)
    (hlen : h.caps.length = inst.length) (hnd : (h.caps.map (·.name)).Nodup)
    (hci : ∀ ci ∈ inst, ci.level ≤ s.ctx.level) (hci0 : ∀ ci ∈ inst, 0 ≤ ci.level)
    (hcl : cl ∈ h.clauses) (hop : ed.ops.find? (·.name == cl.op) = some op)
    (hwd : 3 * wd cl.body + 1 < m)
    (hout : Check.OUTER ≤ s.ctx.level) :
    WP (Check.chkClause (m + 1) h cl op ((h.caps.map (·.name)).zip inst) withTy rE own) s
      fun r s' => Quiet s s' →
        InstSCov p K h inst (("self" :: cl.params.map (·.name)) ++ cl.cont.toList) cl.body r.eff := by
  have hpq := hw.clauseSig h hhm cl hcl
  obtain ⟨hoty, hret⟩ := site_opSig hw hed hop
  have hum : Check.usesMut s.prog = false := hp ▸ usesMut_false hfR hw
  rw [Check.chkClause]
  apply wp_save
  wp_let
  apply wp_get
  wp_let
  wp_let
  refine site_wq_bind (fr_enterHandlerLocal _ _ _ _ _)
    (qs_and (fin_qs_enterHL _ _ _ _ _ _)
      (qs_and (qs_and (fin_qs_enterHL_kb _ _ _ _ _ _) (fin_qs_enterHL_ng _ _ _ _ _ _))
        (fin_qs_enterHL_hdr _ _ _ _ _ _))) ?_
  intro _ sE _ kE fE
  apply wp_newLocal
  apply wp_modifyCtx
  apply wp_pushScope
  -- `self`'s fields received in `*self`: nothing without `&mut` (`receiveSelf_free`)
  simp -zeta only [Check.receiveSelf_free hum, pure_bind]
  refine site_wp_gen fun s3 e3 => ?_
  obtain ⟨sR, hsR⟩ : ∃ sR : St, sR = { unitPush sE ⟨cl.op, .frame, .unit, Check.OUTER, 0⟩ (cl.kind != .raise) [] with
      ctx := { (unitPush sE ⟨cl.op, .frame, .unit, Check.OUTER, 0⟩ (cl.kind != .raise) []).ctx with
        frame := some sE.ctx.locals.size } } := ⟨_, rfl⟩
  have gR := unitGrow_push sE ⟨cl.op, .frame, .unit, Check.OUTER, 0⟩ (cl.kind != .raise) []
  have kR : Keeps sE sR := by subst hsR; exact keeps_triv rfl rfl rfl rfl rfl rfl rfl
  have g3 : UnitGrow sR s3 := by
    subst e3 hsR
    exact fin_grow_ctx _ _ rfl rfl rfl rfl rfl rfl rfl
  have sc3 : s3.ctx.scopes = [] :: sE.ctx.scopes := by subst e3; rfl
  have hm3 : s3.mute = 0 := g3.keeps.mute.trans (kR.mute.trans (kE.mute.trans hm))
  clear e3
  wp_jpi (fun _ s1 => Keeps s3 s1 ∧ (Quiet s3 s1 → s1 = s3 ∧ cl.params.length = op.params.length))
  rotate_left
  · intro jp hjp
    refine wp_ite (fun hc => ?_) (fun hc => ?_)
    · apply wpk_bind (fr_err _ _); intro _ s1 he k1
      have h1 : s1.diags.length = s3.diags.length + 1 := by
        have := err_len (r := "W-Arity") (l := cl.line) hm3; rw [he] at this; exact this
      exact hjp _ _ ⟨k1, fun hq => absurd hq (site_nq (Keeps.refl _) (by omega) (Keeps.refl _))⟩
    · exact hjp _ _ ⟨Keeps.refl _, fun _ => ⟨rfl, by simpa using hc⟩⟩
  intro _ s1 ⟨k1, q1⟩
  wp_let
  wp_let
  simp -zeta only [hum, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Check.brandOwner_free hum, Check.clauseExit_free hum, Check.capsThrough_free hum,
    Check.noteWithin_free hum, pure_bind]
  refine site_wq_bind (fr_forIn fun _ _ => by fr_tac)
    (P := fun _ s4 => ∀ sc, s1.ctx.level = s.ctx.level + 1 → s1.ctx.scopes = [] :: [sc] →
      s1.ctx.frame = some sE.ctx.locals.size →
      SInv s1 sc (s.ctx.level + 1) (cl.params.zip op.params) s4)
    (fun hq sc hlv hsc hfr1 => unit_qs_forIn (cl.params.zip op.params)
      (fun done (_ : List (Nat × Option Nat)) st => SInv s1 sc (s.ctx.level + 1) done st) (fun _ _ => by fr_tac) ?_
      _ [] rfl [] s1 (site_sinv_nil hsc hlv) hq) ?_
  · intro done a rest b st hL hI
    obtain ⟨prm, d⟩ := a
    have hmem : (prm, d) ∈ cl.params.zip op.params := by rw [← hL]; simp
    obtain ⟨ps, hps, hgst, -, -, -, -, -⟩ := id hI
    have hmst : st.mute = 0 := hgst.keeps.mute.trans (k1.mute.trans hm3)
    have hstp : st.prog = p :=
      hgst.keeps.prog.trans (k1.prog.trans (g3.keeps.prog.trans (kR.prog.trans (kE.prog.trans hp))))
    dsimp only
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_expectTy hmst)
      fun _ s1' ⟨e1, hx⟩ _ _ => ?_)
    subst e1
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (unit_qs_declare hps fun _ _ => ?_)
    have hq := hpq prm (List.of_mem_zip hmem).1
    have hdty := hoty d (List.of_mem_zip hmem).2
    cases hr : W2.isRefTy prm.ty
    · have hcb := frag_carries hfR (tyW2_of_tyW4 hq hr)
      simp only [hp, hcb, Bool.false_eq_true, ↓reduceIte]
      exact qs_pure ⟨_, rfl, site_sinv_val cl.line hq (unit_expect4 hdty hq hx) hI hps
        (by rw [hstp]; exact hcb)⟩
    · simp only [hp, carries_of_ref hr, ↓reduceIte]
      qs_bindc; apply qs_modifyFlow; intro _ _
      exact qs_pure ⟨_, rfl, site_sinv_ref cl.line hq (unit_expect4 hdty hq hx) hI hps
        (hgst.frame.trans hfr1)⟩
  intro _ s4 _ k4 fL
  wp_jpi (fun _ s' => s' = s4)
  rotate_left
  · intro jp hjp; exact hjp _ _ rfl
  intro _ s' e; subst s'
  wp_jpi (fun _ s2 => Keeps s4 s2 ∧ SiteCont cl op s4 s2)
  rotate_left
  · intro jp hjp
    split
    · rename_i k heq
      try wp_let
      apply wpk_bind (fr_declare _ _ _); intro id sd hd kd
      unfold Check.modifyFlow
      apply wp_modify
      refine hjp _ _ ⟨kd.trans (keeps_triv rfl rfl rfl rfl rfl rfl rfl), fun hn => ?_, fun k' hk' => ?_⟩
      · rw [hn] at heq; cases heq
      · rw [hk'] at heq; cases heq
        exact ⟨id, sd, hd, rfl⟩
    · rename_i hn
      exact hjp _ _ ⟨Keeps.refl _, fun _ => rfl, fun k' hk' => absurd hk' (hn k')⟩
  intro _ s2 ⟨k2, c2⟩
  apply wp_modify
  refine site_wp_gen fun s4' e4 => ?_
  have g4 : UnitGrow s2 s4' := by
    subst e4
    constructor
    all_goals first
      | rfl | exact id | exact fun _ _ => rfl | exact fun _ h => MutFree.of_ctx h
      | exact ⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩
      | exact ⟨Nat.le_refl _, fun _ _ h => h⟩
      | exact fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)
  have sc4 : s4'.ctx.scopes = s2.ctx.scopes := by subst e4; rfl
  clear e4
  apply wpk_bind (fr_chkBlock _ _); intro bi s5 hB k5
  refine wp_of_ret (P := fun r => (∀ t x, 0 ≤ t → x ∈ bi.eff.suspWhy (· == t) →
      x ∈ r.eff.suspWhy (· == t)) ∧ ∀ x ∈ bi.eff.pauses, x ∈ r.eff.pauses) (by fr_tac)
    (by
      repeat' first
        | refine ret_bind fun _ => ?_
        | exact ret_pure ⟨fun t x h0 hx => esc_whyS h0 hx fun hc => by
              cases own with
              | none => rfl
              | some o => simp only [Option.isSome_some, Bool.and_true] at hc; simp [hc],
            fun x hx => esc_pauses hx fun hc => by
              cases own with
              | none => rfl
              | some o => simp only [Option.isSome_some, Bool.and_true] at hc; simp [hc]⟩
        | refine ret_ite (fun _ => ?_) (fun _ => ?_)
        | dsimp only
        | split)
    fun r sF kF hr hq => ?_
  have S4' := k5.trans kF
  have S2 := g4.keeps.trans S4'
  have S4 := k2.trans S2
  have S1 := k4.trans S4
  have S3 := k1.trans S1
  have SE := kR.trans (g3.keeps.trans S3)
  have P3 : Keeps s s3 := (kE.trans kR).trans g3.keeps
  have P1 := P3.trans k1
  have P4 := P1.trans k4
  have P2 := P4.trans k2
  have P4' := P2.trans g4.keeps
  have qB := site_q P4' k5 kF hq
  obtain ⟨⟨-, lE, -, wE, gE, pE, aE, -, zE, -, oE, mE, nE, sc, scE, hcE⟩, ⟨⟨bE, lnE, vnE⟩, ngE⟩, yE⟩ :=
    fE (site_q (Keeps.refl s) kE SE hq)
  have ngR : ∀ j < sR.ctx.locals.size, (sR.ctx.locals.getD j default).kind ≠ .generation := by
    subst hsR
    intro j hj
    by_cases h : j < sE.ctx.locals.size
    · exact fun hk => ngE j h ((congrArg (·.kind) (gR.locals.getD h)).symm.trans hk)
    · exact gR.newK j (by omega) hj
  have mE' := mE p (usesMut_false hfR hw)
  obtain ⟨e1, har⟩ := q1 (site_q P3 k1 S1 hq)
  have hL := fL (site_q P1 k4 S4 hq) sc (by rw [e1, g3.level]; subst hsR; exact lE)
    (by rw [e1, sc3, scE]) (by rw [e1, g3.frame, hsR])
  rw [e1] at hL
  obtain ⟨ps, hsc4, g34, hpars, hrng, -, hlv4, -, -⟩ := hL
  have hfst : (cl.params.zip op.params).map (·.1) = cl.params := List.map_fst_zip (by omega)
  rw [hfst] at hpars
  have hrng' : ∀ id ∈ locIds ps, sR.ctx.locals.size ≤ id := fun id hid =>
    Nat.le_trans g3.locals.size (hrng id hid).1
  have htr : ∀ {bd : List String}, InstSCov p K h inst bd cl.body bi.eff →
      InstSCov p K h inst bd cl.body r.eff := fun hc u hu hb j cp ci h1 h2 h3 =>
    (hc u hu hb j cp ci h1 h2 h3).mono_nonneg (hci0 ci (List.mem_of_getElem? h3)) hr
  subst hsR
  cases hkS : W2.kindS cl.kind with
  | false =>
    obtain ⟨-, hex⟩ := site_clause_w2 hw hhm hcl hkS
    have hcn := hops.cont_none hhm hcl hkS
    have e2 := c2.1 hcn
    subst e2
    rw [hcn, Option.toList_none, List.append_nil]
    exact htr (cov_clause_leaf (qs := cl.params) hscov hp hm hk hlen hnd hci (w2T hex) (wa_syn_cl hsy hhm hcl) hwd hout
      (kE.trans kR) lE wE gE pE aE (gR.flowSz zE)
      (fun f hf => by
        simp at hf; subst hf
        exact ⟨by simp [unitPush], nE.frameNode (l := ⟨cl.op, .frame, .unit, Check.OUTER, 0⟩) wE rfl
          rfl (cl.kind != .raise) []⟩) oE bE lnE vnE ngR (MutFree.of_ctx mE') yE.2 (by simpa using hcE)
      (g3.trans (g34.trans g4)) (by rw [sc4, hsc4]) (hpars.mono fun _ _ h => h.grow g4) hrng' hB qB)
  | true =>
    obtain ⟨-, hsusp⟩ := hw.clauseBody h hhm cl hcl
    obtain ⟨k, hkc, -, -, htl⟩ := hsusp hkS
    obtain ⟨id, sd, hd, e2⟩ := c2.2 k hkc
    have hsus : Check.suspends cl.kind = true := by
      revert hkS; cases cl.kind <;> simp [W2.kindS, Check.suspends]
    rw [hsus, if_pos rfl] at hd
    have kd : Keeps s4 sd := by
      have := fr_declare k (CTy.cont (CTy.of op.ret) cl.kind) cl.line s4
      rw [hd] at this
      exact this
    subst e2
    have qd := site_q P4 kd ((unitGrow_setOwner sd id .ownCont).keeps.trans S2) hq
    have hdq := unit_qs_declare (x := k) (t := CTy.cont (CTy.of op.ret) cl.kind) (line := cl.line)
      hsc4 (P := fun i st => i = s4.ctx.locals.size ∧
        st = unitDecl s4 k (CTy.cont (CTy.of op.ret) cl.kind) cl.line ps [sc]) ⟨rfl, rfl⟩
    unfold QS at hdq
    rw [hd] at hdq
    obtain ⟨rfl, rfl⟩ := hdq qd
    have gd := unitGrow_decl s4 k (CTy.cont (CTy.of op.ret) cl.kind) cl.line ps [sc]
    have go := unitGrow_setOwner (unitDecl s4 k (CTy.cont (CTy.of op.ret) cl.kind) cl.line ps [sc])
      s4.ctx.locals.size .ownCont
    have G4 : UnitGrow s4 s4' := gd.trans (go.trans g4)
    have hsc4' : s4'.ctx.scopes = [ps ++ [(k, .loc s4.ctx.locals.size)], sc] := by rw [sc4]; rfl
    have hspk : SPar (unitDecl s4 k (CTy.cont (CTy.of op.ret) cl.kind) cl.line ps [sc])
        (s.ctx.level + 1) ⟨k, .cont op.ret cl.kind⟩ (k, .loc s4.ctx.locals.size) := by
      refine ⟨rfl, _, rfl, .inl ⟨rfl, ⟨⟨k, .var, CTy.cont (CTy.of op.ret) cl.kind, s4.ctx.level, cl.line⟩,
        ?_, rfl, rfl, .inr ⟨op.ret, cl.kind, rfl, hret, hkS⟩⟩, ?_⟩, ?_⟩
      · simp [unitDecl, unitPush]
      · simp [unitDecl, unitPush, Flow.get_setOrig, Flow.get_set]
      · simp [lvlOf, unitDecl, unitPush, hlv4]
    have hpars' : UnitF2 (SPar s4' (s.ctx.level + 1))
        (cl.params ++ [(⟨k, .cont op.ret cl.kind⟩ : Param)]).reverse
        (ps ++ [(k, Binding.loc s4.ctx.locals.size)]).reverse := by
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append]
      exact .cons (hspk.grow (go.trans g4)) (hpars.mono fun _ _ h => h.grow G4)
    have hrngk : ∀ id ∈ locIds (ps ++ [(k, Binding.loc s4.ctx.locals.size)]),
        (unitPush sE ⟨cl.op, .frame, .unit, Check.OUTER, 0⟩ (cl.kind != .raise) []).ctx.locals.size ≤ id := by
      intro id hid
      rw [unit_locIds_append] at hid
      rcases List.mem_append.mp hid with hid | hid
      · exact hrng' id hid
      · simp only [locIds, List.mem_singleton] at hid
        subst hid
        exact Nat.le_trans g3.locals.size g34.locals.size
    have hb := cov_clause_leaf (qs := cl.params ++ [⟨k, .cont op.ret cl.kind⟩]) hscov hp hm hk hlen hnd
      hci (codeT_of_tailS k _ htl) (wa_syn_cl hsy hhm hcl) hwd hout (kE.trans kR) lE wE gE pE aE (gR.flowSz zE)
      (fun f hf => by
        simp at hf; subst hf
        exact ⟨by simp [unitPush], nE.frameNode (l := ⟨cl.op, .frame, .unit, Check.OUTER, 0⟩) wE rfl
          rfl (cl.kind != .raise) []⟩) oE bE lnE vnE ngR (MutFree.of_ctx mE') yE.2 (by simpa using hcE)
      (g3.trans (g34.trans G4)) hsc4' hpars' hrngk hB qB
    rw [hkc]
    simpa using htr hb

set_option maxHeartbeats 1000000 in
/-- The clauses of a body instance: what each may suspend through of Δ_inst (past its parameters
and `cont` binder) is covered by the `with`'s own part of their joined effects (`atWith` keeps
every clause's S edges). -/
theorem cov_clauses {p : Program} {K : List (Check.Inst × Summary)} {m : Nat}
    {t : St} {h : HandlerDecl} {ed : EffectDecl} {inst : List CapInfo} {withTy : CTy} {rE : Eff}
    {effs : List (Option Eff)}
    (hscov : SCovB p K m) (hfR : FragW4R p) (hw : DeclW3 p) (hp : t.prog = p)
    (hm : t.mute = 0)
    (hk : t.known = K) (hhm : h ∈ p.handlers) (hed : Check.effectDecl p h.effect = some ed)
    (hlen : h.caps.length = inst.length) (hnd : (h.caps.map (·.name)).Nodup)
    (hci : ∀ ci ∈ inst, ci.level ≤ t.ctx.level) (hci0 : ∀ ci ∈ inst, 0 ≤ ci.level)
    (hwd : ∀ cl ∈ h.clauses, 3 * wd cl.body + 1 < m)
    (hops : ClauseOps p) (hsy : SynOK p)
    (hout : Check.OUTER ≤ t.ctx.level) :
    QS (Check.chkClauses (m + 1 + 1) h ed ((h.caps.map (·.name)).zip inst) withTy rE effs) t
      fun r _ => ∀ cl ∈ h.clauses,
        InstSCov p K h inst (("self" :: cl.params.map (·.name)) ++ cl.cont.toList) cl.body r.2.1 := by
  rw [Check.chkClauses]
  refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac) (qs_mono (unit_qs_forIn h.clauses
    (fun done (b : Eff × Eff × List (Option Eff) × Bool × Bool × Nat) st => Same t st ∧
      ∀ cl ∈ done, InstSCov p K h inst (("self" :: cl.params.map (·.name)) ++ cl.cont.toList) cl.body b.2.1)
    (fun _ _ => by fr_tac) ?_ h.clauses [] rfl _ t ⟨Same.refl t, fun _ h => nomatch h⟩)
    fun b s1 hI _ _ => qs_pure hI.2)
  intro done cl rest b st hL ⟨hst, hdone⟩
  have hcl : cl ∈ h.clauses := by rw [← hL]; simp
  obtain ⟨esc, atWith, cls, rd, ri, i⟩ := b
  dsimp only
  split
  · rename_i op hop
    have hc : QS (Check.chkClause (m + 1) h cl op ((h.caps.map (·.name)).zip inst) withTy rE
        (effs[i]?).join) st fun r s' =>
          InstSCov p K h inst (("self" :: cl.params.map (·.name)) ++ cl.cont.toList) cl.body r.eff ∧
            Same st s' := by
      intro hq
      refine ⟨?_, inert_chkClause _ _ _ _ _ _ _ _ st⟩
      exact cov_clause_walk hscov hfR hw hops hsy (hst.keeps.prog.trans hp) (hst.keeps.mute.trans hm)
        (hst.keeps.known.trans hk) hhm hed hlen hnd (fun ci hci' => by rw [hst.ctx]; exact hci ci hci')
        hci0 hcl hop (hwd cl hcl) (by rw [hst.ctx]; exact hout) hq
    refine qs_bind' (inert_chkClause _ _ _ _ _ _ _ _).fr (fun _ => by fr_tac) (qs_mono hc
      fun r s2 ⟨hca, hs2⟩ _ _ => ?_)
    -- the `with`'s own part of a clause's effect has its S edges
    have hX : SLe r.eff (if (Check.isTailLike cl.kind && !Check.writesResume cl.body) = true then
        { r.eff with aborts := [] } else r.eff) := by
      split
      · exact ⟨fun _ _ h => h, fun _ h => h⟩
      · exact SLe.refl _
    have hI : Same t s2 ∧ ∀ c ∈ done ++ [cl],
        InstSCov p K h inst (("self" :: c.params.map (·.name)) ++ c.cont.toList) c.body
          (atWith.join (if (Check.isTailLike cl.kind && !Check.writesResume cl.body) = true then
            { r.eff with aborts := [] } else r.eff)) :=
      ⟨hst.trans hs2, fun c hc' => by
        rcases List.mem_append.mp hc' with hc' | hc'
        · exact (hdone c hc').mono (sle_join_left _ _)
        · simp only [List.mem_singleton] at hc'; subst hc'
          exact hca.mono (hX.trans (sle_join_right _ _))⟩
    split
    · exact qs_pure ⟨_, rfl, hI⟩
    · exact qs_pure ⟨_, rfl, hI⟩
  · rename_i hnone
    exfalso
    have hf := ((hops h hhm).2 cl hcl).1
    have he : W2.findEffect p h.effect = some ed := hed
    simp only [W2.findOp, he, Option.bind_some, Option.isSome_iff_exists] at hf
    obtain ⟨op, hop⟩ := hf
    exact hnone op hop

/-- What a capability `c` that `finally` must not suspend through (its own, at `ci`, listing only
its effect's ops) is S-used for: nothing that gives such an edge. -/
theorem fin_own {p : Program} {K : List (Check.Inst × Summary)} {bs : List (String × Binding)}
    {c : String} {ci : CapInfo} {M : List SUse} {e : Eff}
    (hf : (bs.find? (·.1 == c)).map (·.2) = some (.cap ci))
    (hops : ∀ op ∈ ci.sig.kinds.map (·.1), op ∈ (W2.effOps p ci.sig.effect).map (·.name))
    (hS : ∀ x, x ∉ e.suspWhy (· == ci.level)) (hSC : SCov p K bs M e) :
    ∀ u ∈ M, u.1 = c → OwnSUse K (toSig ci.sig) u.2 := by
  intro u hu huc
  have h1 := hSC u hu ci (by rw [huc]; exact hf)
  refine ⟨fun o ho => ?_, h1.2.confK hops⟩
  show (ci.sig.kinds.lookup o).any W2.kindS = false
  cases hq : (ci.sig.kinds.lookup o).any W2.kindS
  · rfl
  · exact absurd (h1.1 o ho hq).1 (hS _)

set_option maxHeartbeats 1000000 in
/-- `finally` in its body instance: what it may suspend through of Δ_inst is covered by the
effect it returns, past its own capability (at `info`, listing only its effect's ops);
R-Conform: it does not suspend through its own capability. -/
theorem cov_fin {p : Program} {K : List (Check.Inst × Summary)} {m : Nat} {t : St}
    {h : HandlerDecl} {fb : Expr} {inst : List CapInfo} {info : CapInfo} {withTy : CTy} {rE : Eff}
    (hscov : SCovB p K m) (hfR : FragW4R p) (hw : DeclW3 p) (hsy : SynOK p) (hp : t.prog = p)
    (hm : t.mute = 0)
    (hk : t.known = K) (hh : h ∈ p.handlers) (hfb : h.finBody = some fb)
    (hlen : h.caps.length = inst.length) (hnd : (h.caps.map (·.name)).Nodup)
    (hci : ∀ ci ∈ inst, ci.level < t.ctx.level) (hinfo : info.level = t.ctx.level)
    (hiops : ∀ op ∈ info.sig.kinds.map (·.1), op ∈ (W2.effOps p info.sig.effect).map (·.name))
    (hfuel : 3 * wd fb + 1 < m) (hlv : Check.OUTER ≤ t.ctx.level) :
    QS (Check.chkFinally (m + 1) h fb info ((h.caps.map (fun c : CapParam => c.name)).zip inst) withTy rE) t
      fun r _ => InstSCov p K h inst ("self" :: h.finallyCap.toList) fb r.1 ∧
        ∀ c, h.finallyCap = some c → ∀ u ∈ suses fb, u.1 = c → OwnSUse K (toSig info.sig) u.2 := by
  have hfbw : codeS1 fb = true := hw.finBody h hh fb hfb
  have hmw := hw.mutFree h hh
  have hum : Check.usesMut t.prog = false := hp ▸ usesMut_false hfR hw
  simp only [Check.chkFinally]
  apply wp_qs; apply wp_prog; apply wp_save; apply fin_wp_of_qs
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_and (fin_qs_enterHL _ _ _ _ _ t)
    (qs_and (fin_qs_enterHL_kb _ _ _ _ _ t) (fin_qs_enterHL_ng _ _ _ _ _ t))) fun _ s1 H _ _ => ?_)
  obtain ⟨⟨hk1, hl1, -, hw1, hg1, hp1, ha1, -, hz1, hf1, ho1, hmf1, -, sc, hsc1, hr1⟩, ⟨hb1, hln1, hvn1⟩,
    ng1⟩ := H
  -- the own capability, `resume`'s type, the re-entry fields; no `mut` field (`DeclW3.mutFree`)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) ?_
  unfold Check.modifyCtx
  refine qs_modify fun _ _ => ?_
  generalize hs2 : ({ s1 with ctx := _ } : St) = s2
  have g2 : HLG s1 s2 := by
    subst hs2
    exact HLG.ctx ⟨UnitGrow.refl s1, rfl⟩ _ rfl rfl rfl rfl rfl rfl rfl rfl
      (by simp only [ho1]; exact hmw) rfl rfl rfl
  -- `self`'s field locals
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (unit_qs_forIn h.fields
    (fun _ (b : List (String × Nat)) st => HLG s1 st ∧ ∀ x id, (x, id) ∈ b → id < st.ctx.locals.size)
    (fun _ _ => by split <;> fr_tac) ?_ h.fields [] rfl [] s2 ⟨g2, fun _ _ h => nomatch h⟩)
    fun fs s3 h3 _ _ => ?_)
  · intro done a _ b st _ ⟨hg', hb'⟩
    split
    · refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (unit_qs_newLocal fun _ _ => ?_)
      refine qs_pure ⟨_, rfl, hg'.push _ _ _, fun x id hx => ?_⟩
      simp only [unitPush, Array.size_push]
      rcases List.mem_append.mp hx with hx | hx
      · have := hb' x id hx; omega
      · simp only [List.mem_singleton, Prod.mk.injEq] at hx; omega
    · exact qs_pure ⟨_, rfl, hg', hb'⟩
  obtain ⟨g3, hlt3⟩ := h3
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) ?_
  refine qs_modify fun _ _ => ?_
  have g3' := g3.map (fun c => { c with selfFields := some fs })
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) g3.1.selfDeps g3.1.instStates
    g3.1.selfState g3.1.answer (hsty := g3.1.selfTy) (hsfl := rfl)
  -- `self`'s fields received in `*self`: nothing without `&mut` (`receiveSelf_free`)
  simp -zeta only [Check.receiveSelf_free hum, pure_bind]
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_modify fun _ _ => ?_)
  generalize hs4 : ({ ({ s3 with ctx := _ } : St) with handed := _ } : St) = s4
  have g4 : HLG { s1 with ctx := { s1.ctx with selfFields := some fs } } s4 := by
    subst hs4
    exact ⟨g3'.1.trans ⟨⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩,
      rfl, rfl, rfl, rfl, rfl, ⟨Nat.le_refl _, fun _ _ h => h⟩, rfl, rfl, id, fun _ _ => rfl, rfl, rfl,
      fun _ h => MutFree.of_ctx h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩, g3'.2⟩
  have sf4 : s4.ctx.selfFields = some fs := by subst hs4; rfl
  have hlt4 : ∀ x id, (x, id) ∈ fs → id < s4.ctx.locals.size := by subst hs4; exact hlt3
  have sc4 := g4.2
  have g4 := g4.1
  have kq : Keeps t s4 := hk1.trans ((keeps_triv rfl rfl rfl rfl rfl rfl rfl :
      Keeps s1 { s1 with ctx := { s1.ctx with selfFields := some fs } }).trans g4.keeps)
  have hlv4 : s4.ctx.level = t.ctx.level + 1 := g4.level.trans hl1
  have hbinds : binds s4.ctx = sc.reverse := by simp [binds, sc4.trans hsc1]
  have hL : ∀ q ∈ (h.caps.map (·.name)).zip inst ++ (h.finallyCap.map (·, info)).toList,
      q.2.level ≤ t.ctx.level := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact Int.le_of_lt (hci _ (List.of_mem_zip hq).2)
    · cases hfc : h.finallyCap with
      | none => rw [hfc] at hq; cases hq
      | some c =>
        rw [hfc] at hq
        simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hq
        subst hq
        exact Int.le_of_eq hinfo
  have hcapl : ∀ x ci, ((binds s4.ctx).find? (·.1 == x)).map (·.2) = some (.cap ci) →
      ci.level ≤ t.ctx.level := by
    intro x ci hf
    obtain ⟨e, he, -, he2⟩ := unit_find_mem hf
    rw [hbinds] at he
    obtain ⟨q, hq, -, ci', h2, -, h4, -⟩ := hr1.mem_right e (List.mem_reverse.mp he)
    rw [he2] at h2; cases h2
    rw [h4]; exact hL q hq
  have hids : locIds (binds s4.ctx) = [] := fin_locIds_caps fun b hb => by
    rw [hbinds] at hb
    obtain ⟨q, -, -, ci, hci', -⟩ := hr1.mem_right b (List.mem_reverse.mp hb)
    exact ⟨ci, hci'⟩
  have hw4 : s4.ctx.withs = [] := g4.withs.trans hw1
  have hg4 : s4.ctx.guards = [] := g4.guards.trans hg1
  have hp4 : s4.ctx.pending = [] := g4.pending.trans hp1
  have ha4 : s4.aborted = [] := g4.aborted.trans ha1
  have hpend : ∀ id, id ∉ s4.ctx.pending := by rw [hp4]; exact fun _ h => nomatch h
  have hguard : ∀ g, g ∉ s4.ctx.guards := by rw [hg4]; exact fun _ h => nomatch h
  have hwith : ∀ u, u ∉ s4.ctx.withs := by rw [hw4]; exact fun _ h => nomatch h
  have habs : ∀ u F, s4.aborted.lookup u ≠ some F := by rw [ha4]; exact fun _ _ h => nomatch h
  have hnoid : ∀ id, id ∉ locIds (binds s4.ctx) := by rw [hids]; exact fun _ h => nomatch h
  have hwinv : WInv p s4 :=
    { prog := kq.prog.trans hp, mute := kq.mute.trans hm
      abKeys := fun u F h => absurd h (habs u F)
      withsLt := fun u h => absurd h (hwith u)
      pendLe := fun id h => absurd h (hpend id)
      pendSz := fun id h => absurd h (hpend id)
      pendFresh := fun id h => absurd h (hpend id)
      pendNG := fun id h => absurd h (hpend id)
      abPend := fun u F h => absurd h (habs u F)
      guardIds := fun g h => absurd h (hguard g)
      flowSz := g4.flowSz hz1
      bindSz := fun id h => absurd h (hnoid id)
      bindLe := fun id h => absurd h (hnoid id)
      guardLe := fun g h => absurd h (hguard g)
      abSz := fun u F h => absurd h (habs u F)
      outer := by rw [hlv4]; omega
      capsLe := fun x ci h => by have := hcapl x ci h; rw [hlv4]; omega
      frame := fun f h => by rw [g4.frame.trans hf1] at h; cases h
      selfIds := fun ws hws x id hx => by
        rw [sf4] at hws; cases hws
        exact ⟨hlt4 x id hx, hnoid id, hpend id, by rw [g4.frame.trans hf1]; exact fun h => nomatch h⟩
      ownW := g4.ownWrites.trans ho1
      mutFree := g4.mutFree p (MutFree.of_ctx (hmf1 p (usesMut_false hfR hw)))
      stack := .inl hg4
      kb := g4.keepBlock.trans hb1
      loanK := fun q h => by rw [g4.loans.trans hln1] at h; cases h
      varK := fun q h => by rw [g4.variants.trans hvn1] at h; cases h
      genU := fun j hj hk => by
        by_cases h : j < s1.ctx.locals.size
        · exact absurd ((congrArg (·.kind) (g4.locals.getD h)).symm.trans hk) (ng1 j h)
        · exact absurd hk (g4.newK j (Nat.not_lt.mp h) hj) }
  have hscov' := hscov fb hfuel s4 (w2T hfbw) hwinv ⟨wa_syn_fin hsy hh hfb, .inl hg4⟩ (kq.known.trans hk)
    (fun x ci hf => by have := hcapl x ci hf; rw [hlv4]; omega)
  have hm4 : s4.mute = 0 := kq.mute.trans hm
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono hscov'
    fun i s5 HS5 hm5 _ => ?_)
  have hm0 : s5.mute = 0 := hm5.trans hm4
  obtain ⟨sc1, sc2, rfl, r1, r2⟩ := fin_f2_append_left hr1
  rw [hbinds, List.reverse_append] at HS5
  have hA2 : ∀ a ∈ sc2.reverse, ∀ x : String, x ∉ "self" :: h.finallyCap.toList → a.1 ≠ x := by
    intro a ha x hb e
    obtain ⟨q, hq, h1, -⟩ := r2.mem_right _ (List.mem_reverse.mp ha)
    cases hfc : h.finallyCap with
    | none => rw [hfc] at hq; cases hq
    | some c =>
      rw [hfc] at hq
      simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hq
      subst hq
      exact hb (by rw [hfc]; simp [← e, h1])
  have key : ¬ ((i.eff.aborts.any fun x => x.fst == info.level) ||
      i.eff.susp.any fun x => x.fst == info.level) = true →
      InstSCov p K h inst ("self" :: h.finallyCap.toList) fb (i.eff.withoutLevel info.level) ∧
      ∀ c, h.finallyCap = some c → ∀ u ∈ suses fb, u.1 = c → OwnSUse K (toSig info.sig) u.2 := by
    intro hc
    refine ⟨fun u hu hb j cp ci hj hn hci' => ?_, fun c hfc => ?_⟩
    · apply SCovC.without (by have := hci ci (List.mem_of_getElem? hci'); omega)
      exact inst_scovC r1 hnd (by simp [hlen]) HS5 hu (fun a ha => hA2 a ha u.1 hb)
        (by simp [List.getElem?_map, hj, hn]) hci'
    · rw [hfc] at r2
      simp only [Option.map_some, Option.toList_some] at r2
      cases r2 with
      | cons hr r3 =>
      cases r3
      rename_i b
      obtain ⟨h1, ci', h2, h3, h4, -⟩ := hr
      have hf : (([b].reverse ++ sc1.reverse).find? (·.1 == c)).map (·.2) = some (.cap ci') := by
        rw [List.reverse_singleton, List.singleton_append, List.find?_cons,
          show (b.1 == c) = true by simp [h1]]
        simp [h2]
      have hS : ∀ x, x ∉ i.eff.suspWhy (· == ci'.level) := fun x hx => hc (by
        obtain ⟨y, hy, hye⟩ := List.mem_map.mp (level_of_suspWhy hx)
        simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
        exact .inr ⟨y, hy, by rw [hye, h4]⟩)
      have := fin_own hf (by rw [h3]; exact hiops) hS HS5
      rw [h3] at this
      exact this
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_get fun _ _ => ?_)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_modify fun _ _ => ?_)
  split
  · exact qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_errBlamed hm0)
  next hlin =>
  split
  · exact qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_errBlamed hm0)
  next hmd =>
  rw [Check.finRelease_free (hp ▸ usesMut_false hfR hw), pure_bind,
    Check.noteWithin_free (hp ▸ usesMut_false hfR hw), pure_bind]
  refine fin_qs_getFlow_bind ?_
  split
  · refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (unit_qs_forIn fs
      (fun _ _ st => st = { s5 with handed := s5.handed.drop 1 }) (fun _ _ => by fr_tac) ?_
      fs [] rfl PUnit.unit _ rfl) fun _ st heq _ _ => ?_)
    · intro done a _ b st _ hst
      subst hst
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (fin_qs_local fun _ _ => ?_)
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_owned fun _ _ => ?_)
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (fin_qs_owes fun _ _ => ?_)
      split
      · exact qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_err hm0)
      · exact qs_pure ⟨_, rfl, rfl⟩
    subst heq
    split
    · exact qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_err hm0)
    next hc => exact fin_qs_restore_pure (key hc)
  · split
    · exact qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_err hm0)
    next hc => exact fin_qs_restore_pure (key hc)

set_option maxHeartbeats 16000000 in
/-- What a handler's clauses and `finally` may suspend through of Δ_inst its published facts
suspend through, and `finally` does not suspend through its own capability. -/
theorem handler_cov {p : Program} {K : List (Check.Inst × Summary)}
    {h : HandlerDecl} {b : Check.UnitBounds} {s : St} (hP : CovP p K) (hfR : FragW4R p)
    (hw : DeclW3 p)
    (hfuel : FuelOK p) (hops : ClauseOps p) (hsy : SynOK p) (hp : s.prog = p) (hm : s.mute = 0)
    (hk : s.known = K)
    (hh : Check.handlerDecl p h.name = some h) (hbl : b.caps.length = h.caps.length)
    (hnd : (h.caps.map (·.name)).Nodup) :
    QS (Check.chkHandlerBody Check.fuel h b) s fun sm _ => ∀ hi, sm.handler = some hi →
      ∀ sm' : Check.Summary, sm'.bounds = b.caps → K.lookup (.handler h.name) = some sm' →
        (∀ cl ∈ h.clauses,
          SBodyCov K h sm' hi (("self" :: cl.params.map (·.name)) ++ cl.cont.toList) cl.body) ∧
        ∀ fb, h.finBody = some fb →
          SBodyCov K h sm' hi ("self" :: h.finallyCap.toList) fb ∧ FinOwn p K h fb := by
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
    wp_jpi (fun _ (hiW : Check.HandlerIface) s12 => s12 = s11)
    · intro _ hiW s12 e12
      wp_leq; intro withTy hwt
      wp_let
      wp_jpi (fun _ (fin? : Option (Check.Eff × Nat)) t0 => Same s12 t0 ∧
        ((h.finBody = none ∧ fin? = none) ∨ ∃ fb fe fo, h.finBody = some fb ∧
          (Check.chkFinally Check.fuel h fb info instCaps withTy rE').run s12 = ((fe, fo), t0) ∧
          fin? = some (fe, h.finLine)))
      · intro _ fin? t0 ⟨hS0, hfin⟩
        apply wpk_bind (fr_chkClauses _ _ _ _ _ _ _)
        intro x t1 hcls hk1'
        obtain ⟨esc, atWith, clauseEffs, rD, rI⟩ := x
        dsimp -zeta only
        wp_leq; intro facts hfacts
        wp_leq; intro hiF hhiF
        wp_jpi (fun _ t2 => t2 = t1 ∨ (Keeps t1 t2 ∧ t1.diags.length < t2.diags.length))
        · intro _ t2 ht2
          apply wpk_takeWithin
          intro _ hq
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
          have qF : Quiet s12 t0 := quiet_of_len hS0.keeps (by omega)
          have qC : Quiet t0 t2 := quiet_of_len hk1' (by omega)
          have q34 : Quiet s3 s4 := quiet_of_len hs4.keeps (by omega)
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
          -- the uids: Δ_inst's fresh and consecutive, the own instance's later
          have hcu : scope0.map capUid = cis.map (·.uid) := by
            rw [hsc, List.map_map]
            have e : (capUid ∘ fun x : String × CapInfo => (x.1, Binding.cap x.2)) = (fun x : CapInfo => x.uid) ∘ Prod.snd := rfl
            rw [e, ← List.map_map, List.map_snd_zip (by rw [hcl']; exact Nat.le_refl _)]
          have huidN : inst.map (·.uid) = List.range' s.nextUid h.caps.length := by
            rw [hinstE, hRelevel_uid, ← hcu, hu1, hzl]
          have hundI : (inst.map (·.uid)).Nodup := by rw [huidN]; exact List.nodup_range'
          have huown : uid ∉ inst.map (·.uid) := by
            have := hk7.uid; have := hk6.uid; have := hs5.keeps.uid; have := hs4.keeps.uid
            have := hk3.uid; have := hk2.uid
            rw [hzl] at hu2
            have e1 : s1.nextUid = s.nextUid + h.caps.length := hu2
            rw [huidN]; intro hmem
            have := List.mem_range'_1.mp hmem
            omega
          have hed' : Check.effectDecl p h.effect = some ed := by rw [← hp]; exact hed
          have hisig : toSig info.sig = W2.handlerSig p h := by
            have r3 := wa_qs_handlerSig (h := h) (ed := ed) (inst := inst) hm3
            unfold QS at r3; rw [h4] at r3
            obtain ⟨hse, hsk, -⟩ := r3 q34
            rw [hinfo]; exact (wa_sig hed' hse hsk).2
          have hcil : ∀ ci ∈ inst, ci.level < h.caps.length := by
            intro ci hci
            obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hci
            rw [(hlev j ci hj).1]
            have := (List.getElem?_eq_some_iff.mp hj).1
            omega
          have hmemC : ∀ cl ∈ h.clauses, cl.body ∈ unitBodies p := fun cl hcl =>
            List.mem_append_right _ (List.mem_flatMap.mpr ⟨h, hhm,
              List.mem_append_left _ (List.mem_map.mpr ⟨cl, hcl, rfl⟩)⟩)
          have hfuelC : ∀ cl ∈ h.clauses, 3 * wd cl.body + 1 < 9998 := fun cl hcl => by
            have := hfuel cl.body (hmemC cl hcl); simp only [Check.fuel] at this; omega
          -- the clauses
          have r5 := cov_clauses (m := 9998) (t := t0) (rE := rE) (effs := effs) (withTy := withTy)
            (scov_fuel hP 9998 (by decide)).b hfR hw
            (by rw [hS0.keeps.prog]; exact hp11)
            (by rw [hS0.keeps.mute]; exact hm11) (by rw [hS0.keeps.known, hk11, hk]) hhm hed'
            hilen.symm hnd (fun ci h' => by rw [hlt0]; exact Int.le_of_lt (hcil ci h'))
            (fun ci h' => by
              obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h'
              rw [(hlev j ci hj).1]; exact Int.natCast_nonneg j)
            hfuelC hops hsy (by rw [hlt0]; simp [Check.OUTER])
          have hcls' : (Check.chkClauses (9998 + 1 + 1) h ed ((h.caps.map (·.name)).zip inst) withTy rE effs).run t0 =
              ((esc, atWith, clauseEffs, rD, rI), t2) := by rw [← hicE', ← hrE']; exact hcls
          unfold QS at r5; rw [hcls'] at r5
          have hclAt := r5 qC
          -- `finally`'s own capability lists exactly its effect's ops
          have hiops : ∀ op ∈ info.sig.kinds.map (·.1),
              op ∈ (W2.effOps p info.sig.effect).map (·.name) := by
            have hk' : info.sig.kinds = (W2.handlerSig p h).kinds := congrArg W2.Sig.kinds hisig
            have he' : info.sig.effect = (W2.handlerSig p h).effect := congrArg W2.Sig.effect hisig
            intro op hop
            rw [hk'] at hop
            rw [he']
            simp only [W2.handlerSig, List.map_map] at hop ⊢
            simpa [Function.comp_def] using hop
          -- `finally`
          have hfinF : ∀ fb, h.finBody = some fb → ∃ fe, facts.fin = some fe ∧
              InstSCov p K h inst ("self" :: h.finallyCap.toList) fb fe ∧
              ∀ c, h.finallyCap = some c → ∀ u ∈ suses fb, u.1 = c → OwnSUse K (toSig info.sig) u.2 := by
            intro fb hfb
            rcases hfin with ⟨hnone, -⟩ | ⟨fb', fe, fo, hfb', hfr, hfin'⟩
            · rw [hnone] at hfb; cases hfb
            · rw [hfb] at hfb'; cases hfb'
              refine ⟨fe, by rw [hfacts, hfin']; rfl, ?_⟩
              have hmemF : fb ∈ unitBodies p := List.mem_append_right _ (List.mem_flatMap.mpr ⟨h, hhm,
                List.mem_append_right _ (by simp [hfb])⟩)
              have r6 := cov_fin (m := 9999) (t := s12) (info := info) (withTy := withTy) (rE := rE)
                (scov_fuel hP 9999 (by decide)).b hfR hw hsy hp11 hm11
                (hk11.trans hk) hhm hfb hilen.symm hnd
                (fun ci h' => by rw [hl11]; exact hcil ci h') (by rw [hinfo, hml, hl3, hl11]) hiops
                (by have := hfuel fb hmemF; simp only [Check.fuel] at this; omega)
                (by rw [hl11]; simp [Check.OUTER])
              have hfr' : (Check.chkFinally (9999 + 1) h fb info ((h.caps.map (·.name)).zip inst) withTy rE).run s12 =
                  ((fe, fo), t0) := by rw [← hicE', ← hrE']; exact hfr
              unfold QS at r6; rw [hfr'] at r6
              exact r6 qF
          -- the published facts
          intro hi' ehi sm' hsm' hsmK
          have ehi' : hiF = hi' := Option.some.inj ehi
          subst ehi'
          have hF : hiF.facts = Check.exportFacts facts (inst.map (·.uid)) uid := by rw [hhiF]
          have hj : ∀ (j : Nat) bd, sm'.bounds[j]? = some bd → j < h.caps.length →
              ∃ ci, inst[j]? = some ci ∧ ci.level = (j : Int) ∧ ci.sig = bd.sig := by
            intro j bd hbd hjc
            rw [hsm'] at hbd
            have hjl : j < inst.length := by rw [hilen]; exact hjc
            refine ⟨inst[j], List.getElem?_eq_getElem hjl, ?_⟩
            obtain ⟨hl, hs⟩ := hlev j _ (List.getElem?_eq_getElem hjl)
            refine ⟨hl, ?_⟩
            rw [hbd] at hs; simpa using hs
          -- Δ_inst's bounds list only their effects' ops
          have hbops : ∀ (j : Nat) cp bd, h.caps[j]? = some cp → sm'.bounds[j]? = some bd →
              ∀ op ∈ bd.sig.kinds.map (·.1), op ∈ (W2.effOps p bd.sig.effect).map (·.name) := by
            intro j cp bd hcp hbd op hop
            have hm : (cp, bd) ∈ h.caps.zip sm'.bounds :=
              List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hcp, hbd⟩)
            obtain ⟨he, hk', -⟩ := hP.bnds h hhm sm' hsmK _ hm
            rw [he]; exact hk' op hop
          refine ⟨fun cl hcl u hu hb j cp bd hjc hn hbd => ?_,
            fun fb hfb => ⟨fun u hu hb j cp bd hjc hn hbd => ?_, fun c hfc => ?_⟩⟩
          · obtain ⟨ci, hci', hl, hsig⟩ := hj j bd hbd (List.getElem?_eq_some_iff.mp hjc).1
            refine scovH_of hsig (hbops j cp bd hjc hbd) (fun o hc => ?_)
              (hclAt cl hcl u hu hb j cp ci hjc hn hci')
            have he : hiF.facts.esc = (atWith.rename (exportRen (inst.map (·.uid)) uid)).canon := by
              rw [hF, exportFacts_esc, hfacts]
            refine Bool.and_eq_true_iff.mpr ⟨suspAt_of (.inl ?_), Bool.or_eq_true_iff.mpr (.inl
              (List.contains_iff_mem.mpr ?_))⟩
            · rw [he]; exact mem_suspWhy_canon.mpr (export_fixedS (hl ▸ hc.1))
            · rw [he]; exact export_pauses hundI huown (by simp [hci']) hc.2
          · obtain ⟨ci, hci', hl, hsig⟩ := hj j bd hbd (List.getElem?_eq_some_iff.mp hjc).1
            obtain ⟨fe, hfe, hcf, -⟩ := hfinF fb hfb
            have hfin2 : hiF.facts.fin.getD {} = (fe.rename (exportRen (inst.map (·.uid)) uid)).canon := by
              rw [hF, exportFacts_fin, hfe]; rfl
            refine scovH_of hsig (hbops j cp bd hjc hbd) (fun o hc => ?_)
              (hcf u hu hb j cp ci hjc hn hci')
            refine Bool.and_eq_true_iff.mpr ⟨suspAt_of (.inr ?_), Bool.or_eq_true_iff.mpr (.inr
              (List.contains_iff_mem.mpr ?_))⟩
            · rw [hfin2]; exact mem_suspWhy_canon.mpr (export_fixedS (hl ▸ hc.1))
            · rw [hfin2]; exact export_pauses hundI huown (by simp [hci']) hc.2
          · obtain ⟨fe, -, -, hown'⟩ := hfinF fb hfb
            rw [← hisig]
            exact hown' c hfc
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
      next _ t => wp_let; exact hjp1 () _ s11 rfl
      next hn => exact hjp1 () _ s11 rfl
  next hnone =>
    apply wp_pure
    intro _
    exfalso
    obtain ⟨ed, hed⟩ := Option.isSome_iff_exists.mp (hP.effs h hhm)
    exact hnone ed (by rw [hp]; exact hed)
end KW.Refine
