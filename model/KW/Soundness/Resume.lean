/-
Suspension (W₃, docs/research/w3-kernel.md §4 steps 3–6): a `linear`/`once` perform captures the
frames down to its handler's delimiter and runs the clause, whose frame types the continuation as
the perform's stack was typed; `resume`/`cancel` put the frames back above a `resumeRet` bridge
over the clause's inert scope ends.
-/
module

public import KW.Soundness.ContTy
public import KW.Soundness.KeepCont

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert} {g : Ghost}

/-! ## Names -/

theorem find_split : ∀ {Γ : Ctx} {x : String} {e : Entry}, Γ.find x = some e →
    ∃ A B, Γ = A ++ (x, e) :: B ∧ ∀ y ∈ A, y.1 ≠ x
  | [], _, _, h => by simp [Ctx.find] at h
  | (y, a) :: Γ, x, e, h => by
    simp only [Ctx.find] at h
    split at h
    · rename_i hy; cases h; simp at hy; subst hy; exact ⟨[], Γ, rfl, by simp⟩
    · rename_i hy
      obtain ⟨A, B, rfl, hA⟩ := find_split h
      refine ⟨(y, a) :: A, B, rfl, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · simpa using hy
      · exact hA z hz

theorem find_of_split : ∀ {A B : Ctx} {x : String} {e : Entry}, (∀ y ∈ A, y.1 ≠ x) →
    (A ++ (x, e) :: B).find x = some e
  | [], _, _, _, _ => by simp [Ctx.find]
  | (y, a) :: A, B, x, e, h => by
    have : (y == x) = false := by simpa using h (y, a) (by simp)
    simp only [List.cons_append, Ctx.find, this, Bool.false_eq_true, ite_false]
    exact find_of_split fun z hz => h z (List.mem_cons_of_mem _ hz)

/-- Non-tail code leaves an owned continuation local owned (Lemma A, `keep_cont_w4`), and the
local is still the one its name finds. -/
theorem find_keep_cont {Γ : Ctx} {e : Expr} {o : Out} {x : String} {t : Ty}
    (ht : isCont t = true) (hw : W4.exprInW4m (matchOk p) e = true) (hchk : chk p C Γ e = some o)
    (hf : Γ.find x = some (.loc t true)) : o.ctx.find x = some (.loc t true) := by
  obtain ⟨A, B, rfl, hA⟩ := find_split hf
  obtain ⟨⟨A', B', hctx, hlen⟩, -⟩ :=
    keep_cont_w4 (p := p) (C := C) (n := B.length) ht e hw hchk ⟨A, B, rfl, rfl⟩
  have hn := (chk_gle e hchk).names
  rw [hctx] at hn ⊢
  apply find_of_split
  have hlenA : A'.length = A.length := by
    have := congrArg List.length hn; simp at this; omega
  have hA' : A'.map Prod.fst = A.map Prod.fst := by
    have := congrArg (List.take A.length) hn
    simp only [List.map_append, List.map_cons] at this
    rwa [List.take_append_of_le_length (by simp [hlenA]), List.take_append_of_le_length (by simp),
      List.take_of_length_le (by simp [hlenA]), List.take_of_length_le (by simp)] at this
  intro y hy hyx
  have : y.1 ∈ A.map Prod.fst := hA' ▸ List.mem_map_of_mem hy
  obtain ⟨z, hz, hzy⟩ := List.mem_map.mp this
  exact hA z hz (hzy.trans hyx)

/-! ## The bridge: a clause's inert scope ends -/

theorem withInst_and {σ : Store} {i : Nat} {P Q : HandlerDecl → HCert → Prop}
    (h1 : WithInst p C σ i P) (h2 : WithInst p C σ i Q) :
    WithInst p C σ i fun h ce => P h ce ∧ Q h ce := by
  obtain ⟨inst, h, caps, ce, e1, e2, e3, e4, e5, e6, e7, e8, e9, hp⟩ := h1
  obtain ⟨inst', h', caps', ce', e1', e2', e3', -, -, -, -, -, -, hq⟩ := h2
  rw [e1] at e1'; cases e1'; rw [e2] at e2'; cases e2'; rw [e3] at e3'; cases e3'
  exact ⟨inst, h, caps, ce, e1, e2, e3, e4, e5, e6, e7, e8, e9, hp, hq⟩

section
variable {σ : Store}

/-- Scope ends of a clause that resumed, and its frame: their cells hold nothing to destroy, are
at or above the watermark of the code below, and are not its; the frame holds the loan exactly
when its handler is exclusive. -/
theorem kty_inert {i : Nat} {op : String} {cs : List Nat} {ex : Bool} {rest : List Frame}
    {Γ : Ctx} {env : Env} {T : Ty} {os : List Node} {ab : Bool} {w n : Nat} (hex : ExOK σ i ex)
    (hsa : SuspAt σ.insts i op) :
    ∀ {CP : List Frame}, (∀ f ∈ CP, ∃ cs', f = .cells cs') →
      (∀ c ∈ framesCells CP ++ cs, CellSafe p σ c ∧ w ≤ c ∧ c ∉ cellsOf env) →
      KTy p C σ Γ env T os ab w n rest →
      KTy p C σ Γ env T os ab w n (CP ++ .clause i op cs ex :: rest)
  | [], _, hc, h => by
    simp only [List.nil_append]; rw [KTy]
    exact .inl ⟨hsa, hex, fun c hc' => hc c (by simp [framesCells, hc']), h⟩
  | f :: CP, hCP, hc, h => by
    obtain ⟨cs', rfl⟩ := hCP f (by simp)
    simp only [List.cons_append]; rw [KTy]
    refine .inr ⟨fun c hc' => hc c (by simp [framesCells, hc']), kty_inert hex hsa
      (fun f hf => hCP f (by simp [hf])) (fun c hc' => hc c ?_) h⟩
    simp only [framesCells, List.mem_append] at hc' ⊢
    rcases hc' with h | h
    · exact .inl (.inr h)
    · exact .inr h

theorem uty_inert {i : Nat} {op : String} {cs : List Nat} {ex : Bool} {rest : List Frame} {t : Nat}
    {Γ : Ctx} {env : Env} {w n : Nat} (hex : ExOK σ i ex) (hsa : SuspAt σ.insts i op) :
    ∀ {CP : List Frame}, (∀ f ∈ CP, ∃ cs', f = .cells cs') →
      (∀ c ∈ framesCells CP ++ cs, CellSafe p σ c ∧ w ≤ c ∧ c ∉ cellsOf env) →
      UTy p C σ t Γ env w n rest → UTy p C σ t Γ env w n (CP ++ .clause i op cs ex :: rest)
  | [], _, hc, h => by
    simp only [List.nil_append]; rw [UTy]
    exact .inl ⟨hsa, hex, fun c hc' => hc c (by simp [framesCells, hc']), h⟩
  | f :: CP, hCP, hc, h => by
    obtain ⟨cs', rfl⟩ := hCP f (by simp)
    simp only [List.cons_append]; rw [UTy]
    refine .inr ⟨fun c hc' => hc c (by simp [framesCells, hc']), uty_inert hex hsa
      (fun f hf => hCP f (by simp [hf])) (fun c hc' => hc c ?_) h⟩
    simp only [framesCells, List.mem_append] at hc' ⊢
    rcases hc' with h | h
    · exact .inl (.inr h)
    · exact .inr h

variable {N i : Nat} {l ex : Bool} {CP rest : List Frame} {op : String} {cs : List Nat}
  (hCP : ∀ f ∈ CP, ∃ cs', f = .cells cs')
  (hsafe : ∀ c ∈ framesCells CP ++ cs, CellSafe p σ c ∧ N ≤ c)
include hCP hsafe

omit hCP in
theorem inert_below {env : Env} {w : Nat} (hb : Below N env w) :
    ∀ c ∈ framesCells CP ++ cs, CellSafe p σ c ∧ w ≤ c ∧ c ∉ cellsOf env :=
  fun c hc => ⟨(hsafe c hc).1, Nat.le_trans hb.2 (hsafe c hc).2,
    fun h => by have := hb.1 c h; have := (hsafe c hc).2; omega⟩

/-- A resume's bridge: what reached the `with` body's end below the resumed frames passes the
`resumeRet` and the clause's inert scope ends. -/
theorem bridge_kty {Γ : Ctx} {env : Env} {T : Ty} {os : List Node} {ab : Bool} {w n : Nat}
    (hex : ExOK σ i ex) (hsa : SuspAt σ.insts i op) (hb : Below N env w)
    (h : KTy p C σ Γ env T os ab w n (.withBody i :: rest)) :
    KTy p C σ Γ env T os ab w n
      ([.withBody i] ++ (.resumeRet i l false :: CP ++ [.clause i op cs ex]) ++ rest) := by
  have hX : FreshWB σ (.resumeRet i l false :: CP ++ [.clause i op cs ex]) :=
    freshWB_of fun f hf j he => by
      subst he
      simp only [List.mem_cons, List.mem_append, reduceCtorEq, false_or, or_false,
        List.not_mem_nil] at hf
      obtain ⟨_, h⟩ := hCP _ hf; cases h
  rw [KTy] at h
  obtain ⟨hbody, x, env0, Γ0, rfl, hwn, hΓ, hk⟩ := h
  have he : [Frame.withBody i] ++ (.resumeRet i l false :: CP ++ [.clause i op cs ex]) ++ rest =
      .withBody i :: .resumeRet i l false :: (CP ++ .clause i op cs ex :: rest) := by simp
  rw [he, KTy]
  refine ⟨by simpa using inBodyH_push hX hbody, x, env0, Γ0, rfl, hwn, hΓ, ?_⟩
  rw [KTy]
  have hT : (if T = .never then Ty.never else if false = true then Ty.unit else T) = T := by
    split <;> simp_all
  rw [hT]
  simp only [Bool.false_eq_true, ite_false]
  exact kty_inert hex hsa hCP (inert_below hsafe (hb.cap)) hk

omit hsafe in
theorem freshWB_bridge (cn : Bool) :
    FreshWB σ (.resumeRet i l cn :: CP ++ [.clause i op cs ex]) :=
  freshWB_of fun f hf j he => by
    subst he
    simp only [List.mem_cons, List.mem_append, reduceCtorEq, false_or, or_false,
      List.not_mem_nil] at hf
    obtain ⟨_, h⟩ := hCP _ hf; cases h

omit hCP hsafe in
theorem bridge_eq (cn : Bool) :
    [Frame.withBody i] ++ (.resumeRet i l cn :: CP ++ [.clause i op cs ex]) ++ rest =
      .withBody i :: .resumeRet i l cn :: (CP ++ .clause i op cs ex :: rest) := by simp

/-- The same for an unwind. -/
theorem bridge_uty {t : Nat} {Γ : Ctx} {env : Env} {w n : Nat} (hex : ExOK σ i ex)
    (hsa : SuspAt σ.insts i op)
    (hb : Below N env w)
    (h : UTy p C σ t Γ env w n (.withBody i :: rest)) :
    UTy p C σ t Γ env w n
      ([.withBody i] ++ (.resumeRet i l false :: CP ++ [.clause i op cs ex]) ++ rest) := by
  rw [UTy] at h
  obtain ⟨hinst, hbody, x, e, env0, Γ0, rfl, rfl, hwn, hso, hne, heq⟩ := h
  rw [bridge_eq false, UTy]
  refine ⟨hinst, by simpa using inBodyH_push (freshWB_bridge hCP false) hbody, x, e, env0, Γ0,
    rfl, rfl, hwn, hso, fun hti => ?_, fun hti => ?_⟩
  · rw [UTy]; exact uty_inert hex hsa hCP (inert_below hsafe hb.cap) (hne hti)
  · refine withInst_mono (InstsLe.refl σ) (fun _ ce ⟨Γk, hle, hk, hesc⟩ =>
      ⟨Γk, hle, ?_, fun t' ht' => ?_⟩) (heq hti)
    · rw [KTy]
      have hT : (if ce.wty = .never then Ty.never else if false = true then Ty.unit else ce.wty) =
          ce.wty := by split <;> simp_all
      rw [hT]
      exact kty_inert hex hsa hCP (inert_below hsafe hb.cap) hk
    · rw [UTy]; exact uty_inert hex hsa hCP (inert_below hsafe hb.cap) (hesc t' ht')

/-- A cancel's bridge: the unwind of the cancelled frames arrives at the `with`, which takes `()`
(the `with`'s type is `()`), and that value passes the inert scope ends. -/
theorem bridge_cancel {Γ : Ctx} {env : Env} {w n : Nat} (hex : ExOK σ i ex)
    (hsa : SuspAt σ.insts i op) (hb : Below N env w)
    (hwty : WithInst p C σ i fun _ ce => ce.wty = .unit)
    (h : UTy p C σ i Γ env w n (.withBody i :: rest)) :
    UTy p C σ i Γ env w n
      ([.withBody i] ++ (.resumeRet i l true :: CP ++ [.clause i op cs ex]) ++ rest) := by
  rw [UTy] at h
  obtain ⟨hinst, hbody, x, e, env0, Γ0, rfl, rfl, hwn, hso, -, heq⟩ := h
  rw [bridge_eq true, UTy]
  refine ⟨hinst, by simpa using inBodyH_push (freshWB_bridge hCP true) hbody, x, e, env0, Γ0,
    rfl, rfl, hwn, hso, fun hti => absurd rfl hti, fun _ => ?_⟩
  refine withInst_mono (InstsLe.refl σ) (fun _ ce ⟨⟨Γk, hle, hk, hesc⟩, hu⟩ =>
    ⟨Γk, hle, ?_, fun t' ht' => ?_⟩) (withInst_and (heq rfl) hwty)
  · rw [KTy]
    have hT : (if ce.wty = .never then Ty.never else if true = true then Ty.unit else ce.wty) =
        ce.wty := by rw [hu]; simp
    rw [hT]
    exact kty_inert hex hsa hCP (inert_below hsafe hb.cap) hk
  · rw [UTy]; exact uty_inert hex hsa hCP (inert_below hsafe hb.cap) (hesc t' ht')

end

/-! ## Machine steps -/

/-- Taking the continuation a live cell holds empties the cell. -/
theorem wp_takeCont {s : State} {Q : Nat → State → Prop} {env : Env} {x : String} {b c : Nat}
    {cell : Cell} (hl : lookup env x = some (.cell b)) (hc : s.cells[b]? = some cell)
    (hlive : cell.live = true) (hv : cell.val = some (.cont c))
    (h : Q c { s with cells := upd s.cells b fun y => { y with val := none } }) :
    WP (takeCont env x) s Q := by
  unfold takeCont
  rw [wp_bind]
  exact wp_takeVar hl hc hlive hv (fun _ _ _ he => by cases he) (fun _ _ he => by cases he)
    (fun _ he => by cases he) (fun _ => h)
    (fun _ hc' _ _ => absurd rfl (hc' c)) (fun _ _ he => by cases he) (fun _ _ he => by cases he)

end KW.Soundness
