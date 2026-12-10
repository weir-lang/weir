/-
W₂ code with no code of type `!` in it (`W3.noDiv`) is typed by `check₂` at a type other than
`!` (`chk_live`), in a context none of whose locals has type `!`; and what a tail's abort points
ask of a context (`TailArr`) holds of every context above it (`TailArr.gle`).
-/
module

public import KW.Refine.SimDefs
public import KW.Refine.SimTailDefs
public import KW.Refine.W2Tys
public import KW.Refine.SimCallSpecs
public import KW.Refine.SimSeqComp

@[expose] public section

namespace KW.Refine
open KW.W2

/-- A context entry's type, if it has one, is not `!`. -/
def entLive : Entry → Bool
  | .loc t _ | .held t => decide (t ≠ .never)
  | .ref r => decide (r.ty ≠ .never)
  | _ => true

/-- No local of the context has type `!`. -/
def ctxLive (Γ : Ctx) : Bool := Γ.all fun e => entLive e.2

theorem ctxLive_cons {x : String} {e : Entry} {Γ : Ctx} :
    ctxLive ((x, e) :: Γ) = (entLive e && ctxLive Γ) := by
  simp [ctxLive]

theorem ctxLive_find_loc : ∀ {Γ : Ctx} {x : String} {t : Ty} {o : Bool}, ctxLive Γ = true →
    Γ.find x = some (.loc t o) → t ≠ .never
  | [], _, _, _, _, h => by simp [Ctx.find] at h
  | (y, e) :: Γ, x, t, o, hok, h => by
    rw [ctxLive_cons, Bool.and_eq_true] at hok
    simp only [Ctx.find] at h
    split at h
    · cases h; simpa [entLive] using hok.1
    · exact ctxLive_find_loc hok.2 h

theorem ctxLive_find_held : ∀ {Γ : Ctx} {x : String} {t : Ty}, ctxLive Γ = true →
    Γ.find x = some (.held t) → t ≠ .never
  | [], _, _, _, h => by simp [Ctx.find] at h
  | (y, e) :: Γ, x, t, hok, h => by
    rw [ctxLive_cons, Bool.and_eq_true] at hok
    simp only [Ctx.find] at h
    split at h
    · cases h; simpa [entLive] using hok.1
    · exact ctxLive_find_held hok.2 h

theorem ctxLive_find_ref : ∀ {Γ : Ctx} {x : String} {r : RefE}, ctxLive Γ = true →
    Γ.find x = some (.ref r) → r.ty ≠ .never
  | [], _, _, _, h => by simp [Ctx.find] at h
  | (y, e) :: Γ, x, r, hok, h => by
    rw [ctxLive_cons, Bool.and_eq_true] at hok
    simp only [Ctx.find] at h
    split at h
    · cases h; simpa [entLive] using hok.1
    · exact ctxLive_find_ref hok.2 h

theorem ctxLive_gle : ∀ {Δ Γ : Ctx}, Soundness.Ctx.GLe p Δ Γ → ctxLive Γ = true → ctxLive Δ = true
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => absurd h id
  | _ :: _, [], h, _ => absurd h id
  | (x, a) :: Δ, (y, b) :: Γ, ⟨_, hab, hr⟩, hok => by
    rw [ctxLive_cons, Bool.and_eq_true] at hok ⊢
    refine ⟨?_, ctxLive_gle hr hok.2⟩
    have h1 := hok.1
    cases a <;> cases b <;> simp only [Soundness.Entry.GLe] at hab <;>
      first | rfl | (simp only [entLive] at h1 ⊢; first | (rw [hab.1]; exact h1) | (rw [hab]; exact h1))

theorem ctxLive_hold (H : List String) : ∀ {Γ : Ctx}, ctxLive Γ = true → ctxLive (Γ.hold H) = true
  | [], _ => rfl
  | (y, e) :: Γ, hok => by
    rw [ctxLive_cons, Bool.and_eq_true] at hok
    have ih := ctxLive_hold H hok.2
    simp only [Ctx.hold, List.map_cons] at ih ⊢
    rw [ctxLive_cons, ih, Bool.and_true]
    split
    · cases e with
      | loc t o => cases o <;> simpa [Entry.hold, entLive] using hok.1
      | ref r => simpa [Entry.hold, entLive] using hok.1
      | _ => exact hok.1
    · exact hok.1

theorem ne_never_of_tyW2 {t : Ty} (h : tyW2 t = true) : t ≠ .never := by
  rintro rfl; simp [tyW2] at h

theorem ctxLive_pushBinds : ∀ (bs : List (String × Ty)) {Γ : Ctx}, ctxLive Γ = true →
    (∀ b ∈ bs, tyW2 b.2 = true) → ctxLive (W2.pushBinds bs Γ) = true
  | [], _, h, _ => h
  | b :: bs, Γ, h, hb => by
    have h' : ctxLive ((b.1, Entry.loc b.2 true) :: Γ) = true := by
      rw [ctxLive_cons]
      simp [entLive, ne_never_of_tyW2 (hb b (by simp)), h]
    exact ctxLive_pushBinds bs h' fun x hx => hb x (by simp [hx])

/-- The contexts the simulation relates to weir's have no local of type `!`. -/
theorem ctxLive_of_corr {p : Program} {s : Check.St} {f : Check.Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Check.Binding)} {Γ : Ctx} {mk : List Bool}
    (h : Corr p s f G cm bs Γ mk) : ctxLive Γ = true := by
  have hl : ∀ {id t}, LocOK s id t → t ≠ .never := fun ⟨_, _, _, _, ht⟩ => by
    rcases ht with ht | ⟨T, kd, rfl, -⟩
    · exact ne_never_of_tyW2 ht
    · exact nofun
  unfold Corr at h
  generalize nuOf bs Γ = ν at h
  induction h with
  | nil => rfl
  | loc h1 _ _ _ _ _ ih | masked h1 _ _ ih | held h1 _ _ _ ih =>
    rw [ctxLive_cons, ih]; simp [entLive, hl h1]
  | cap _ _ _ _ ih | inst _ _ _ _ _ _ _ ih | self _ _ _ ih | selfS _ _ _ _ ih =>
    rw [ctxLive_cons, ih]; rfl
  | @ref _ _ _ r _ _ _ _ h1 _ _ _ _ ih =>
    have hr := h1.isRef.1
    have hn : r.ty ≠ .never := fun he => by rw [he] at hr; simp [W2.isRefTy] at hr
    rw [ctxLive_cons, ih]; simp [entLive, hn]

theorem joinOut_live {p : Program} {o o' j : Out} (h : W2.joinOut p o o' = some j)
    (ho : o.ty ≠ .never) (ho' : o'.ty ≠ .never) : j.ty ≠ .never := by
  unfold W2.joinOut at h
  dsimp only at h
  simp only [ho, ho', ↓reduceIte] at h
  split at h
  · contradiction
  · obtain ⟨J, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ho

theorem joinArms_live {p : Program} : ∀ (os : List Out) {o j : Out}, o.ty ≠ .never →
    (∀ x ∈ os, x.ty ≠ .never) → W2.joinArms p o os = some j → j.ty ≠ .never
  | [], _, _, ho, _, h => by
    simp only [W2.joinArms, Option.some.injEq] at h; subst h; exact ho
  | o' :: os, o, j, ho, hos, h => by
    simp only [W2.joinArms] at h
    obtain ⟨j1, hm, h⟩ := Option.bind_eq_some_iff.mp h
    exact joinArms_live os (joinOut_live hm ho (hos o' (by simp))) (fun x hx => hos x (by simp [hx])) h

theorem armOuts_ne_nil {p : Program} {C : Cert} {Γ : Ctx} {en : EnumDecl} {b : Expr}
    {bs : List Expr} : ∀ {pats : List Pat}, W2.armOuts p C Γ en pats (b :: bs) ≠ some []
  | [] => by simp [W2.armOuts]
  | _ :: _ => by
    simp only [W2.armOuts]
    repeat' split
    all_goals simp

section
set_option linter.unusedSectionVars false
variable {p : Program} {C : Cert} (hfr : FragW4R p)
include hfr

mutual
/-- W₂ code with no code of type `!` in it is not typed `!`. -/
theorem chk_live : ∀ (e : Expr) {Γ : Ctx} {o : Out}, ctxLive Γ = true → exprInW2 e = true →
    W3.noDiv e = true → chk p C Γ e = some o → o.ty ≠ .never
  | .unit _, Γ, _, _, _, _, h | .int .., Γ, _, _, _, _, h | .bool .., Γ, _, _, _, _, h
  | .str .., Γ, _, _, _, _, h | .coin _, Γ, _, _, _, _, h => by
    simp only [chk, Option.some.injEq] at h; subst h; simp
  | .read _ q, Γ, _, hok, hw, _, h => by
    cases q with
    | var x =>
      simp only [chk] at h
      split at h
      · split at h
        · cases h
        · cases h; exact ctxLive_find_loc hok ‹_›
      · split at h
        · cases h; exact ctxLive_find_held hok ‹_›
        · contradiction
      · split at h
        · cases h; exact ctxLive_find_ref hok ‹_›
        · contradiction
      · contradiction
    | _ => simp [exprInW2] at hw
  | .let_ _ x ann init body, Γ, _, hok, hw, hn, h => by
    simp only [exprInW2, Bool.and_eq_true] at hw
    simp only [W3.noDiv, Bool.and_eq_true] at hn
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oi hi
    have n1 := chk_live init hok hw.1.2 hn.1 hi
    have g1 := (Soundness.chk_gle' (p := p) (C := C) init hi).1
    simp only [n1, ↓reduceIte] at h
    split at h
    · contradiction
    split at h
    · rename_i hb
      split at h
      · cases h
        have hok' : ctxLive ((x, bindE oi.ty oi.os) :: oi.ctx) = true := by
          rw [ctxLive_cons, Bool.and_eq_true]
          refine ⟨?_, ctxLive_gle g1 hok⟩
          unfold bindE; split <;> simp [entLive, n1] <;> (cases h' : oi.ty <;> simp_all [shareTy])
        have := chk_live body hok' hw.2 hn.2 hb
        exact this
      · contradiction
    · contradiction
  | .seq _ a b, Γ, _, hok, hw, hn, h => by
    simp only [exprInW2, Bool.and_eq_true] at hw
    simp only [W3.noDiv, Bool.and_eq_true] at hn
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have n1 := chk_live a hok hw.1 hn.1 ha
    have g1 := (Soundness.chk_gle' (p := p) (C := C) a ha).1
    simp only [n1, ↓reduceIte] at h
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i ob hb
      cases h
      have := chk_live b (ctxLive_gle g1 hok) hw.2 hn.2 hb
      exact this
  | .if_ _ c t e, Γ, _, hok, hw, hn, h => by
    simp only [exprInW2, Bool.and_eq_true] at hw
    simp only [W3.noDiv, Bool.and_eq_true] at hn
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oc hc
    have n1 := chk_live c hok hw.1.1 hn.1.1 hc
    have g1 := (Soundness.chk_gle' (p := p) (C := C) c hc).1
    simp only [n1, ↓reduceIte] at h
    split at h
    · contradiction
    split at h
    · rename_i ot oe hot hoe
      have n2 := chk_live e (ctxLive_gle g1 hok) hw.2 hn.2 hoe
      have n3 := chk_live t (ctxLive_gle g1 hok) hw.1.2 hn.1.2 hot
      simp only [n2, n3, ↓reduceIte] at h
      split at h
      · contradiction
      split at h
      · cases h; exact n3
      · contradiction
    · contradiction
  | .bin _ op a b, Γ, _, hok, hw, hn, h => by
    simp only [exprInW2, Bool.and_eq_true] at hw
    simp only [W3.noDiv, Bool.and_eq_true] at hn
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have n1 := chk_live a hok hw.1 hn.1 ha
    have g1 := (Soundness.chk_gle' (p := p) (C := C) a ha).1
    simp only [n1, ↓reduceIte] at h
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i ob hb
    have n2 := chk_live b (ctxLive_gle g1 hok) hw.2 hn.2 hb
    simp only [n2, ↓reduceIte] at h
    split at h
    · contradiction
    · cases h; cases op <;> simp [binTy]
  | .structLit .., Γ, _, _, _, _, h => by
    simp only [chk] at h
    split at h
    · cases h; simp
    · contradiction
  | .destroy _ x, Γ, _, _, _, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      · split at h <;> try contradiction
        cases h; simp
    · cases h; simp
    · contradiction
  | .discard _ x, Γ, _, _, _, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h; simp
      · contradiction
    · contradiction
  | .forget _ x, Γ, _, _, _, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h; simp
      · contradiction
    · cases h; simp
    · cases h; simp
    · cases h; simp
    · contradiction
  | .event _ a, Γ, _, hok, hw, hn, h => by
    simp only [exprInW2] at hw
    simp only [W3.noDiv] at hn
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have n1 := chk_live a hok hw hn ha
    simp only [n1, ↓reduceIte] at h
    split at h
    · contradiction
    · cases h; simp
  | .variant _ v bare args, Γ, _, hok, hw, hn, h => by
    simp only [exprInW2] at hw
    simp only [W3.noDiv] at hn
    simp only [chk] at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i hr
    have hd := chkArgs_live args hok hw hn hr
    cases h; simp only at hd; simp [hd]
  | .match_ _ none x pats bodies, Γ, _, hok, hw, hn, h => by
    simp only [exprInW2, Bool.and_eq_true] at hw
    simp only [W3.noDiv, Bool.and_eq_true] at hn
    simp only [chk] at h
    split at h
    · contradiction
    rename_i ox hx
    have g1 := (Soundness.chk_gle' (p := p) (C := C) x hx).1
    have n1 := chk_live x hok hw.1.2 hn.1.2 hx
    simp only [n1, ↓reduceIte] at h
    split at h
    · split at h
      · contradiction
      rename_i en hen
      split at h
      · contradiction
      generalize hos : W2.armOuts p C ox.ctx en pats bodies = oo at h
      rcases oo with _ | ⟨_ | ⟨o, os'⟩⟩
      · cases h
      · cases bodies with
        | nil => simp at hn
        | cons b bs => exact absurd hos armOuts_ne_nil
      · cases hjA : W2.joinArms p o os' with
        | none => simp only [hjA] at h; cases h
        | some j =>
          simp only [hjA] at h
          cases h
          have hm : en ∈ p.enums := by
            unfold Check.enumDecl at hen; exact List.mem_of_find?_eq_some hen
          have hpay : ∀ v ∈ en.variants, ∀ t ∈ v.payload, payloadW2 t = true :=
            (fragR_enum hfr en hm).2
          have hA := armOuts_live bodies pats hpay (ctxLive_gle g1 hok) hw.2 hn.2 hos
          have := joinArms_live os' (hA o (by simp)) (fun y hy => hA y (by simp [hy])) hjA
          exact this
    · contradiction
  | .onAbort _ x g, Γ, _, hok, hw, hn, h => by
    simp only [exprInW2, Bool.and_eq_true] at hw
    simp only [W3.noDiv, Bool.and_eq_true] at hn
    simp only [chk] at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i ox hx
      have n1 := chk_live x (ctxLive_hold _ hok) hw.1 hn.1 hx
      split at h
      · contradiction
      · cases h; exact n1
  | .call .., _, _, _, _, hn, _ | .perform .., _, _, _, _, hn, _ | .with_ .., _, _, _, _, hn, _
  | .abort .., _, _, _, _, hn, _ => by simp [W3.noDiv] at hn
  | .match_ _ (some _) .., _, _, _, hw, _, _ | .resume .., _, _, _, hw, _, _
  | .cancel .., _, _, _, hw, _, _ | .borrow .., _, _, _, hw, _, _ | .assign .., _, _, _, hw, _, _
  | .queue .., _, _, _, hw, _, _ | .push .., _, _, _, hw, _, _ | .pop .., _, _, _, hw, _, _
  | .borrowMut .., _, _, _, hw, _, _
  | .dropEmpty .., _, _, _, hw, _, _ => by simp [exprInW2] at hw

theorem chkArgs_live : ∀ (es : List Expr) {Γ : Ctx} {done ts : List Ty}
    {r : Ctx × List Arr × Bool × List Node}, ctxLive Γ = true → exprsInW2 es = true →
    W3.noDivs es = true → chkArgs p C Γ done ts es = some r → r.2.2.1 = false
  | [], Γ, _, ts, _, _, _, _, h => by
    cases ts with
    | nil => simp only [chkArgs, Option.some.injEq] at h; subst h; rfl
    | cons => simp [chkArgs] at h
  | e :: es, Γ, _, ts, _, hok, hw, hn, h => by
    simp only [exprsInW2, Bool.and_eq_true] at hw
    simp only [W3.noDivs, Bool.and_eq_true] at hn
    cases ts with
    | nil => simp [chkArgs] at h
    | cons t ts =>
      simp only [chkArgs] at h
      split at h
      · contradiction
      rename_i o ho
      have n1 := chk_live e hok hw.1 hn.1 ho
      have g1 := (Soundness.chk_gle' (p := p) (C := C) e ho).1
      split at h
      · contradiction
      split at h
      · contradiction
      rename_i hte
      have hte' : o.ty = t := by simpa using hte
      split at h
      · split at h
        · rename_i hr
          split at h
          · cases h
            have hok' : ctxLive (("", Entry.ref ⟨t, o.os, false, true⟩) :: o.ctx) = true := by
              rw [ctxLive_cons, Bool.and_eq_true]
              refine ⟨?_, ctxLive_gle g1 hok⟩
              simp [entLive, ← hte', n1]
            have := chkArgs_live es hok' hw.2 hn.2 hr
            exact this
          · contradiction
        · contradiction
      · split at h
        · contradiction
        · rename_i hr
          cases h
          have := chkArgs_live es (ctxLive_gle g1 hok) hw.2 hn.2 hr
          exact this

theorem armOuts_live : ∀ (bodies : List Expr) (pats : List Pat) {Γ : Ctx} {en : EnumDecl}
    {os : List Out}, (∀ v ∈ en.variants, ∀ t ∈ v.payload, payloadW2 t = true) →
    ctxLive Γ = true → exprsInW2 bodies = true → W3.noDivs bodies = true →
    W2.armOuts p C Γ en pats bodies = some os → ∀ o ∈ os, o.ty ≠ .never
  | [], pats, _, _, _, _, _, _, _, h => by
    cases pats with
    | nil => simp only [W2.armOuts, Option.some.injEq] at h; subst h; intro o ho; simp at ho
    | cons => simp [W2.armOuts] at h
  | body :: bodies, pats, Γ, en, os, hpay, hok, hw, hn, h => by
    simp only [exprsInW2, Bool.and_eq_true] at hw
    simp only [W3.noDivs, Bool.and_eq_true] at hn
    cases pats with
    | nil => simp [W2.armOuts] at h
    | cons pat pats =>
      simp only [W2.armOuts] at h
      split at h
      · contradiction
      rename_i bs hbs
      split at h
      · contradiction
      rename_i ob hob
      split at h
      · contradiction
      split at h
      · contradiction
      split at h
      · contradiction
      rename_i os' hos'
      cases h
      have hb := chk_live body (ctxLive_pushBinds bs hok (armBinds_tyW2 hpay hbs)) hw.1 hn.1 hob
      have hr' := armOuts_live bodies pats hpay hok hw.2 hn.2 hos'
      intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · exact hb
      · exact hr' o ho
end

/-- An S3 tail's non-tail part with no code of type `!` in it is not typed `!` (a deref read is
typed what it reads, which is no `!`). -/
theorem chk_live_nt {e : Expr} {Γ : Ctx} {o : Out} (hok : ctxLive Γ = true)
    (hw : tailNT e = true) (hn : W3.noDiv e = true) (h : chk p C Γ e = some o) :
    o.ty ≠ .never := by
  rcases Bool.or_eq_true_iff.mp hw with hw | hw
  · exact chk_live hfr e hok hw hn h
  · obtain ⟨l, q, rfl, -⟩ := derefRead_inv hw
    obtain ⟨u, os, -, hc, rfl⟩ := chk_deref h
    intro hu
    dsimp only at hu
    subst hu
    simp [copyTy, isRefTy] at hc

end

/-- A capability of `Γ` is one of a context below it (a W₂ head's outcome). -/
theorem TailArr.gle {s : Check.St} {Δ Γ : W2.Ctx} {e : Check.Eff} {arr : List W2.Arr}
    (hg : Soundness.Ctx.GLe p Δ Γ) (h : TailArr s Δ e arr) : TailArr s Γ e arr := by
  intro r hr
  obtain ⟨hs, ci, hci, hc⟩ := h r hr
  exact ⟨hs, ci, hci, fun sg hsg => hc sg (capSig_gle_rev hg hsg)⟩

/-- The ownership `Γ` gives the first local named `x` is what `Corr` relates to weir's flow. -/
theorem corr_own_find {p : Program} {s : Check.St} {f : Check.Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Check.Binding)} {Γ : Ctx} {mk : List Bool} {x : String} {id : Nat}
    {t : Ty} {o : Bool} (h : Corr p s f G cm bs Γ mk) (hx : x ≠ "self")
    (hb : (bs.find? (·.1 == x)).map (·.2) = some (.loc id))
    (hf : W2.Ctx.find Γ x = some (.loc t o)) (hm : maskOf Γ mk x = false) :
    OwnRel p t o (f.get id) := by
  unfold Corr at h
  generalize nuOf bs Γ = ν at h
  induction h with
  | nil => simp at hb
  | @loc _ y id' t' o' _ _ _ _ _ ho _ _ _ ih =>
    by_cases hy : (y == x) = true
    · simp only [List.find?_cons, hy, Option.map_some, Option.some.injEq,
        Check.Binding.loc.injEq] at hb
      simp only [W2.Ctx.find, hy, ↓reduceIte, Option.some.injEq, Entry.loc.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      subst hb; exact ho
    · simp only [List.find?_cons, Bool.not_eq_true] at hy hb; rw [hy] at hb
      simp only [W2.Ctx.find, hy] at hf
      simp only [maskOf, hy] at hm
      exact ih hb (by simpa using hf) (by simpa using hm)
  | @masked _ y _ _ _ _ _ _ _ _ ih =>
    by_cases hy : (y == x) = true
    · simp [maskOf, hy] at hm
    · simp only [List.find?_cons, Bool.not_eq_true] at hy hb; rw [hy] at hb
      simp only [W2.Ctx.find, hy] at hf
      simp only [maskOf, hy] at hm
      exact ih hb (by simpa using hf) (by simpa using hm)
  | @held _ y _ _ _ _ _ _ _ _ _ ih | @ref _ y _ _ _ _ _ _ _ _ _ _ _ ih =>
    by_cases hy : (y == x) = true
    · simp [W2.Ctx.find, hy] at hf
    · simp only [List.find?_cons, Bool.not_eq_true] at hy hb; rw [hy] at hb
      simp only [W2.Ctx.find, hy] at hf
      simp only [maskOf, hy] at hm
      exact ih hb (by simpa using hf) (by simpa using hm)
  | @cap _ _ y _ _ _ _ _ _ _ _ _ ih | @inst _ _ y _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    by_cases hy : (y == x) = true
    · simp [hy] at hb
    · simp only [List.find?_cons, Bool.not_eq_true] at hy hb; rw [hy] at hb
      simp only [W2.Ctx.find, hy] at hf
      simp only [maskOf, hy] at hm
      exact ih hb (by simpa using hf) (by simpa using hm)
  | self _ _ _ ih | selfS _ _ _ _ ih =>
    have hy : ("self" == x) = false := by simp; exact fun h => hx h.symm
    simp only [W2.Ctx.find, hy] at hf
    simp only [maskOf, hy] at hm
    exact ih hb (by simpa using hf) (by simpa using hm)

/-- Weir binds a local id under one name only. -/
theorem find_loc_inj : ∀ {bs : List (String × Check.Binding)} {x y : String} {id : Nat},
    (locIds bs).Nodup → (bs.find? (·.1 == x)).map (·.2) = some (.loc id) →
    (bs.find? (·.1 == y)).map (·.2) = some (.loc id) → x = y
  | [], _, _, _, _, hx, _ => by simp at hx
  | (z, b) :: bs, x, y, id, hn, hx, hy => by
    have hn' : (locIds bs).Nodup := by
      cases b with
      | loc i => exact (List.nodup_cons.mp hn).2
      | cap _ => exact hn
    by_cases hzx : (z == x) = true <;> by_cases hzy : (z == y) = true
    · simp only [beq_iff_eq] at hzx hzy; exact hzx.symm.trans hzy
    · simp only [List.find?_cons, hzx, Option.map_some, Option.some.injEq] at hx
      subst hx
      simp only [List.find?_cons, Bool.not_eq_true] at hzy hy; rw [hzy] at hy
      exact absurd (find_loc_mem hy) (List.nodup_cons.mp hn).1
    · simp only [List.find?_cons, hzy, Option.map_some, Option.some.injEq] at hy
      subst hy
      simp only [List.find?_cons, Bool.not_eq_true] at hzx hx; rw [hzx] at hx
      exact absurd (find_loc_mem hx) (List.nodup_cons.mp hn).1
    · simp only [List.find?_cons, Bool.not_eq_true] at hzx hzy hx hy
      rw [hzx] at hx; rw [hzy] at hy
      exact find_loc_inj hn' hx hy

theorem find_loc_gle_rev : ∀ {Δ Γ : Ctx} {x : String} {t : Ty} {o : Bool},
    Soundness.Ctx.GLe p Δ Γ → W2.Ctx.find Γ x = some (.loc t o) → ∃ o', W2.Ctx.find Δ x = some (.loc t o')
  | [], [], _, _, _, _, h => by simp [W2.Ctx.find] at h
  | (y, a) :: Δ, (z, b) :: Γ, x, t, o, ⟨hyz, hab, hr⟩, h => by
    subst hyz
    simp only [W2.Ctx.find] at h ⊢
    split at h
    · cases h
      cases a with
      | loc u o' => obtain ⟨rfl, -⟩ := hab; exact ⟨o', by simp_all⟩
      | _ => simp only [Soundness.Entry.GLe] at hab
    · obtain ⟨o', h'⟩ := find_loc_gle_rev hr h
      exact ⟨o', by simp_all⟩
  | [], _ :: _, _, _, _, h, _ | _ :: _, [], _, _, _, h, _ => absurd h id

/-- W₂ code that does not name `k` leaves the clause's continuation owned: weir keeps the
local (`Keep`), and `Corr` after the code reads its ownership back. -/
theorem cont_kept {p : Program} {C : W2.Cert} {s s' : Check.St} {Γ Δ : Ctx} {cm cm' : Int}
    {mk : List Bool} {G : Nat → Prop} {N : List String} {k : String} {T : Ty} {kd : Kind}
    (hi : Inv p C s Γ cm mk) (hk : W2.Ctx.find Γ k = some (.loc (.cont T kd) true))
    (hmask : maskOf Γ mk k = false) (hkN : k ∉ N) (hkeep : Keep N s s')
    (hcorr : Corr p s' s'.flow G cm' (binds s.ctx) Δ mk) (hg : Soundness.Ctx.GLe p Δ Γ) :
    W2.Ctx.find Δ k = some (.loc (.cont T kd) true) := by
  obtain ⟨id, hb⟩ := call_corr_find_loc hi.corr (Or.inl ⟨_, _, hk⟩)
  have hks : k ≠ "self" := by
    intro he
    cases hf : (binds s.ctx).find? (·.1 == k) with
    | none => rw [hf] at hb; cases hb
    | some b =>
      have hbe := List.find?_some hf
      simp only [beq_iff_eq] at hbe
      exact hi.noself b (List.mem_of_find?_eq_some hf) (hbe.trans he)
  have hmd : W2.md p (.cont T kd) = true := by simp [W2.md]
  have h0 := (corr_own_find hi.corr hks hb hk hmask).2 hmd rfl
  have hun : Unnamed s N id := fun x hx hx' => hkN (by rw [find_loc_inj hi.nodup hb hx']; exact hx)
  have h1 := hkeep.flow id (find_loc_mem hb) hun h0
  obtain ⟨o', ho'⟩ := find_loc_gle_rev hg hk
  have hm' : maskOf Δ mk k = false := by rw [seq_maskOf_gle mk k hg]; exact hmask
  have := (corr_own_find hcorr hks hb ho' hm').1 h1
  rw [ho', this]

end KW.Refine
