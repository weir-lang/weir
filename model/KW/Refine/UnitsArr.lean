/-
W₂ facts the function units need of `chk` alone: an abort point that does not end at a clause's own
`with` (`self`) goes through a capability of the context whose signature has an aborting op, and
carries no value (`fnArrOk`). Through a `with`, its handler's escaping capabilities are those its
certificate pair lists, each with a cause that holds at its signature, so aborting too
(`unit_escAb`, from `CertOK`).
-/
module

public import KW.Refine.SimDefs
public import KW.Soundness.Static
public import KW.Refine.SimWithSiteW2

@[expose] public section

namespace KW.Refine
open KW.W2

/-- An abort point of `chk` in `Γ`: to a clause's own `with`, or through a capability (or W₄
instance) of `Γ`, by some ops it serves at an aborting kind. -/
def ArrCap (Γ : Ctx) (r : Arr) : Prop :=
  (r.cap = "self" ∧ r.ops = []) ∨ (r.val = .never ∧ ∃ s, (Γ.find r.cap = some (.cap s) ∨
    ∃ i, Γ.find r.cap = some (.inst i) ∧ i.sig = s) ∧ r.ops ≠ [] ∧
    ∀ op ∈ r.ops, (s.kinds.lookup op).any kindAb = true)

/-- The certificate's escaping ops of `hn` under `sigs` are served at aborting kinds. -/
def EscAb (C : Cert) (hn : String) (sigs : List Sig) : Prop :=
  ∀ ce, findCert C hn sigs = some ce → ∀ j op', ((∃ o, (o, j, op') ∈ ce.escs) ∨ (j, op') ∈ ce.finEscs) →
    ∀ sg, sigs[j]? = some sg → (sg.kinds.lookup op').any kindAb = true

/-- A signature that serves an op at an aborting kind can abort. -/
theorem unit_ab_of_lookup {s : Sig} {op : String} (h : (s.kinds.lookup op).any kindAb = true) :
    s.ab = true := by
  cases hk : s.kinds.lookup op with
  | none => simp [hk] at h
  | some ks =>
    simp only [hk, Option.any_some] at h
    exact List.any_eq_true.mpr ⟨(op, ks), lookup_mem hk, h⟩

theorem unit_mem_escOps {escs : List (String × Nat × String)} {ops : List String} {j : Nat}
    {op' : String} (h : op' ∈ escOps escs ops j) : ∃ o, (o, j, op') ∈ escs := by
  simp only [escOps, List.mem_filterMap] at h
  obtain ⟨⟨o, k, o'⟩, hm, he⟩ := h
  by_cases hk : (k == j && ops.contains o) = true
  · simp only [hk, ite_true, Option.some.injEq] at he
    subst he
    have : k = j := by simp only [Bool.and_eq_true, beq_iff_eq] at hk; exact hk.1
    subst this
    exact ⟨o, hm⟩
  · rw [ite_eq_right hk] at he
    cases he

theorem unit_mem_finOps {fs : List (Nat × String)} {j : Nat} {op' : String}
    (h : op' ∈ finOps fs j) : (j, op') ∈ fs := by
  simp only [finOps, List.mem_filterMap] at h
  obtain ⟨⟨k, o'⟩, hm, he⟩ := h
  by_cases hk : (k == j) = true
  · simp only [hk, ite_true, Option.some.injEq] at he
    subst he
    have : k = j := by simpa using hk
    subst this
    exact hm
  · simp [hk] at he

theorem unit_abOps_lookup {s b : Sig} {op : String} (h : op ∈ s.abOps b) :
    (s.kinds.lookup op).any kindAb = true := by
  unfold Sig.abOps at h
  obtain ⟨⟨o, kb⟩, hm, rfl⟩ := List.mem_map.mp h
  simp only [List.mem_filter, Bool.and_eq_true] at hm
  exact hm.2.2

theorem unit_abOps_ne {s b : Sig} (h : s.abOn b = true) : s.abOps b ≠ [] := by
  unfold Sig.abOn at h
  unfold Sig.abOps
  obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
  intro he
  have : x ∈ b.kinds.filter fun (op, kb) => kindAb kb && (s.kinds.lookup op).any kindAb :=
    List.mem_filter.mpr ⟨hx, hp⟩
  rw [List.map_eq_nil_iff.mp he] at this
  cases this

theorem unit_gle_find_inst : ∀ {Γ Δ : Ctx} {n : String} {i : InstE}, Soundness.Ctx.GLe p Γ Δ →
    Γ.find n = some (.inst i) → Δ.find n = some (.inst i)
  | [], [], _, _, _, h => h
  | (x, a) :: Γ, (y, b) :: Δ, n, i, ⟨hxy, hab, hg⟩, h => by
    subst hxy
    simp only [Ctx.find] at h ⊢
    split at h
    · cases h
      cases b <;> simp only [Soundness.Entry.GLe] at hab
      subst hab; simp_all
    · simp_all [unit_gle_find_inst hg h]
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => absurd h id

theorem unit_find_hold_inst {H : List String} : ∀ {Γ : Ctx} {n : String} {i : InstE},
    (Γ.hold H).find n = some (.inst i) → Γ.find n = some (.inst i)
  | [], _, _, h => h
  | (y, e) :: Γ, n, i, h => by
    have h' : Ctx.find ((y, if H.contains y then e.hold else e) :: Ctx.hold Γ H) n =
        some (.inst i) := h
    simp only [Ctx.find] at h' ⊢
    split at h'
    · rename_i hy
      simp only [hy, ite_true, Option.some.injEq] at h' ⊢
      split at h'
      · cases e with
        | loc t o => cases o <;> simp [Entry.hold] at h'
        | ref r => simp [Entry.hold] at h'
        | _ => simp only [Entry.hold] at h'; first | exact h' | cases h'
      · exact h'
    · rename_i hy
      simp only [hy, Bool.false_eq_true, ite_false]
      exact unit_find_hold_inst h'

theorem ArrCap.gle {Γ Γ' : Ctx} {r : Arr} (h : ArrCap Γ' r) (g : Soundness.Ctx.GLe p Γ' Γ) :
    ArrCap Γ r := by
  rcases h with h | ⟨h1, s, h2 | ⟨i, h2, hi⟩, h3⟩
  · exact .inl h
  · exact .inr ⟨h1, s, .inl (Soundness.Ctx.GLe.find_cap g h2), h3⟩
  · exact .inr ⟨h1, s, .inr ⟨i, unit_gle_find_inst g h2, hi⟩, h3⟩

theorem ArrCap.cons {Γ : Ctx} {r : Arr} {y : String} {e : Entry} (h : ArrCap ((y, e) :: Γ) r)
    (hne : ((∀ s, e ≠ .cap s) ∧ ∀ i, e ≠ .inst i) ∨ y ≠ r.cap) : ArrCap Γ r := by
  rcases h with h | ⟨h1, s, h2, h3⟩
  · exact .inl h
  · refine .inr ⟨h1, s, ?_, h3⟩
    by_cases hy : y = r.cap
    · rcases hne with ⟨hc, hi⟩ | hne
      · rw [← hy] at h2
        simp only [Ctx.find, beq_self_eq_true, ite_true, Option.some.injEq] at h2
        rcases h2 with rfl | ⟨i, rfl, -⟩
        · exact absurd rfl (hc s)
        · exact absurd rfl (hi i)
      · exact absurd hy hne
    · have hy' : (y == r.cap) = false := by simpa using hy
      simpa only [Ctx.find, hy', Bool.false_eq_true, ite_false] using h2

theorem ArrCap.hold {Γ : Ctx} {H : List String} {r : Arr} (h : ArrCap (Γ.hold H) r) :
    ArrCap Γ r := by
  rcases h with h | ⟨h1, s, h2 | ⟨i, h2, hi⟩, h3⟩
  · exact .inl h
  · exact .inr ⟨h1, s, .inl (Soundness.Ctx.find_hold_cap h2), h3⟩
  · exact .inr ⟨h1, s, .inr ⟨i, unit_find_hold_inst h2, hi⟩, h3⟩

theorem arrCap_pushBinds (r : Arr) : ∀ (bs : List (String × Ty)) (Γ0 : Ctx),
    ArrCap (pushBinds bs Γ0) r → ArrCap Γ0 r
  | [], _, h => h
  | b :: bs, Γ0, h => by
    have h' : ArrCap (pushBinds bs ((b.1, Entry.loc b.2 true) :: Γ0)) r := h
    exact ArrCap.cons (arrCap_pushBinds r bs _ h')
      (Or.inl ⟨(fun s hs => by cases hs), (fun i hi => by cases hi)⟩)

theorem arrCap_pushRefs (r : Arr) (mt : Bool) (os : List Node) : ∀ (bs : List (String × Ty)) (Γ0 : Ctx),
    ArrCap (pushRefs mt os bs Γ0) r → ArrCap Γ0 r
  | [], _, h => h
  | b :: bs, Γ0, h => by
    have h' : ArrCap (pushRefs mt os bs ((b.1, Entry.ref ⟨.ref b.2, os, mt, false⟩) :: Γ0)) r := h
    exact ArrCap.cons (arrCap_pushRefs r mt os bs _ h')
      (Or.inl ⟨(fun s hs => by cases hs), (fun i hi => by cases hi)⟩)

/-- What `capSigs` reads at a capability argument: a capability's or an instance's signature. -/
theorem unit_capSigs_find : ∀ {Γ : Ctx} {caps : List String} {sigs : List Sig}, capSigs Γ caps = some sigs →
    ∀ {j : Nat} {c : String} {sg : Sig}, caps[j]? = some c → sigs[j]? = some sg →
      Γ.find c = some (.cap sg) ∨ ∃ i, Γ.find c = some (.inst i) ∧ i.sig = sg
  | _, [], sigs, h, j, c, sg, hc, _ => by simp at hc
  | Γ, x :: xs, sigs, h, j, c, sg, hc, hs => by
    simp only [capSigs] at h
    split at h
    · rename_i s ss hx hxs
      cases h
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc hs
        subst hc hs; exact .inl hx
      | succ j =>
        simp only [List.getElem?_cons_succ] at hc hs
        exact unit_capSigs_find hxs hc hs
    · rename_i i ss hx hxs
      cases h
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc hs
        subst hc hs; exact .inr ⟨i, hx, rfl⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hc hs
        exact unit_capSigs_find hxs hc hs
    · cases h

/-- An escaping abort point a `with` adds: through one of its capability arguments, by ops its
signature serves at aborting kinds. -/
theorem unit_escArrs {Γ : Ctx} {caps : List String} {sigs : List Sig} (hs : capSigs Γ caps = some sigs)
    {E : Nat → List String}
    (hjs : ∀ j, ∀ op ∈ E j, ∀ sg, sigs[j]? = some sg → (sg.kinds.lookup op).any kindAb = true)
    {L : Ctx} {r : Arr} (hr : r ∈ escArrs E caps L) : ArrCap Γ r := by
  obtain ⟨j, c, hc, hne, rfl⟩ := escArrs_mem hr
  have hlt : j < sigs.length := by
    rw [capSigs_length hs]; exact (List.getElem?_eq_some_iff.mp hc).1
  have hsg : sigs[j]? = some sigs[j] := List.getElem?_eq_getElem hlt
  exact .inr ⟨rfl, sigs[j], unit_capSigs_find hs hc hsg, hne, fun op hop => hjs j op hop _ hsg⟩

theorem unit_mem_of_lookup {α β} [BEq α] [LawfulBEq α] {a : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => nomatch h
  | (x, y) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hx; cases h; rw [eq_of_beq hx]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (unit_mem_of_lookup h)

section
variable {p : Program} {C : Cert}

theorem unit_finArrs {Γ : Ctx} {h : HandlerDecl} {caps : List String} :
    ∀ {rs rs' : List Arr}, finArrs p h caps rs = some rs' → (∀ r ∈ rs, ArrCap Γ r) →
      ∀ r ∈ rs', ArrCap Γ r
  | [], rs', hf, _ => by
    simp only [finArrs, Option.some.injEq] at hf; subst hf; intro r hr; cases hr
  | r :: rs, rs', hf, ha => by
    simp only [finArrs] at hf
    split at hf
    · rename_i L rs0 _ hrs
      cases hf
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha r (List.mem_cons_self ..)
      · exact unit_finArrs hrs (fun y hy => ha y (List.mem_cons_of_mem _ hy)) x hx
    · cases hf

theorem unit_find_modAt_hold {n : Nat} : ∀ {Γ : Ctx} {c : String} {e : Entry},
    (Γ.modAt n Entry.hold).find c = some e → (∀ t, e ≠ .held t) → Γ.find c = some e
  | [], _, _, h, _ => h
  | (y, e0) :: Γ, c, e, h, hn => by
    simp only [Ctx.modAt] at h
    by_cases hy : y = c
    · subst hy
      split at h <;> simp only [Ctx.find, beq_self_eq_true, ite_true, Option.some.injEq] at h ⊢
      · cases e0 with
        | loc t o => cases o
                     · simpa [Entry.hold] using h
                     · exact absurd h.symm (hn t)
        | _ => simpa [Entry.hold] using h
      · exact h
    · have hy' : (y == c) = false := by simpa using hy
      split at h <;> simp only [Ctx.find, hy', Bool.false_eq_true, ite_false] at h ⊢
      · exact h
      · exact unit_find_modAt_hold h hn

theorem ArrCap.modAt_hold {Γ : Ctx} {n : Nat} {r : Arr} (h : ArrCap (Γ.modAt n Entry.hold) r) :
    ArrCap Γ r := by
  rcases h with h | ⟨h1, s, h2 | ⟨i, h2, hi⟩, h3⟩
  · exact .inl h
  · exact .inr ⟨h1, s, .inl (unit_find_modAt_hold h2 (fun _ h => by cases h)), h3⟩
  · exact .inr ⟨h1, s, .inr ⟨i, unit_find_modAt_hold h2 (fun _ h => by cases h), hi⟩, h3⟩

mutual
theorem unit_arr_chk (hesc : ∀ hn sigs, EscAb C hn sigs) :
    ∀ (e : Expr) {Γ : Ctx} {o : Out}, chk p C Γ e = some o → ∀ r ∈ o.arr, ArrCap Γ r
  | .unit _, _, _, h | .int .., _, _, h | .bool .., _, _, h | .str .., _, _, h
  | .coin _, _, _, h => by simp only [chk, Option.some.injEq] at h; subst h; intro r hr; cases hr
  | .read _ q, Γ, _, h => by
    cases q <;> (simp only [chk] at h; repeat' split at h) <;>
      first | contradiction | (cases h; intro r hr; cases hr) | (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, -, rfl⟩ := h; intro r hr; cases hr)
  | .borrow _ q, Γ, _, h => by
    simp only [chk] at h
    repeat' split at h
    all_goals first | contradiction | (cases h; intro r hr; cases hr)
  | .borrowMut _ q, Γ, _, h => by
    simp only [chk] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; intro r hr; cases hr)
      | simp at h
  | .assign _ q a, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have aa := unit_arr_chk hesc a ha
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; exact aa)
      | (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, -, rfl⟩ := h; exact aa)
  | .let_ _ x ann init body, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oi hi
    have ai := unit_arr_chk hesc init hi
    have gi := Soundness.chk_gle init hi
    split at h
    · cases h; exact ai
    split at h
    · contradiction
    split at h
    · rename_i hb
      split at h
      · cases h
        have ab' := unit_arr_chk hesc body hb
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact ai r hr
        · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
          refine ((ab' r' hr').cons (.inl ⟨fun s hs => ?_, fun i hi => ?_⟩)).gle gi
          · unfold bindE at hs; split at hs <;> cases hs
          · unfold bindE at hi; split at hi <;> cases hi
      · contradiction
    · contradiction
  | .seq _ a b, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have aa := unit_arr_chk hesc a ha
    have ga := Soundness.chk_gle a ha
    split at h
    · cases h; exact aa
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i ob hb
      have ab := unit_arr_chk hesc b hb
      cases h
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact aa r hr
      · exact (ab r hr).gle ga
  | .if_ _ c t e, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oc hc
    have ac := unit_arr_chk hesc c hc
    have gc := Soundness.chk_gle c hc
    split at h
    · cases h; exact ac
    split at h
    · contradiction
    split at h
    · rename_i ot oe hot hoe
      have at' := unit_arr_chk hesc t hot
      have ae := unit_arr_chk hesc e hoe
      have ha : ∀ r ∈ oc.arr ++ ot.arr ++ oe.arr, ArrCap Γ r := by
        intro r hr
        simp only [List.mem_append] at hr
        rcases hr with (hr | hr) | hr
        · exact ac r hr
        · exact (at' r hr).gle gc
        · exact (ae r hr).gle gc
      repeat' (split at h)
      all_goals first | contradiction | (cases h; exact ha)
    · contradiction
  | .bin _ op a b, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have aa := unit_arr_chk hesc a ha
    have ga := Soundness.chk_gle a ha
    split at h
    · cases h; exact aa
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i ob hb
    have ab := unit_arr_chk hesc b hb
    have hab : ∀ r ∈ oa.arr ++ ob.arr, ArrCap Γ r := fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact aa r hr
      · exact (ab r hr).gle ga
    split at h
    · cases h; exact hab
    split at h
    · contradiction
    · cases h; exact hab
  | .structLit .., _, _, h => by
    simp only [chk] at h
    split at h
    · cases h; intro r hr; cases hr
    · contradiction
  | .destroy _ x, _, _, h | .discard _ x, _, _, h | .forget _ x, _, _, h => by
    simp only [chk] at h
    repeat' (split at h)
    all_goals first | contradiction | (cases h; intro r hr; cases hr)
  | .event _ a, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have aa := unit_arr_chk hesc a ha
    split at h
    · cases h; exact aa
    split at h
    · contradiction
    · cases h; exact aa
  | .call _ f _ caps args, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    split at h
    · split at h
      · contradiction
      rename_i hargs
      have aa := unit_arr_args hesc args hargs
      have g := Soundness.chkArgs_gle args hargs
      split at h
      · cases h; exact aa
      split at h
      · contradiction
      rename_i Γk hk
      have gk := Soundness.Ctx.GLe.callUse hk
      split at h
      · cases h
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact aa r hr
        · obtain ⟨c, b, s, -, hs, hab, rfl⟩ := callArrs_mem' hr
          exact ArrCap.gle (ArrCap.gle (.inr ⟨rfl, s, hs, unit_abOps_ne hab,
            fun _ ho => unit_abOps_lookup ho⟩) gk) g
      · contradiction
    · contradiction
  | .variant _ v bare args, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i hargs
    cases h
    exact unit_arr_args hesc args hargs
  | .perform _ c op args, Γ, _, h => by
    simp only [chk] at h
    split at h
    · rename_i s hs
      split at h
      · rename_i kd od hkd hod
        split at h
        · contradiction
        · rename_i hargs
          have aa := unit_arr_args hesc args hargs
          split at h
          · cases h; exact aa
          split at h
          · split at h
            · cases h
              intro r hr
              rcases List.mem_append.mp hr with hr | hr
              · exact aa r hr
              · simp only [List.mem_singleton] at hr
                subst hr
                have hk : kindAb kd = true := ‹_›
                exact .inr ⟨rfl, s, .inl hs,
                  List.cons_ne_nil _ _,
                  fun o ho => by
                    simp only [List.mem_singleton] at ho; subst ho; simp [hkd, hk]⟩
            · contradiction
          · cases h; exact aa
      · contradiction
    · rename_i i hs
      split at h
      · rename_i kd od l hkd hod _
        split at h
        · contradiction
        · rename_i hargs
          have aa := unit_arr_args hesc args hargs
          split at h
          · cases h; exact aa
          split at h
          · contradiction
          split at h
          · split at h
            · cases h
              intro r hr
              rcases List.mem_append.mp hr with hr | hr
              · exact aa r hr
              · simp only [List.mem_singleton] at hr
                subst hr
                have hk : kindAb kd = true := ‹_›
                exact .inr ⟨rfl, i.sig, .inr ⟨i, hs, rfl⟩,
                  List.cons_ne_nil _ _,
                  fun o ho => by
                    simp only [List.mem_singleton] at ho; subst ho; simp [hkd, hk]⟩
            · contradiction
          · cases h; exact aa
      · contradiction
    · contradiction
  | .with_ _ c hn caps args body, Γ, _, h => by
    simp only [chk] at h
    split at h
    · rename_i hd' sigs hfh hsigs
      split at h
      · contradiction
      · rename_i ce hce
        have he := hesc hn sigs ce hce
        split at h
        · split at h
          · contradiction
          rename_i hA
          have aA := unit_arr_args hesc args hA
          have gA := Soundness.chkArgs_gle args hA
          split at h
          · cases h; exact aA
          split at h
          · contradiction
          split at h
          · rename_i hb
            have ab := unit_arr_chk hesc body hb
            have hpass : ∀ (L : Ctx) (e : Entry) (arr : List Arr), (∀ r ∈ arr, ArrCap ((c, e) :: L) r) →
                Soundness.Ctx.GLe p L Γ → ∀ r ∈ (arr.filter (·.cap != c)).map Arr.tail, ArrCap Γ r := by
              intro L e arr ha hg r hr
              obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
              have h2 := List.mem_filter.mp hr'
              exact ((ha r' h2.1).cons (.inr fun e => by simp [e] at h2)).gle hg
            have hescA : ∀ A : List Arr, ∀ r ∈ withEscs hd' ce caps c A, ArrCap Γ r :=
              fun A r hr => by
                obtain ⟨_, -, -, hr⟩ := withEscs_mem hr
                exact unit_escArrs hsigs (fun j op hop => he j op (.inl (unit_mem_escOps hop))) hr
            have hfin : ∀ L r, r ∈ escArrs (finOps ce.finEscs) caps L → ArrCap Γ r := fun L r hr =>
              unit_escArrs hsigs (fun j op hop => he j op (.inr (unit_mem_finOps hop))) hr
            have hpe : ∀ (rs pe : List Arr), finArrs p hd' caps rs = some pe →
                (∀ r ∈ rs, ArrCap Γ r) → ∀ r ∈ pe, ArrCap Γ r := fun _ _ hf ha => unit_finArrs hf ha
            repeat' (split at h)
            all_goals first | contradiction | (cases h; first
              | exact site_mem3 aA (hpe _ _ (by assumption) (site_app (hpass _ _ _ ab gA) (hescA _)))
                  (hfin _)
              | exact site_mem3 aA (hpe _ _ (by assumption) (site_app (hpass _ _ _ ab gA) (hescA _)))
                  (fun _ h => nomatch h))
          · contradiction
        · contradiction
    · contradiction
  | .onAbort _ x g, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i og hg
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i ox hx
      have ax := unit_arr_chk hesc x hx
      split at h
      · contradiction
      · rename_i arr harr
        cases h
        intro r' hr'
        obtain ⟨r, hr, -, -, -, rfl⟩ := guardArrs_mem harr r' hr'
        exact (ax r hr).hold
  | .abort _ x, Γ, _, h => by
    simp only [chk] at h
    split at h
    all_goals first
      | contradiction
      | (split at h
         · contradiction
         rename_i ox hx
         have ax := unit_arr_chk hesc x hx
         split at h
         · cases h; exact ax
         split at h
         · contradiction
         split at h
         · cases h
           intro r hr
           rcases List.mem_append.mp hr with hr | hr
           · exact ax r hr
           · simp only [List.mem_singleton] at hr; subst hr; exact .inl ⟨rfl, rfl⟩
         · contradiction)
  | .resume _ k v, Γ, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      rename_i ov hv
      have av := unit_arr_chk hesc v hv
      repeat' split at h
      all_goals first | (cases h; done) | (cases h; exact av)
    · contradiction
  | .cancel _ k, Γ, _, h => by
    simp only [chk] at h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; intro r hr; cases hr)
  | .destroyCaps .., _, _, h
  | .queue .., _, _, h | .push .., _, _, h
  | .pop .., _, _, h | .dropEmpty .., _, _, h => by simp [chk] at h
  | .fieldLit _ _ _ args, _, _, h => by
    obtain ⟨_, _, _, -, hc, -, -⟩ := chk_fieldLit_eq h
    exact unit_arr_args hesc args hc
  | .new _ _ lit, _, _, h => by
    obtain ⟨_, ol, -, hl, rfl⟩ := chk_new_eq h
    intro r hr; exact unit_arr_chk hesc lit hl r hr
  | .arena .., _, _, h => by
    obtain ⟨-, rfl⟩ := chk_arena_eq h
    intro r hr; cases hr
  | .activate _ _ body, _, _, h => by
    obtain ⟨n, ob, -, -, hb, ha⟩ := chk_activate_eq h
    obtain ⟨-, -, -, rfl⟩ := actOut_eq ha
    have ab := unit_arr_chk hesc body hb
    intro r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact ArrCap.modAt_hold ((ab r' hr').cons
      (Or.inl ⟨(fun s hs => by cases hs), (fun i hi => by cases hi)⟩))
  | .allocRef _ _ _ e, _, _, h => by
    obtain ⟨_, ov, -, hv, ho⟩ := chk_allocRef_eq h
    rw [(refOut_eq ho).2.1]
    exact unit_arr_chk hesc e hv
  | .match_ _ none x pats bodies, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i ox hox
    have ax := unit_arr_chk hesc x hox
    split at h
    · cases h; exact ax
    split at h
    · rename_i n
      split at h
      · contradiction
      rename_i en hen
      split at h
      · contradiction
      generalize hA : armOuts p C ox.ctx en pats bodies = A at h
      cases A with
      | none => contradiction
      | some l =>
        cases l with
        | nil => cases h; exact ax
        | cons o os =>
          simp only at h
          split at h
          · contradiction
          rename_i j hj
          cases h
          intro r hr
          rcases List.mem_append.mp hr with hr | hr
          · exact ax r hr
          · obtain ⟨ob, hob, hr'⟩ := joinArms_mem os o j hj r hr
            exact ArrCap.gle (unit_arr_arms hesc pats bodies hA ob hob r hr') (Soundness.chk_gle x hox)
    · contradiction
  | .match_ _ (some mt) sc pats bodies, Γ, _, h => by
    cases sc with
    | read _ q =>
      simp only [chk] at h
      split at h
      · contradiction
      split at h
      · contradiction
      split at h
      · contradiction
      split at h
      · contradiction
      generalize hA : armRefs p C Γ _ mt _ pats bodies = A at h
      cases A with
      | none => contradiction
      | some l =>
        cases l with
        | nil => cases h; intro r hr; cases hr
        | cons o os =>
          simp only at h
          intro r hr
          obtain ⟨ob, hob, hr'⟩ := joinArms_mem os o _ h r hr
          exact unit_arr_refs hesc pats bodies hA ob hob r hr'
    | _ => simp [chk] at h

theorem unit_arr_args (hesc : ∀ hn sigs, EscAb C hn sigs) :
    ∀ (es : List Expr) {Γ : Ctx} {done ts : List Ty} {r : Ctx × List Arr × Bool × List Node},
      chkArgs p C Γ done ts es = some r → ∀ a ∈ r.2.1, ArrCap Γ a
  | [], Γ, _, ts, _, h => by
    cases ts with
    | nil => simp only [chkArgs, Option.some.injEq] at h; subst h; intro a ha; cases ha
    | cons => simp [chkArgs] at h
  | e :: es, Γ, _, ts, _, h => by
    cases ts with
    | nil => simp [chkArgs] at h
    | cons t ts =>
      simp only [chkArgs] at h
      split at h
      · contradiction
      rename_i o ho
      have ae := unit_arr_chk hesc e ho
      have g := Soundness.chk_gle e ho
      split at h
      · contradiction
      split at h
      · cases h; exact ae
      split at h
      · contradiction
      split at h
      · split at h
        · rename_i hr
          split at h
          · cases h
            have ar := unit_arr_args hesc es hr
            intro a ha
            rcases List.mem_append.mp ha with ha | ha
            · exact ae a ha
            · obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
              exact ((ar a' ha').cons (.inl ⟨(fun s hs => by cases hs), (fun i hi => by cases hi)⟩)).gle g
          · contradiction
        · contradiction
      · split at h
        · contradiction
        · rename_i hr
          have ar := unit_arr_args hesc es hr
          cases h
          intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact ae a ha
          · exact (ar a ha).gle g

theorem unit_arr_arms (hesc : ∀ hn sigs, EscAb C hn sigs) :
    ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl} {os : List Out},
      armOuts p C Γ en pats bodies = some os → ∀ x ∈ os, ∀ r ∈ x.arr, ArrCap Γ r
  | [], [], Γ, en, os, h => by
    simp only [armOuts, Option.some.injEq] at h
    subst h
    intro x hx
    simp at hx
  | pat :: pats, body :: bodies, Γ, en, os, h => by
    simp only [armOuts] at h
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
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · intro r hr
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact arrCap_pushBinds r0 bs Γ (unit_arr_chk hesc body hob r0 hr0)
    · exact unit_arr_arms hesc pats bodies hos' x hx
  | [], _ :: _, _, _, _, h => by simp [armOuts] at h
  | _ :: _, [], _, _, _, h => by simp [armOuts] at h

theorem unit_arr_refs (hesc : ∀ hn sigs, EscAb C hn sigs) :
    ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl} {mt : Bool} {sos : List Node}
      {os : List Out}, armRefs p C Γ en mt sos pats bodies = some os → ∀ x ∈ os, ∀ r ∈ x.arr, ArrCap Γ r
  | [], [], Γ, en, mt, sos, os, h => by
    simp only [armRefs, Option.some.injEq] at h
    subst h
    intro x hx
    simp at hx
  | pat :: pats, body :: bodies, Γ, en, mt, sos, os, h => by
    simp only [armRefs] at h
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
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · intro r hr
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact arrCap_pushRefs r0 mt sos bs Γ (unit_arr_chk hesc body hob r0 hr0)
    · exact unit_arr_refs hesc pats bodies hos' x hx
  | [], _ :: _, _, _, _, _, _, h => by simp [armRefs] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [armRefs] at h
end

end

/-! ## Capability contexts by name -/

theorem unit_find_map_cap : ∀ {L : List (CapParam × Sig)} {x : String} {s : Sig},
    Ctx.find (L.map fun cb => (cb.1.name, Entry.cap cb.2)) x = some (Entry.cap s) →
      ∃ cb ∈ L, cb.1.name = x ∧ cb.2 = s
  | [], _, _, h => nomatch h
  | (c, s') :: L, x, s, h => by
    simp only [List.map_cons, Ctx.find] at h
    split at h
    · rename_i hx; cases h; exact ⟨(c, s'), List.mem_cons_self, by simpa using hx, rfl⟩
    · obtain ⟨cb, hcb, h1, h2⟩ := unit_find_map_cap h
      exact ⟨cb, List.mem_cons_of_mem _ hcb, h1, h2⟩

theorem unit_find_map_cap_mem : ∀ {L : List (CapParam × Sig)} {c : CapParam} {s : Sig},
    (L.map (·.1.name)).Nodup → (c, s) ∈ L →
      Ctx.find (L.map fun cb => (cb.1.name, Entry.cap cb.2)) c.name = some (Entry.cap s)
  | [], _, _, _, h => nomatch h
  | (c', s') :: L, c, s, hnd, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.map_cons, Ctx.find]
    rcases List.mem_cons.mp h with h | h
    · cases h; simp
    · have hne : c'.name ≠ c.name := fun e => hnd.1 ⟨(c, s), h, e.symm⟩
      rw [ite_eq_right (by simpa using hne)]
      exact unit_find_map_cap_mem hnd.2 h

theorem unit_zip_names : ∀ (cps : List CapParam) (sigs : List Sig),
    ((cps.zip sigs).map (·.1.name)).Sublist (cps.map (·.name))
  | [], _ => by simp
  | _ :: _, [] => by simp
  | c :: cps, s :: sigs => by
    simp only [List.zip_cons_cons, List.map_cons]
    exact (unit_zip_names cps sigs).cons_cons _

theorem unit_capsCtx_nodup {cps : List CapParam} {sigs : List Sig} (hnd : (cps.map (·.name)).Nodup) :
    (((cps.zip sigs).reverse).map (·.1.name)).Nodup := by
  rw [List.map_reverse]
  exact (List.reverse_perm _).nodup_iff.mpr ((unit_zip_names cps sigs).nodup hnd)

/-- In `capsCtx`, a capability parameter's name finds its own signature (names distinct). -/
theorem unit_find_capsCtx {cps : List CapParam} {sigs : List Sig} (hnd : (cps.map (·.name)).Nodup)
    {j : Nat} {cp : CapParam} {sg : Sig} (hc : cps[j]? = some cp) (hs : sigs[j]? = some sg) :
    (capsCtx cps sigs).find cp.name = some (.cap sg) := by
  unfold capsCtx
  refine unit_find_map_cap_mem (unit_capsCtx_nodup hnd) (List.mem_reverse.mpr ?_)
  obtain ⟨h1a, h1b⟩ := List.getElem?_eq_some_iff.mp hc
  obtain ⟨h2a, h2b⟩ := List.getElem?_eq_some_iff.mp hs
  rw [List.mem_iff_getElem]
  refine ⟨j, by simp only [List.length_zip]; exact Nat.lt_min.mpr ⟨h1a, h2a⟩, ?_⟩
  simp [h1b, h2b]

/-- `capsCtx` only binds capabilities: a context ending with it finds a capability there. -/
theorem unit_find_append_cap {A B : Ctx} {x : String} {s : Sig}
    (hA : ∀ e ∈ A, (∀ s', e.2 ≠ .cap s') ∨ e.1 ≠ x) (h : (A ++ B).find x = some (.cap s)) :
    B.find x = some (.cap s) := by
  induction A with
  | nil => exact h
  | cons e A ih =>
    obtain ⟨y, ey⟩ := e
    simp only [List.cons_append, Ctx.find] at h
    split at h
    · rename_i hy; cases h
      rcases hA _ List.mem_cons_self with h' | h'
      · exact absurd rfl (h' s)
      · exact absurd (by simpa using hy) h'
    · exact ih (fun e he => hA e (List.mem_cons_of_mem _ he)) h

/-! ## The certificate's escaping ops are served at aborting kinds -/

/-- An op `escOpsOf` lists for capability `j` is one `sigs[j]` serves at an aborting kind. -/
theorem escOpsOf_lookup {e : Check.Eff} {sigs : List Sig} {j : Nat} {op : String}
    (h : op ∈ escOpsOf e sigs j) {sg : Sig} (hsg : sigs[j]? = some sg) :
    (sg.kinds.lookup op).any kindAb = true := by
  unfold escOpsOf at h
  obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp h
  split at hc
  · rename_i hh
    split at hc
    · rename_i op' k
      simp only [List.mem_singleton] at hc
      subst hc
      simp only [HoldsIdx, Bool.and_eq_true, hsg, Option.any_some] at hh
      obtain ⟨-, hh⟩ := hh
      cases hk : sg.kinds.lookup op with
      | none => simp [hk] at hh
      | some ks =>
        simp only [hk, Option.any_some, Bool.and_eq_true] at hh ⊢
        exact hh.1
    · simp only [hsg, Option.map_some, Option.getD_some, List.mem_filter] at hc
      exact hc.2
  · cases hc

theorem mem_escsOf {e : Check.Eff} {n : Nat} {sigs : List Sig} {j : Nat} {op : String}
    (h : (j, op) ∈ escsOf e n sigs) : op ∈ escOpsOf e sigs j := by
  unfold escsOf at h
  obtain ⟨j', -, hj⟩ := List.mem_flatMap.mp h
  obtain ⟨o, ho, he⟩ := List.mem_map.mp hj
  cases he
  exact ho

/-- The certificate's escaping ops are served at aborting kinds: a cause holds at their
signatures. -/
theorem unit_escAb {p : Program} {C : Cert} {K : List (Check.Inst × Check.Summary)}
    (hc : CertOK p C K) : ∀ hn sigs, EscAb C hn sigs := by
  intro hn sigs ce hce j op' hj sg hsg
  obtain ⟨hmem, -, hsigs⟩ := Soundness.findCert_spec hce
  obtain ⟨-, h, -, sm, hi, -, -, hceq⟩ := hc.pairs ce hmem
  rw [← hsigs] at hsg
  have hj' : ∃ e, (j, op') ∈ escsOf e h.caps.length ce.sigs := by
    rw [hceq] at hj
    rcases hj with ⟨o, ho⟩ | ho
    · simp only [certEntry] at ho
      obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp ho
      obtain ⟨⟨j0, o0⟩, hm, he⟩ := List.mem_map.mp hx
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, rfl, rfl⟩ := he
      exact ⟨_, hm⟩
    · exact ⟨_, ho⟩
  obtain ⟨e, he⟩ := hj'
  exact escOpsOf_lookup (mem_escsOf he) hsg

end KW.Refine
