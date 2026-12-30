/-
The certificate's narrowed pairs (decisions 334, 341, 747): which ops of a Δ_inst capability a
handler's clauses and `finally` consult there, directly or through the `with`s they supply it to
(`Consulted`, a syntactic closure over the program's handlers, `consultN`), what weir's run of
each handler says of what its clauses and `finally` may suspend through (`HandlerCovers`, proved
from the quiet runs in `ConsHandler.lean`), and the narrowed lists of signatures a handler's pair
may be at (`NarrowOK`). A consulted op that suspends where it is consulted is one the handler's
facts pause through (`consulted_susp`).
-/
module

public import KW.Refine.Omit
public import KW.Refine.Units

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Summary Bound Cause HandlerIface)

/-! ## What a handler consults of its capabilities -/

/-- A handler's clauses and `finally`, each with the names it binds before the handler's
capabilities. -/
def handlerBodies (h : HandlerDecl) : List (List String × Expr) :=
  h.clauses.map (fun cl => (("self" :: cl.params.map (·.name)) ++ cl.cont.toList, cl.body)) ++
    (h.finBody.map fun fb => ("self" :: h.finallyCap.toList, fb)).toList

theorem clause_mem_bodies {h : HandlerDecl} {cl : Clause} (hc : cl ∈ h.clauses) :
    ((("self" :: cl.params.map (·.name)) ++ cl.cont.toList), cl.body) ∈ handlerBodies h :=
  List.mem_append_left _ (List.mem_map.mpr ⟨cl, hc, rfl⟩)

theorem fin_mem_bodies {h : HandlerDecl} {fb : Expr} (hf : h.finBody = some fb) :
    ("self" :: h.finallyCap.toList, fb) ∈ handlerBodies h :=
  List.mem_append_right _ (by simp [hf])

/-- Op `o` of the `j`th capability of handler `hn` is consulted: a clause or `finally` of `hn`
performs it through that capability or passes the capability to a call whose bounds list `o` at
an aborting kind (`uses` without a `with`'s entries), or supplies the capability to a `with` of a
handler `hn'` at an index where `o` is consulted. -/
inductive Consulted (p : Program) (C : W2.Cert) : String → Nat → String → Prop
  | use {h : HandlerDecl} {bd : List String} {e : Expr} {j : Nat} {cp : CapParam} {o : String} :
      h ∈ p.handlers → (bd, e) ∈ handlerBodies h → h.caps[j]? = some cp → cp.name ∉ bd →
      (cp.name, o) ∈ uses p C (fun _ _ => []) e → Consulted p C h.name j o
  | pass {h : HandlerDecl} {bd : List String} {e : Expr} {j : Nat} {cp : CapParam} {hn : String}
      {j' : Nat} {o : String} :
      h ∈ p.handlers → (bd, e) ∈ handlerBodies h → h.caps[j]? = some cp → cp.name ∉ bd →
      (cp.name, SK.with_ hn j') ∈ suses e → Consulted p C hn j' o → Consulted p C h.name j o

/-- Every op some handler body consults directly. -/
def directOps (p : Program) (C : W2.Cert) : List String :=
  p.handlers.flatMap fun h => (handlerBodies h).flatMap fun b =>
    (uses p C (fun _ _ => []) b.2).map (·.2)

theorem consulted_direct {p : Program} {C : W2.Cert} {hn : String} {j : Nat} {o : String}
    (h : Consulted p C hn j o) : o ∈ directOps p C := by
  induction h with
  | use hh hb _ _ hu =>
    exact List.mem_flatMap.mpr ⟨_, hh, List.mem_flatMap.mpr ⟨_, hb, List.mem_map.mpr ⟨_, hu, rfl⟩⟩⟩
  | pass _ _ _ _ _ _ ih => exact ih

/-- A consulted capability is one of the handler's. -/
theorem consulted_handler {p : Program} {C : W2.Cert} {hn : String} {j : Nat} {o : String}
    (h : Consulted p C hn j o) : ∃ hd ∈ p.handlers, hd.name = hn ∧ j < hd.caps.length := by
  cases h with
  | use hh _ hc _ _ => exact ⟨_, hh, rfl, (List.getElem?_eq_some_iff.mp hc).1⟩
  | pass hh _ hc _ _ _ => exact ⟨_, hh, rfl, (List.getElem?_eq_some_iff.mp hc).1⟩

open Classical in
/-- The ops consulted at each capability of each handler (`N` for `uses`, `PairOm`). -/
noncomputable def consultN (p : Program) (C : W2.Cert) (hn : String) (j : Nat) : List String :=
  (directOps p C).filter fun o => decide (Consulted p C hn j o)

theorem mem_consultN {p : Program} {C : W2.Cert} {hn : String} {j : Nat} {o : String} :
    o ∈ consultN p C hn j ↔ Consulted p C hn j o := by
  unfold consultN
  constructor
  · intro h; simpa using (List.mem_filter.mp h).2
  · intro h; exact List.mem_filter.mpr ⟨consulted_direct h, by simpa using h⟩

/-- `uses` reads the certificate only through the functions' bounds. -/
theorem callUses_congr {p : Program} {C C' : W2.Cert} (hb : C'.bounds = C.bounds)
    (hc : C'.calls = C.calls) (f : String) (caps : List String) :
    callUses p C' f caps = callUses p C f caps := by
  simp only [callUses, W2.fnSigs, W2.fnCalls, hb, hc]

mutual
theorem uses_congr {p : Program} {C C' : W2.Cert} {N : String → Nat → List String}
    (hb : C'.bounds = C.bounds) (hc : C'.calls = C.calls) : ∀ (e : Expr), uses p C' N e = uses p C N e
  | .let_ _ _ _ a b => by simp only [uses, uses_congr hb hc a, uses_congr hb hc b]
  | .seq _ a b | .bin _ _ a b | .onAbort _ a b => by
    simp only [uses, uses_congr hb hc a, uses_congr hb hc b]
  | .if_ _ c t f => by simp only [uses, uses_congr hb hc c, uses_congr hb hc t, uses_congr hb hc f]
  | .event _ a | .abort _ a | .resume _ _ a | .assign _ _ a => by simp only [uses, uses_congr hb hc a]
  | .call _ f _ cs args => by simp only [uses, usesL_congr hb hc args, callUses_congr hb hc]
  | .perform _ c op args => by simp only [uses, usesL_congr hb hc args]
  | .with_ _ c hn cs args body => by
    simp only [uses, usesL_congr hb hc args, uses_congr hb hc body]
  | .match_ _ none a pats bodies => by
    simp only [uses, uses_congr hb hc a, usesArms_congr hb hc pats bodies]
  | .match_ _ (some _) _ pats bodies => by simp only [uses, usesArms_congr hb hc pats bodies]
  | .variant _ _ _ args | .fieldLit _ _ _ args => by simp only [uses, usesL_congr hb hc args]
  | .new _ _ e | .activate _ _ e | .allocRef _ _ _ e => by simp only [uses, uses_congr hb hc e]
  | .unit .. | .int .. | .bool .. | .str .. | .coin .. | .structLit .. | .read .. | .destroy ..
  | .discard .. | .forget .. | .cancel .. | .destroyCaps .. | .borrow .. | .queue .. | .push ..
  | .pop .. | .dropEmpty .. | .project .. | .borrowMut .. | .arena ..
  | .tracked .. | .pool .. | .genNew .. | .genGet .. | .genSet ..
  | .genFree .. | .genLive .. => by simp [uses]
theorem usesL_congr {p : Program} {C C' : W2.Cert} {N : String → Nat → List String}
    (hb : C'.bounds = C.bounds) (hc : C'.calls = C.calls) :
    ∀ (es : List Expr), usesL p C' N es = usesL p C N es
  | [] => rfl
  | a :: es => by simp only [usesL, uses_congr hb hc a, usesL_congr hb hc es]
theorem usesArms_congr {p : Program} {C C' : W2.Cert} {N : String → Nat → List String}
    (hb : C'.bounds = C.bounds) (hc : C'.calls = C.calls) :
    ∀ (pats : List Pat) (bodies : List Expr), usesArms p C' N pats bodies = usesArms p C N pats bodies
  | pat :: pats, body :: bodies => by
    simp only [usesArms, uses_congr hb hc body, usesArms_congr hb hc pats bodies]
  | [], _ => by simp [usesArms]
  | _ :: _, [] => by simp [usesArms]
end

/-- `consultN` reads the certificate only through the functions' bounds. -/
theorem consultN_congr {p : Program} {C C' : W2.Cert} (hb : C'.bounds = C.bounds)
    (hc : C'.calls = C.calls) : consultN p C' = consultN p C := by
  have hu : ∀ e, uses p C' (fun _ _ => []) e = uses p C (fun _ _ => []) e := uses_congr hb hc
  have hcons : ∀ hn j o, Consulted p C' hn j o ↔ Consulted p C hn j o := by
    intro hn j o
    constructor
    · intro h
      induction h with
      | use hh hb' hc' hn' hu' => exact .use hh hb' hc' hn' (by rw [← hu]; exact hu')
      | pass hh hb' hc' hn' hs _ ih => exact .pass hh hb' hc' hn' hs ih
    · intro h
      induction h with
      | use hh hb' hc' hn' hu' => exact .use hh hb' hc' hn' (by rw [hu]; exact hu')
      | pass hh hb' hc' hn' hs _ ih => exact .pass hh hb' hc' hn' hs ih
  funext hn j
  unfold consultN directOps
  simp only [hu]
  exact List.filter_congr fun o _ => decide_eq_decide.mpr (hcons hn j o)

mutual
/-- A consulted op is consulted directly, or where a `with` is supplied the capability. -/
theorem uses_split {p : Program} {C : W2.Cert} {N : String → Nat → List String} {x o : String} :
    ∀ (e : Expr), (x, o) ∈ uses p C N e →
      (x, o) ∈ uses p C (fun _ _ => []) e ∨ ∃ hn j, (x, SK.with_ hn j) ∈ suses e ∧ o ∈ N hn j
  | .let_ _ y _ a b, h => by
    simp only [uses, suses, List.mem_append, List.mem_filter] at h ⊢
    rcases h with h | ⟨h, hy⟩
    · rcases uses_split a h with h | ⟨hn, j, hs, ho⟩
      · exact .inl (.inl h)
      · exact .inr ⟨hn, j, .inl hs, ho⟩
    · rcases uses_split b h with h | ⟨hn, j, hs, ho⟩
      · exact .inl (.inr ⟨h, hy⟩)
      · exact .inr ⟨hn, j, .inr ⟨hs, hy⟩, ho⟩
  | .seq _ a b, h | .bin _ _ a b, h | .onAbort _ a b, h => by
    simp only [uses, suses, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases uses_split a h with h | ⟨hn, j, hs, ho⟩
      · exact .inl (.inl h)
      · exact .inr ⟨hn, j, .inl hs, ho⟩
    · rcases uses_split b h with h | ⟨hn, j, hs, ho⟩
      · exact .inl (.inr h)
      · exact .inr ⟨hn, j, .inr hs, ho⟩
  | .if_ _ c t f, h => by
    simp only [uses, suses, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · rcases uses_split c h with h | ⟨hn, j, hs, ho⟩
      · exact .inl (.inl (.inl h))
      · exact .inr ⟨hn, j, .inl (.inl hs), ho⟩
    · rcases uses_split t h with h | ⟨hn, j, hs, ho⟩
      · exact .inl (.inl (.inr h))
      · exact .inr ⟨hn, j, .inl (.inr hs), ho⟩
    · rcases uses_split f h with h | ⟨hn, j, hs, ho⟩
      · exact .inl (.inr h)
      · exact .inr ⟨hn, j, .inr hs, ho⟩
  | .event _ a, h | .abort _ a, h | .resume _ _ a, h | .assign _ _ a, h => by
    simp only [uses, suses] at h ⊢
    exact uses_split a h
  | .call _ f _ cs args, h => by
    simp only [uses, suses, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases usesL_split args h with h | ⟨hn, j, hs, ho⟩
      · exact .inl (.inl h)
      · exact .inr ⟨hn, j, .inl hs, ho⟩
    · exact .inl (.inr h)
  | .perform _ c op args, h => by
    simp only [uses, suses, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact .inl (.inl h)
    · rcases usesL_split args h with h | ⟨hn, j, hs, ho⟩
      · exact .inl (.inr h)
      · exact .inr ⟨hn, j, .inr hs, ho⟩
  | .with_ _ c hn cs args body, h => by
    simp only [uses, suses, List.mem_append, List.mem_filter] at h ⊢
    rcases h with (h | ⟨h, hc⟩) | h
    · rcases usesL_split args h with h | ⟨hn', j, hs, ho⟩
      · exact .inl (.inl (.inl h))
      · exact .inr ⟨hn', j, .inl (.inl hs), ho⟩
    · rcases uses_split body h with h | ⟨hn', j, hs, ho⟩
      · exact .inl (.inl (.inr ⟨h, hc⟩))
      · exact .inr ⟨hn', j, .inl (.inr ⟨hs, hc⟩), ho⟩
    · right
      obtain ⟨y, hy, hm⟩ := List.mem_flatMap.mp h
      obtain ⟨o', ho', he⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hn, y.2, .inr (List.mem_map.mpr ⟨y, hy, rfl⟩), ho'⟩
  | .match_ _ none a pats bodies, h => by
    simp only [uses, suses, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases uses_split a h with h | ⟨hn, j, hs, ho⟩
      · exact .inl (.inl h)
      · exact .inr ⟨hn, j, .inl hs, ho⟩
    · rcases usesArms_split pats bodies h with h | ⟨hn, j, hs, ho⟩
      · exact .inl (.inr h)
      · exact .inr ⟨hn, j, .inr hs, ho⟩
  | .match_ _ (some _) _ pats bodies, h => by
    simp only [uses, suses] at h ⊢
    exact usesArms_split pats bodies h
  | .variant _ _ _ args, h | .fieldLit _ _ _ args, h => by
    simp only [uses, suses] at h ⊢
    exact usesL_split args h
  | .new _ _ a, h | .activate _ _ a, h | .allocRef _ _ _ a, h => by
    simp only [uses, suses] at h ⊢
    exact uses_split a h
  | .unit .., h | .int .., h | .bool .., h | .str .., h | .coin .., h | .structLit .., h
  | .read .., h | .destroy .., h | .discard .., h | .forget .., h | .cancel .., h => by
    simp [uses] at h
  | .destroyCaps .., h | .borrow .., h | .queue .., h | .push .., h | .pop .., h
  | .dropEmpty .., h | .project .., h | .borrowMut .., h | .arena .., h | .tracked .., h
  | .pool .., h | .genNew .., h | .genGet .., h | .genSet .., h | .genFree .., h
  | .genLive .., h => by
    simp [uses] at h
theorem usesL_split {p : Program} {C : W2.Cert} {N : String → Nat → List String} {x o : String} :
    ∀ (es : List Expr), (x, o) ∈ usesL p C N es →
      (x, o) ∈ usesL p C (fun _ _ => []) es ∨ ∃ hn j, (x, SK.with_ hn j) ∈ susesL es ∧ o ∈ N hn j
  | [], h => by simp [usesL] at h
  | a :: es, h => by
    simp only [usesL, susesL, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases uses_split a h with h | ⟨hn, j, hs, ho⟩
      · exact .inl (.inl h)
      · exact .inr ⟨hn, j, .inl hs, ho⟩
    · rcases usesL_split es h with h | ⟨hn, j, hs, ho⟩
      · exact .inl (.inr h)
      · exact .inr ⟨hn, j, .inr hs, ho⟩
theorem usesArms_split {p : Program} {C : W2.Cert} {N : String → Nat → List String} {x o : String} :
    ∀ (pats : List Pat) (bodies : List Expr), (x, o) ∈ usesArms p C N pats bodies →
      (x, o) ∈ usesArms p C (fun _ _ => []) pats bodies ∨
        ∃ hn j, (x, SK.with_ hn j) ∈ susesArms pats bodies ∧ o ∈ N hn j
  | pat :: pats, body :: bodies, h => by
    simp only [usesArms, susesArms, List.mem_append, List.mem_filter] at h ⊢
    rcases h with ⟨h, hf⟩ | h
    · rcases uses_split body h with h | ⟨hn, j, hs, ho⟩
      · exact .inl (.inl ⟨h, hf⟩)
      · exact .inr ⟨hn, j, .inl ⟨hs, hf⟩, ho⟩
    · rcases usesArms_split pats bodies h with h | ⟨hn, j, hs, ho⟩
      · exact .inl (.inr h)
      · exact .inr ⟨hn, j, .inr hs, ho⟩
  | [], _, h => by simp [usesArms] at h
  | _ :: _, [], h => by simp [usesArms] at h
end

/-- Call `f` lists op `o` in one of the bounds of its capability parameter `i`. -/
def CallLists (p : Program) (C : W2.Cert) (f : String) (i : Nat) (o : String) : Prop :=
  ∃ fd b, findFn p f = some fd ∧ ((W2.fnSigs p C fd)[i]? = some b ∨ (W2.fnCalls p C fd)[i]? = some b) ∧
    ∃ k, (o, k) ∈ b.kinds

/-- Among the S-uses `L`, `x` is performed `o` through or passed to a call that lists `o`. -/
def SOpIn (p : Program) (C : W2.Cert) (L : List SUse) (x o : String) : Prop :=
  (x, SK.op o) ∈ L ∨ ∃ f i, (x, SK.call f i) ∈ L ∧ CallLists p C f i o

theorem SOpIn.mono {p : Program} {C : W2.Cert} {L M : List SUse} {x o : String}
    (h : SOpIn p C L x o) (hs : ∀ k, (x, k) ∈ L → (x, k) ∈ M) : SOpIn p C M x o := by
  rcases h with h | ⟨f, i, h, hl⟩
  · exact .inl (hs _ h)
  · exact .inr ⟨f, i, hs _ h, hl⟩

mutual
/-- An op consulted directly is performed, or comes from a callee's bounds the capability is
passed for. -/
theorem uses_suses_op {p : Program} {C : W2.Cert} {x o : String} :
    ∀ (e : Expr), (x, o) ∈ uses p C (fun _ _ => []) e → SOpIn p C (suses e) x o
  | .let_ _ y _ a b, h => by
    simp only [uses, suses, List.mem_append, List.mem_filter] at h ⊢
    rcases h with h | ⟨h, hy⟩
    · exact (uses_suses_op a h).mono fun k hk => List.mem_append_left _ hk
    · exact (uses_suses_op b h).mono fun k hk =>
        List.mem_append_right _ (List.mem_filter.mpr ⟨hk, hy⟩)
  | .seq _ a b, h | .bin _ _ a b, h | .onAbort _ a b, h => by
    simp only [uses, suses, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (uses_suses_op a h).mono fun k hk => List.mem_append_left _ hk
    · exact (uses_suses_op b h).mono fun k hk => List.mem_append_right _ hk
  | .if_ _ c t f, h => by
    simp only [uses, suses, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact (uses_suses_op c h).mono fun k hk =>
        List.mem_append_left _ (List.mem_append_left _ hk)
    · exact (uses_suses_op t h).mono fun k hk =>
        List.mem_append_left _ (List.mem_append_right _ hk)
    · exact (uses_suses_op f h).mono fun k hk => List.mem_append_right _ hk
  | .event _ a, h | .abort _ a, h | .resume _ _ a, h | .assign _ _ a, h => by
    simp only [uses, suses] at h ⊢
    exact uses_suses_op a h
  | .call _ f _ cs args, h => by
    simp only [uses, suses, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (usesL_suses_op args h).mono fun k hk => List.mem_append_left _ hk
    · unfold callUses at h
      split at h
      · rename_i fd hfd
        obtain ⟨⟨y, b⟩, hy, hm⟩ := List.mem_flatMap.mp h
        obtain ⟨⟨o', k⟩, hz, he⟩ := List.mem_map.mp hm
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hz' := (List.mem_filter.mp hz).1
        rcases List.mem_append.mp hy with hy | hy <;>
        · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hy
          obtain ⟨hi1, hi2⟩ := List.getElem?_zip_eq_some.mp hi
          refine .inr ⟨f, i, List.mem_append_right _ (List.mem_map.mpr
            ⟨(y, i), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hi1), rfl⟩), fd, b, hfd, ?_, k, hz'⟩
          first | exact .inl hi2 | exact .inr hi2
      · cases h
  | .perform _ c op args, h => by
    simp only [uses, suses, List.mem_cons] at h ⊢
    rcases h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inl List.mem_cons_self
    · exact (usesL_suses_op args h).mono fun k hk => List.mem_cons_of_mem _ hk
  | .with_ _ c hn cs args body, h => by
    simp only [uses, suses, List.mem_append, List.mem_filter] at h ⊢
    rcases h with (h | ⟨h, hc⟩) | h
    · exact (usesL_suses_op args h).mono fun k hk =>
        List.mem_append_left _ (List.mem_append_left _ hk)
    · exact (uses_suses_op body h).mono fun k hk =>
        List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hk, hc⟩))
    · simp [withUses] at h
  | .match_ _ none a pats bodies, h => by
    simp only [uses, suses, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (uses_suses_op a h).mono fun k hk => List.mem_append_left _ hk
    · exact (usesArms_suses_op pats bodies h).mono fun k hk => List.mem_append_right _ hk
  | .match_ _ (some _) _ pats bodies, h => by
    simp only [uses, suses] at h ⊢
    exact usesArms_suses_op pats bodies h
  | .variant _ _ _ args, h | .fieldLit _ _ _ args, h => by
    simp only [uses, suses] at h ⊢
    exact usesL_suses_op args h
  | .new _ _ a, h | .activate _ _ a, h | .allocRef _ _ _ a, h => by
    simp only [uses, suses] at h ⊢
    exact uses_suses_op a h
  | .unit .., h | .int .., h | .bool .., h | .str .., h | .coin .., h | .structLit .., h
  | .read .., h | .destroy .., h | .discard .., h | .forget .., h | .cancel .., h => by
    simp [uses] at h
  | .destroyCaps .., h | .borrow .., h | .queue .., h | .push .., h | .pop .., h
  | .dropEmpty .., h | .project .., h | .borrowMut .., h | .arena .., h | .tracked .., h
  | .pool .., h | .genNew .., h | .genGet .., h | .genSet .., h | .genFree .., h
  | .genLive .., h => by
    simp [uses] at h
theorem usesL_suses_op {p : Program} {C : W2.Cert} {x o : String} : ∀ (es : List Expr),
    (x, o) ∈ usesL p C (fun _ _ => []) es → SOpIn p C (susesL es) x o
  | [], h => by simp [usesL] at h
  | a :: es, h => by
    simp only [usesL, susesL, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (uses_suses_op a h).mono fun k hk => List.mem_append_left _ hk
    · exact (usesL_suses_op es h).mono fun k hk => List.mem_append_right _ hk
theorem usesArms_suses_op {p : Program} {C : W2.Cert} {x o : String} :
    ∀ (pats : List Pat) (bodies : List Expr), (x, o) ∈ usesArms p C (fun _ _ => []) pats bodies →
      SOpIn p C (susesArms pats bodies) x o
  | pat :: pats, body :: bodies, h => by
    simp only [usesArms, susesArms, List.mem_append, List.mem_filter] at h ⊢
    rcases h with ⟨h, hf⟩ | h
    · exact (uses_suses_op body h).mono fun k hk =>
        List.mem_append_left _ (List.mem_filter.mpr ⟨hk, hf⟩)
    · exact (usesArms_suses_op pats bodies h).mono fun k hk => List.mem_append_right _ hk
  | [], _, h => by simp [usesArms] at h
  | _ :: _, [], h => by simp [usesArms] at h
end

/-- What a clause or `finally` consults of its handler's capabilities is what `consultN` lists
there. -/
theorem body_consulted {p : Program} {C : W2.Cert} {h : HandlerDecl} {bd : List String} {e : Expr}
    (hh : h ∈ p.handlers) (hb : (bd, e) ∈ handlerBodies h) :
    ∀ u ∈ uses p C (consultN p C) e, u.1 ∉ bd → ∀ (j : Nat) cp, h.caps[j]? = some cp →
      cp.name = u.1 → u.2 ∈ consultN p C h.name j := by
  intro ⟨x, o⟩ hu hx j cp hc hn
  simp only at hx hn ⊢
  subst hn
  rcases uses_split e hu with h1 | ⟨hn', j', hs, ho⟩
  · exact mem_consultN.mpr (.use hh hb hc hx h1)
  · exact mem_consultN.mpr (.pass hh hb hc hx hs (mem_consultN.mp ho))

/-! ## What weir's runs establish (the interface `ConsHandler.lean` proves) -/

/-- Whether handler facts `hi` suspend through capability `j` for a `fixed` cause (escapes or
`finally`): the S edges `siteEff` keeps at every site. -/
def suspAt (hi : HandlerIface) (j : Nat) : Bool :=
  (hi.facts.esc.suspWhy (· == (j : Int))).contains .fixed ||
    ((hi.facts.fin.getD {}).suspWhy (· == (j : Int))).contains .fixed

/-- Whether handler facts `hi` pause through op `o` of capability `j` (`siteEff` keeps the op,
decision 17005). -/
def pauseAt (hi : HandlerIface) (j : Nat) (o : String) : Bool :=
  suspAt hi j && (hi.facts.esc.pauses.contains (j, o) || (hi.facts.fin.getD {}).pauses.contains (j, o))

/-- The ops an S-use of a capability pauses through by the known summaries: a perform's own; those
the callee's body, or the handler's facts, pause through at the index. -/
def pausesK (K : List (Check.Inst × Summary)) : SK → String → Prop
  | .op o', o => o = o'
  | .call f j, o => ∃ sm, K.lookup (.body f) = some sm ∧ (j, o) ∈ sm.pauses
  | .with_ hn j, o => ∃ sm hi, K.lookup (.handler hn) = some sm ∧ sm.handler = some hi ∧
      pauseAt hi j o = true

/-- The bound an S-use supplies a capability at, by the known summaries. -/
def boundK (K : List (Check.Inst × Summary)) : SK → Option Bound
  | .op _ => none
  | .call f j => (K.lookup (.body f)).bind (·.bounds[j]?)
  | .with_ hn j => (K.lookup (.handler hn)).bind (·.bounds[j]?)

/-- A capability whose ops are at `kinds`, supplied by S-use `u`: what it serves at a suspending
kind, the bound there serves at one too (R-Bound). -/
def ConfK (K : List (Check.Inst × Summary)) (u : SK) (kinds : List (String × Kind)) : Prop :=
  ∀ bd, boundK K u = some bd → ∀ o,
    (kinds.lookup o).any W2.kindS = true → (bd.sig.kinds.lookup o).any W2.kindS = true

/-- An S-use of a Δ_inst capability (bound `bd`): the facts pause through each op it may pause
through (`ok`); a bound it is supplied at serves its suspending ops suspending. -/
def SCovH (K : List (Check.Inst × Summary)) (ok : String → Bool) (bd : Bound) (u : SK) : Prop :=
  (∀ o, pausesK K u o → (bd.sig.kinds.lookup o).any W2.kindS = true → ok o = true) ∧
    ConfK K u bd.sig.kinds

/-- What a clause or `finally` may pause through of the handler's capabilities (names not bound by
`bound`), the facts pause through. -/
def SBodyCov (K : List (Check.Inst × Summary)) (h : HandlerDecl) (sm : Summary) (hi : HandlerIface)
    (bound : List String) (e : Expr) : Prop :=
  ∀ u ∈ suses e, u.1 ∉ bound → ∀ (j : Nat) cp bd, h.caps[j]? = some cp → cp.name = u.1 →
    sm.bounds[j]? = some bd → SCovH K (pauseAt hi j) bd u.2

/-- An S-use of `finally`'s own capability (at signature `s`) gives no S edge to it: it pauses
through no op `s` lets suspend, and a bound it is supplied at serves `s`'s suspending ops
suspending. -/
def OwnSUse (K : List (Check.Inst × Summary)) (s : W2.Sig) (u : SK) : Prop :=
  (∀ o, pausesK K u o → (s.kinds.lookup o).any W2.kindS = false) ∧ ConfK K u s.kinds

/-- `finally` does not suspend through its own capability (R-Conform: the delimiter is gone),
read off what it S-uses of it. -/
def FinOwn (p : Program) (K : List (Check.Inst × Summary)) (h : HandlerDecl) (fb : Expr) : Prop :=
  ∀ c, h.finallyCap = some c → ∀ u ∈ suses fb, u.1 = c → OwnSUse K (W2.handlerSig p h) u.2

/-- Every clause and `finally` pauses through its handler's capabilities only by ops its facts do (a suspending clause's `cont k` binds `k` before them); `finally` does not suspend through its
own capability. -/
def HandlerCovers (p : Program) (K : List (Check.Inst × Summary)) : Prop :=
  ∀ h ∈ p.handlers, ∀ sm hi, K.lookup (.handler h.name) = some sm → sm.handler = some hi →
    (∀ cl ∈ h.clauses, SBodyCov K h sm hi (("self" :: cl.params.map (·.name)) ++ cl.cont.toList) cl.body) ∧
    ∀ fb, h.finBody = some fb → SBodyCov K h sm hi ("self" :: h.finallyCap.toList) fb ∧ FinOwn p K h fb

theorem HandlerCovers.body {p : Program} {K : List (Check.Inst × Summary)} (hc : HandlerCovers p K)
    {h : HandlerDecl} (hh : h ∈ p.handlers) {sm : Summary} {hi : HandlerIface}
    (hsm : K.lookup (.handler h.name) = some sm) (hhi : sm.handler = some hi)
    {bd : List String} {e : Expr} (hb : (bd, e) ∈ handlerBodies h) : SBodyCov K h sm hi bd e := by
  obtain ⟨hcl, hfin⟩ := hc h hh sm hi hsm hhi
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨cl, hcl', he⟩ := List.mem_map.mp hb
    cases he
    exact hcl cl hcl'
  · cases hfb : h.finBody with
    | none => rw [hfb] at hb; cases hb
    | some fb =>
      rw [hfb] at hb
      simp only [Option.map_some, Option.toList_some, List.mem_singleton, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact (hfin _ hfb).1

/-- The certificate's bounds of a function against its known summary: an op they list, if the
summary's bound lets it suspend, is one the summary pauses through (`pauseB`). -/
def FnNarrow (p : Program) (C : W2.Cert) (K : List (Check.Inst × Summary)) : Prop :=
  ∀ fd ∈ p.fns, ∃ sm, K.lookup (.body fd.name) = some sm ∧ ∀ (i : Nat) b,
    ((W2.fnSigs p C fd)[i]? = some b ∨ (W2.fnCalls p C fd)[i]? = some b) →
      ∃ bd, sm.bounds[i]? = some bd ∧ ∀ o k, (o, k) ∈ b.kinds →
        (bd.sig.kinds.lookup o).any W2.kindS = true → (i, o) ∈ sm.pauses

theorem findFn_mem {p : Program} {f : String} {fd : FnDecl} (h : findFn p f = some fd) :
    fd ∈ p.fns ∧ fd.name = f :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- An op a call lists, of a capability that serves it suspending, is one the call pauses
through. -/
theorem callLists_pauses {p : Program} {C : W2.Cert} {K : List (Check.Inst × Summary)}
    (hF : FnNarrow p C K) {f o : String} {i : Nat} (hl : CallLists p C f i o)
    {kinds : List (String × Kind)} (hc : ConfK K (.call f i) kinds)
    (hs : (kinds.lookup o).any W2.kindS = true) : pausesK K (.call f i) o := by
  obtain ⟨fd, b, hfd, hb, k, hk⟩ := hl
  obtain ⟨hm, rfl⟩ := findFn_mem hfd
  obtain ⟨sm, hsm, hn⟩ := hF fd hm
  obtain ⟨bd, hbd, hall⟩ := hn i b hb
  exact ⟨sm, hsm, hall o k hk (hc bd (by simp [boundK, hsm, hbd]) o hs)⟩

/-- **A consulted op that suspends where it is consulted** is one the handler's facts pause
through there: a clause performs it or passes the capability to a call that lists it (an S-use),
or supplies the capability to a `with` whose handler, by the same, pauses through it there (the
bound there serves it suspending, R-Bound). -/
theorem consulted_susp {p : Program} {C : W2.Cert} {K : List (Check.Inst × Summary)}
    (hcov : HandlerCovers p K) (hF : FnNarrow p C K)
    (hkn : ∀ h ∈ p.handlers, ∃ sm hi, K.lookup (.handler h.name) = some sm ∧ sm.handler = some hi ∧
      sm.bounds.length = h.caps.length)
    {hn : String} {j : Nat} {o : String} (hc : Consulted p C hn j o) :
    ∀ sm hi, K.lookup (.handler hn) = some sm → sm.handler = some hi → ∀ bd, sm.bounds[j]? = some bd →
      (bd.sig.kinds.lookup o).any W2.kindS = true → pauseAt hi j o = true := by
  induction hc with
  | @use h bdn e j cp o hh hb hcp hx hu =>
    intro sm hi hsm hhi bd hbd hs
    have hsc := hcov.body hh hsm hhi hb
    rcases uses_suses_op e hu with hm | ⟨f, i, hm, hl⟩
    · exact (hsc _ hm hx j cp bd hcp rfl hbd).1 o rfl hs
    · have h1 := hsc _ hm hx j cp bd hcp rfl hbd
      exact h1.1 o (callLists_pauses hF hl h1.2 hs) hs
  | @pass h bdn e j cp hn' j' o hh hb hcp hx hs _ ih =>
    intro sm hi hsm hhi bd hbd hso
    have hsc := hcov.body hh hsm hhi hb
    obtain ⟨hsk, hconf⟩ := hsc _ hs hx j cp bd hcp rfl hbd
    obtain ⟨h', hh', hn'e, hj'⟩ := consulted_handler (by assumption)
    obtain ⟨sm', hi', hsm', hhi', hl'⟩ := hkn h' hh'
    rw [hn'e] at hsm'
    have hj'' : j' < sm'.bounds.length := by rw [hl']; exact hj'
    have hbd' := List.getElem?_eq_getElem hj''
    have hs' := hconf _ (Option.bind_eq_some_iff.mpr ⟨sm', hsm', hbd'⟩) o hso
    exact hsk o ⟨sm', hi', hsm', hhi', ih sm' hi' hsm' hhi' _ hbd' hs'⟩ hso

/-! ## Narrowed pairs -/

/-- `sigs` is `full` without aborting ops the handler does not consult at their index, keeping
the aborting kinds of those it does, possibly without suspending ones (keeping every `linear` op
the facts pause through there), and every aborting lookup. -/
def NarrowOK (N : String → Nat → List String) (hn : String) (hi : HandlerIface)
    (sigs full : List W2.Sig) : Prop :=
  sigs.length = full.length ∧ ∀ (j : Nat) s0 s, full[j]? = some s0 → sigs[j]? = some s →
    NarrowSig s s0 ∧ (∀ o k, pauseAt hi j o = true → s0.kinds.lookup o = some k →
      W2.kindS k = true → W2.kindAb k = false → s.kinds.lookup o = some k) ∧
    ∀ o ∈ N hn j, ∀ ks, s0.kinds.lookup o = some ks → W2.kindAb ks = true → s.kinds.lookup o = some ks

theorem NarrowOK.refl (N : String → Nat → List String) (hn : String) (hi : HandlerIface)
    (sigs : List W2.Sig) : NarrowOK N hn hi sigs sigs := by
  refine ⟨rfl, fun j s0 s h1 h2 => ?_⟩
  rw [h1] at h2; cases h2
  exact ⟨NarrowSig.refl _, fun _ _ _ h _ _ => h, fun _ _ _ h _ => h⟩

theorem NarrowSig.trans {s2 s1 s0 : W2.Sig} (h21 : NarrowSig s2 s1) (h10 : NarrowSig s1 s0) :
    NarrowSig s2 s0 := by
  obtain ⟨⟨k2, f2, rfl, hk2⟩, a21⟩ := h21
  obtain ⟨⟨k1, f1, rfl, hk1⟩, a10⟩ := h10
  refine ⟨⟨fun o => k1 o && k2 o, fun o => f1 o || f2 o, sigOm_sigOm _ _ _ _ _, fun o k hl hf => ?_⟩,
    a21.trans a10⟩
  cases h1 : f1 o
  · cases hab : W2.kindAb k
    · left
      have hf2 : f2 o = true := by simpa [h1] using hf
      rcases hk2 o k (lookup_filter_of hl (by simp [hab, h1])) hf2 with h | h
      · exact h
      · rw [hab] at h; cases h
    · exact .inr rfl
  · exact hk1 o k hl h1

/-- Leaving out more ops the handler does not consult, and no `linear` op its facts pause through
or aborting lookup, keeps a pair narrowed from the same full one. -/
theorem NarrowOK.drop {N : String → Nat → List String} {hn : String} {hi : HandlerIface}
    {sigs sigs' full : List W2.Sig} (h : NarrowOK N hn hi sigs full)
    (hl : sigs'.length = sigs.length)
    (hk : ∀ (j : Nat) s s', sigs[j]? = some s → sigs'[j]? = some s' → NarrowSig s' s)
    (hkl : ∀ (j : Nat) s s', sigs[j]? = some s → sigs'[j]? = some s' → ∀ o k,
      pauseAt hi j o = true → s.kinds.lookup o = some k → W2.kindS k = true → W2.kindAb k = false →
        s'.kinds.lookup o = some k)
    (hn' : ∀ (j : Nat) s s', sigs[j]? = some s → sigs'[j]? = some s' → ∀ o ∈ N hn j, ∀ ks,
      s.kinds.lookup o = some ks → W2.kindAb ks = true → s'.kinds.lookup o = some ks) :
    NarrowOK N hn hi sigs' full := by
  refine ⟨hl.trans h.1, fun j s0 s' h0 h' => ?_⟩
  have hj : j < sigs.length := by
    have := (List.getElem?_eq_some_iff.mp h').1; omega
  have hs := List.getElem?_eq_getElem hj
  obtain ⟨n1, kl1, c1⟩ := h.2 j s0 _ h0 hs
  exact ⟨(hk j _ s' hs h').trans n1,
    fun o k hp hl0 hS hA => hkl j _ s' hs h' o k hp (kl1 o k hp hl0 hS hA) hS hA,
    fun o ho ks hl0 hab => hn' j _ s' hs h' o ho ks (c1 o ho ks hl0 hab) hab⟩

end KW.Refine
