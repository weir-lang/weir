/-
The `with` case: what `check₂` computes of a `with` (`wm_chk_eq`).
-/
module

public import KW.Refine.SimWithMainRun

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- The contexts the aborts that end at a `with` of `c` arrive with. -/
abbrev wOwn (c : String) (arr : List W2.Arr) : List W2.Ctx := (arr.filter (·.cap == c)).map (·.ctx.tail)

/-- The abort points that pass a `with` of `c`. -/
abbrev wPass (c : String) (arr : List W2.Arr) : List W2.Arr := (arr.filter (·.cap != c)).map W2.Arr.tail

/-- The `with`'s type. -/
abbrev wTw (T : Ty) (own : List W2.Ctx) (wty : Ty) : Ty :=
  if T = .never then (if own.isEmpty then .never else wty) else T

section
variable {p : Program}

/-- The entry a `with` binds its capability to under a pair with no loan pairs and no modes
(decision 2483): where there is handler state, the instance entering what its capabilities do,
its op results the pair's; else the handler's signature. -/
def wmE (p : Program) (ce : W2.HCert) (h : HandlerDecl) (cs : List String) (Γ : W2.Ctx) : W2.Entry :=
  if W2.stateful p then
    .inst ⟨W2.handlerSig p h, h.shared, some (Γ.entered (cs.filterMap Γ.lvl)), some ce.results, []⟩
  else .cap (W2.handlerSig p h)

/-- `withEntry` under a pair with no loan pairs and no modes checks nothing (decision 2483). -/
theorem withEntry_nil {ce : W2.HCert} {h : HandlerDecl} {cs : List String} {Γ : W2.Ctx}
    (hM : ce.modes = []) (hL : ce.loans = []) : W2.withEntry p ce h cs Γ = some (wmE p ce h cs Γ) := by
  unfold W2.withEntry wmE
  cases W2.stateful p
  · simp
  · simp [hM, hL, W2.Ctx.modesOk]

/-- What the capabilities named enter is below the context's top, where what an instance reaches
is below it (decision 2483). -/
theorem wm_entered_lt {Γ : W2.Ctx} (hb : KW.Soundness.Ctx.InstBnd Γ) (cs : List String) :
    ∀ m ∈ Γ.entered (cs.filterMap Γ.lvl), m < Γ.length := by
  have hl : ∀ l ∈ cs.filterMap Γ.lvl, l < Γ.length := by
    intro l hl
    obtain ⟨x, -, hx⟩ := List.mem_filterMap.mp hl
    simp only [W2.Ctx.lvl, Option.map_eq_some_iff] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    have := (List.findIdx?_eq_some_iff_getElem.mp hk).1
    omega
  intro m hm
  simp only [W2.Ctx.entered, List.mem_append, List.mem_flatMap] at hm
  rcases hm with hm | ⟨l, hl', hm⟩
  · exact hl m hm
  · split at hm
    · rename_i i hi
      exact Nat.lt_trans (hb l i hi m hm) (hl l hl')
    · cases hm

/-- `wmE` is the handler's signature or an instance at it, reaching what the capability
arguments enter (decision 2483). -/
theorem wmE_cases {ce : W2.HCert} {h : HandlerDecl} {cs : List String} {Γ : W2.Ctx}
    (hb : KW.Soundness.Ctx.InstBnd Γ) :
    wmE p ce h cs Γ = .cap (W2.handlerSig p h) ∨ ∃ i, wmE p ce h cs Γ = .inst i ∧
      i.sig = W2.handlerSig p h ∧ W2.stateful p = true ∧
      ∀ m ∈ i.reach.getD [], m < Γ.length ∧ m ∈ Γ.entered (cs.filterMap Γ.lvl) := by
  unfold wmE
  cases hs : W2.stateful p
  · exact .inl rfl
  · exact .inr ⟨_, rfl, rfl, rfl, fun m hm => ⟨wm_entered_lt hb cs m hm, hm⟩⟩

/-- `finArrs` is the identity on records of `LocNode` borrows holding no variant a use may enter
(`finUse_loc`). -/
theorem wm_finArrs_loc {hd : HandlerDecl} {caps : List String} :
    ∀ {rs : List W2.Arr}, (∀ r ∈ rs, ImmCtxP LocNode r.ctx) →
      (∀ r ∈ rs, VarOut r.ctx (r.ctx.entered (caps.filterMap r.ctx.lvl)) []) →
      (∀ r ∈ rs, r.ctx.reentryOk p (r.ctx.entered (caps.filterMap r.ctx.lvl)) = true) →
      W2.finArrs p hd caps rs = some rs
  | [], _, _, _ => rfl
  | r :: rs, hr, hv, hre => by
    simp only [W2.finArrs, finUse_loc (hs := []) (hr r List.mem_cons_self) (fun _ h => nomatch h)
        (hv r List.mem_cons_self) (hre r List.mem_cons_self),
      wm_finArrs_loc (fun r' h' => hr r' (List.mem_cons_of_mem _ h'))
        (fun r' h' => hv r' (List.mem_cons_of_mem _ h')) (fun r' h' => hre r' (List.mem_cons_of_mem _ h'))]

/-- check₂'s `with` past its arguments: from the context `Γ0` they leave, the capability bound,
the body checked, the aborts to it joined, `finally`'s uses, its abort points (the arguments' come
first). -/
def wmTail (p : Program) (C : W2.Cert) (h : HandlerDecl) (ce : W2.HCert) (caps : List String)
    (c : String) (body : Expr) (Γ0 : W2.Ctx) : Option W2.Out :=
  match W2.withEntry p ce h caps Γ0 with
  | none => none
  | some we =>
  match W2.chk p C ((c, we) :: Γ0) body with
  | some ⟨T, _ :: Γb, arr, bos⟩ =>
    let wty := ce.wty
    let own := (arr.filter (·.cap == c)).map (·.ctx.tail)
    let pass := (arr.filter (·.cap != c)).map W2.Arr.tail
    let esc := W2.withEscs h ce caps c arr
    let finAb := h.finBody.isSome && ce.finAb
    let Tw := if T = .never then (if own.isEmpty then .never else wty) else T
    let joined := if T = .never then
        (match own with
         | [] => some Γb
         | L :: Ls => W2.joinAll p L Ls)
      else W2.joinAll p Γb own
    match joined with
    | none => none
    | some Γj =>
      match W2.finUse p h caps (W2.Ctx.prune Γj) (W2.tyOs T bos), W2.finArrs p h caps (pass ++ esc) with
      | some Γa, some pe =>
        let fin := if finAb && decide (Tw ≠ .never) then
          W2.escArrs (W2.finOps ce.finEscs) caps Γa else []
        if T ≠ .never ∧ wty ≠ .never ∧ T ≠ wty then none
        else if W2.Ctx.reachesFrom Γb Γb.length (W2.tyOs T bos) then none
        else if !(esc ++ fin).all (fun r => r.ctx.abortFreeTo p r.cap) then none
        else if finAb && (!(pass ++ esc).isEmpty || (Tw ≠ .never && W2.md p Tw)) then none
        else some ⟨Tw, Γa, pe ++ fin, W2.tyOs T bos⟩
      | _, _ => none
  | _ => none

/-- `chk` of a `with` whose arguments complete: its tail, the arguments' abort points first. -/
theorem wm_chk_args {p : Program} {C : W2.Cert} {Γ Γ0 : W2.Ctx} {l : Nat} {c hn : String}
    {caps : List String} {args : List Expr} {body : Expr} {h : HandlerDecl} {sigs : List W2.Sig}
    {ce : W2.HCert} {aarr : List W2.Arr} {aos : List W2.Node}
    (hf : findHandler p hn = some h) (hcs : W2.capSigs Γ caps = some sigs)
    (hfc : W2.findCert C hn sigs = some ce) (hlen : h.caps.length = caps.length)
    (ha : W2.chkArgs p C Γ [] (h.fields.map (·.ty)) args = some (Γ0, aarr, false, aos)) :
    W2.chk p C Γ (.with_ l c hn caps args body) =
      (wmTail p C h ce caps c body Γ0).map fun o => { o with arr := aarr ++ o.arr } := by
  simp only [W2.chk, hf, hcs, hfc, hlen, if_true, ha, Bool.false_eq_true, if_false]
  unfold wmTail
  split
  · rename_i heq; simp only [heq]; rfl
  rename_i we heq
  simp only [heq]
  split
  · rename_i T x Γb arr bos heq2
    simp only [heq2]
    generalize List.map (fun x : W2.Arr => List.tail x.ctx) (List.filter (fun x => x.cap == c) arr) = own
    cases own <;> dsimp only
    all_goals
      split
      · rename_i heq3; simp only [heq3]; rfl
      rename_i Γj heq3
      simp only [heq3]
      rcases hfu : W2.finUse p h caps Γj.prune (W2.tyOs T bos) with _ | Γa <;>
        rcases hfa : W2.finArrs p h caps
          (List.map W2.Arr.tail (List.filter (fun x => x.cap != c) arr) ++ W2.withEscs h ce caps c arr)
          with _ | pe <;> simp only <;> try rfl
      simp only [apply_ite (Option.map (fun o : W2.Out => { o with arr := aarr ++ o.arr })),
        Option.map_none, Option.map_some, List.append_assoc]
  · rename_i hn
    split
    · rename_i T x Γb arr bos heq2; exact absurd heq2 (hn T x Γb arr bos)
    · rfl

/-- `chk` of a `with` whose arguments end the path: `!`, their abort points. -/
theorem wm_chk_args_dead {p : Program} {C : W2.Cert} {Γ Γ0 : W2.Ctx} {l : Nat} {c hn : String}
    {caps : List String} {args : List Expr} {body : Expr} {h : HandlerDecl} {sigs : List W2.Sig}
    {ce : W2.HCert} {aarr : List W2.Arr} {aos : List W2.Node}
    (hf : findHandler p hn = some h) (hcs : W2.capSigs Γ caps = some sigs)
    (hfc : W2.findCert C hn sigs = some ce) (hlen : h.caps.length = caps.length)
    (ha : W2.chkArgs p C Γ [] (h.fields.map (·.ty)) args = some (Γ0, aarr, true, aos)) :
    W2.chk p C Γ (.with_ l c hn caps args body) = some ⟨.never, Γ0, aarr, []⟩ := by
  simp only [W2.chk, hf, hcs, hfc, hlen, if_true, ha]

/-- `check₂`'s `with` past its arguments, from its parts (W₂ entries, immortal borrows and
instances only; the capability bound to `we`, what `withEntry` gives, decision 2483): its context
the join `Γa` pruned. -/
theorem wm_tail_eq {C : W2.Cert} {Γ : W2.Ctx} {c : String} {cs : List String}
    {body : Expr} {h : HandlerDecl} {ce : W2.HCert} {T : Ty} {e : W2.Entry}
    {Γb Γa : W2.Ctx} {arr : List W2.Arr} {bos : List W2.Node} {we : W2.Entry}
    (hwe : W2.withEntry p ce h cs Γ = some we)
    (hbl : ∀ n ∈ W2.tyOs T bos, LocNode n)
    (hrf : Γb.reachesFrom Γb.length (W2.tyOs T bos) = false)
    (hoa : ImmCtxP LocNode Γa.prune)
    (hor : ∀ r ∈ wPass c arr ++ W2.withEscs h ce cs c arr, ImmCtxP LocNode r.ctx)
    (hvo : VarOut Γa.prune (Γa.prune.entered (cs.filterMap Γa.prune.lvl)) (W2.tyOs T bos))
    (hreA : Γa.prune.reentryOk p (Γa.prune.entered (cs.filterMap Γa.prune.lvl)) = true)
    (hvr : ∀ r ∈ wPass c arr ++ W2.withEscs h ce cs c arr,
      VarOut r.ctx (r.ctx.entered (cs.filterMap r.ctx.lvl)) [])
    (hrer : ∀ r ∈ wPass c arr ++ W2.withEscs h ce cs c arr,
      r.ctx.reentryOk p (r.ctx.entered (cs.filterMap r.ctx.lvl)) = true)
    (hb : W2.chk p C ((c, we) :: Γ) body = some ⟨T, (c, e) :: Γb, arr, bos⟩)
    (hj : (T ≠ .never ∧ W2.joinAll p Γb (wOwn c arr) = some Γa) ∨
      (T = .never ∧ wOwn c arr = [] ∧ Γa = Γb) ∨
      (T = .never ∧ ∃ L Ls, wOwn c arr = L :: Ls ∧ W2.joinAll p L Ls = some Γa))
    (h1 : ¬ (T ≠ .never ∧ ce.wty ≠ .never ∧ T ≠ ce.wty))
    (h2 : (W2.withEscs h ce cs c arr ++
      (if (h.finBody.isSome && ce.finAb && decide (wTw T (wOwn c arr) ce.wty ≠ .never)) = true then
        W2.escArrs (W2.finOps ce.finEscs) cs Γa.prune else [])).all
          (fun r => r.ctx.abortFreeTo p r.cap) = true)
    (h3 : (h.finBody.isSome && ce.finAb &&
      (!(wPass c arr ++ W2.withEscs h ce cs c arr).isEmpty ||
        (decide (wTw T (wOwn c arr) ce.wty ≠ .never) && W2.md p (wTw T (wOwn c arr) ce.wty)))) = false) :
    wmTail p C h ce cs c body Γ = some ⟨wTw T (wOwn c arr) ce.wty, Γa.prune,
      wPass c arr ++ W2.withEscs h ce cs c arr ++
      (if (h.finBody.isSome && ce.finAb && decide (wTw T (wOwn c arr) ce.wty ≠ .never)) = true then
        W2.escArrs (W2.finOps ce.finEscs) cs Γa.prune else []), W2.tyOs T bos⟩ := by
  unfold wmTail
  simp only [hwe, hb]
  simp only [wOwn] at hj
  split
  · rename_i hn
    exfalso
    rcases hj with ⟨hT, hj⟩ | ⟨hT, ho, rfl⟩ | ⟨hT, L, Ls, ho, hj⟩
    · simp only [hT, if_false, hj] at hn; cases hn
    · simp only [hT, if_true, ho] at hn; cases hn
    · simp only [hT, if_true, ho, hj] at hn; cases hn
  rename_i Γa' hΓa
  obtain rfl : Γa' = Γa := by
    rcases hj with ⟨hT, hj⟩ | ⟨hT, ho, rfl⟩ | ⟨hT, L, Ls, ho, hj⟩
    · simp only [hT, if_false, hj, Option.some.injEq] at hΓa; exact hΓa.symm
    · simp only [hT, if_true, ho, Option.some.injEq] at hΓa; exact hΓa.symm
    · simp only [hT, if_true, ho, hj, Option.some.injEq] at hΓa; exact hΓa.symm
  simp only [wOwn, wPass, wTw] at h2 h3 hor hvr hrer ⊢
  simp only [finUse_loc hoa hbl hvo hreA, wm_finArrs_loc hor hvr hrer, hrf]
  rw [if_neg h1]
  simp only [Bool.false_eq_true, ite_false]
  rw [if_neg (by rw [h2]; decide), if_neg (by rw [h3]; decide)]

/-- `check₂` of a `with` of no arguments (its handler has no fields): its tail. -/
theorem wm_chk_eq {C : W2.Cert} {Γ : W2.Ctx} {l : Nat} {c hn : String} {cs : List String}
    {body : Expr} {h : HandlerDecl} {sigs : List W2.Sig} {ce : W2.HCert} {T : Ty} {e : W2.Entry}
    {Γb Γa : W2.Ctx} {arr : List W2.Arr} {bos : List W2.Node} {we : W2.Entry}
    (hwe : W2.withEntry p ce h cs Γ = some we) (hfl : h.fields = [])
    (hbl : ∀ n ∈ W2.tyOs T bos, LocNode n)
    (hrf : Γb.reachesFrom Γb.length (W2.tyOs T bos) = false)
    (hoa : ImmCtxP LocNode Γa.prune)
    (hor : ∀ r ∈ wPass c arr ++ W2.withEscs h ce cs c arr, ImmCtxP LocNode r.ctx)
    (hvo : VarOut Γa.prune (Γa.prune.entered (cs.filterMap Γa.prune.lvl)) (W2.tyOs T bos))
    (hreA : Γa.prune.reentryOk p (Γa.prune.entered (cs.filterMap Γa.prune.lvl)) = true)
    (hvr : ∀ r ∈ wPass c arr ++ W2.withEscs h ce cs c arr,
      VarOut r.ctx (r.ctx.entered (cs.filterMap r.ctx.lvl)) [])
    (hrer : ∀ r ∈ wPass c arr ++ W2.withEscs h ce cs c arr,
      r.ctx.reentryOk p (r.ctx.entered (cs.filterMap r.ctx.lvl)) = true)
    (hf : findHandler p hn = some h) (hcs : W2.capSigs Γ cs = some sigs)
    (hfc : W2.findCert C hn sigs = some ce) (hlen : h.caps.length = cs.length)
    (hb : W2.chk p C ((c, we) :: Γ) body = some ⟨T, (c, e) :: Γb, arr, bos⟩)
    (hj : (T ≠ .never ∧ W2.joinAll p Γb (wOwn c arr) = some Γa) ∨
      (T = .never ∧ wOwn c arr = [] ∧ Γa = Γb) ∨
      (T = .never ∧ ∃ L Ls, wOwn c arr = L :: Ls ∧ W2.joinAll p L Ls = some Γa))
    (h1 : ¬ (T ≠ .never ∧ ce.wty ≠ .never ∧ T ≠ ce.wty))
    (h2 : (W2.withEscs h ce cs c arr ++
      (if (h.finBody.isSome && ce.finAb && decide (wTw T (wOwn c arr) ce.wty ≠ .never)) = true then
        W2.escArrs (W2.finOps ce.finEscs) cs Γa.prune else [])).all
          (fun r => r.ctx.abortFreeTo p r.cap) = true)
    (h3 : (h.finBody.isSome && ce.finAb &&
      (!(wPass c arr ++ W2.withEscs h ce cs c arr).isEmpty ||
        (decide (wTw T (wOwn c arr) ce.wty ≠ .never) && W2.md p (wTw T (wOwn c arr) ce.wty)))) = false) :
    W2.chk p C Γ (.with_ l c hn cs [] body) = some ⟨wTw T (wOwn c arr) ce.wty, Γa.prune,
      wPass c arr ++ W2.withEscs h ce cs c arr ++
      (if (h.finBody.isSome && ce.finAb && decide (wTw T (wOwn c arr) ce.wty ≠ .never)) = true then
        W2.escArrs (W2.finOps ce.finEscs) cs Γa.prune else []), W2.tyOs T bos⟩ := by
  rw [wm_chk_args (Γ0 := Γ) (aarr := []) hf hcs hfc hlen (aos := []) (by simp [hfl, W2.chkArgs]),
    wm_tail_eq hwe hbl hrf hoa hor hvo hreA hvr hrer hb hj h1 h2 h3]
  simp

end

end KW.Refine
