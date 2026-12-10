/-
Kernel W₄: W₃ plus handler state and shared borrows (core.md §9 "Next", `wf_step_loan`; design:
docs/research/w4-kernel.md). Its checker is `check₂` (KW/W2.lean), which takes W₄'s rules; this
file holds its syntax `inW4k` and the fragment `inW4` ⊆ `inW4k` its soundness proof is about
(`w4_sound`), reached through the step predicates below, and the side conditions of the
refinement on W₄ (`W4Side`).

W₄ is W₃ plus `&place`, `*place`, assignment (to a local, to `self.f`, and to `*b` through a
`match &mut` binder), handler fields of W₂ types initialised by `with` arguments, `shared`
handlers, `&T` types (nested included) in locals, parameters, results and op signatures, and
by-borrow `match`. Still out: queues and their built-ins, non-tail `resume`/`cancel`, handler
fields of borrow type, drop glue with capabilities.
-/
module

public import KW.W3

@[expose] public section

namespace KW.W4

open KW.W2

/-! ## The sub-fragment, syntactically -/

/-- The types W₄ locals have: W₂'s and shared borrows of them. -/
def tyW4 : Ty → Bool
  | .ref u => tyW4 u
  | t => tyW2 t

/-- The types W₄ results have: a local's, or `!`. -/
def retW4 (t : Ty) : Bool := t == .never || tyW4 t

theorem tyW4_of_tyW2 {t : Ty} (h : tyW2 t = true) : tyW4 t = true := by
  cases t <;> simp_all [tyW2, tyW4]

theorem annW4 {ann : Option Ty} (h : ann.all tyW2 = true) : ann.all tyW4 = true := by
  cases ann <;> simp_all [tyW4_of_tyW2]

theorem retW4_of_retW2 {t : Ty} (h : retW2 t = true) : retW4 t = true := by
  simp only [retW2, retW4, Bool.or_eq_true] at h ⊢
  exact h.imp id tyW4_of_tyW2

mutual
def exprInW4 : Expr → Bool
  | .unit _ | .int .. | .bool .. | .str .. | .coin _ | .read .. | .structLit .. => true
  | .destroy .. | .discard .. | .forget .. | .borrow .. => true
  -- decision 8120: `&mut x` of a local
  | .borrowMut _ (.var _) => true
  | .assign _ _ e => exprInW4 e
  | .let_ _ _ ann a b => ann.all tyW4 && exprInW4 a && exprInW4 b
  | .seq _ a b | .bin _ _ a b | .onAbort _ a b => exprInW4 a && exprInW4 b
  | .if_ _ c t e => exprInW4 c && exprInW4 t && exprInW4 e
  | .event _ e | .abort _ e => exprInW4 e
  | .call _ _ _ _ args | .perform _ _ _ args => exprsInW4 args
  | .with_ _ _ _ _ args body => exprsInW4 args && exprInW4 body
  | .variant _ _ _ args => exprsInW4 args
  | .fieldLit _ _ fs args => !fs.isEmpty && exprsInW4 args
  | .match_ _ none x pats bodies => (pats.length == bodies.length) && exprInW4 x && exprsInW4 bodies
  | .match_ _ (some _) (.read _ _) pats bodies => (pats.length == bodies.length) && exprsInW4 bodies
  | _ => false
def exprsInW4 : List Expr → Bool
  | [] => true
  | e :: es => exprInW4 e && exprsInW4 es
end

mutual
theorem exprInW4_of_w2 : ∀ e : Expr, exprInW2 e = true → exprInW4 e = true
  | .let_ _ _ ann a b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [exprInW4, Bool.and_eq_true]
    exact ⟨⟨annW4 h.1.1, exprInW4_of_w2 a h.1.2⟩, exprInW4_of_w2 b h.2⟩
  | .seq _ a b, h | .bin _ _ a b, h | .onAbort _ a b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [exprInW4, exprInW4_of_w2 a h.1, exprInW4_of_w2 b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [exprInW4, exprInW4_of_w2 c h.1.1, exprInW4_of_w2 t h.1.2, exprInW4_of_w2 e h.2,
      Bool.and_self]
  | .event _ e, h | .abort _ e, h => by
    simp only [exprInW2] at h; simp only [exprInW4, exprInW4_of_w2 e h]
  | .call _ _ _ _ args, h => by
    simp only [exprInW2, Bool.and_eq_true] at h; simp only [exprInW4, exprsInW4_of_w2 args h.2]
  | .perform _ _ _ args, h | .variant _ _ _ args, h => by
    simp only [exprInW2] at h; simp only [exprInW4, exprsInW4_of_w2 args h]
  | .with_ _ _ _ _ args body, h => by
    simp only [exprInW2, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, hb⟩ := h
    simp only [exprInW4, exprsInW4, exprInW4_of_w2 body hb, Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [exprInW4, h.1.1, exprInW4_of_w2 x h.1.2, exprsInW4_of_w2 bodies h.2, Bool.and_self]
  | .match_ _ (some _) .., h | .resume .., h | .cancel .., h | .assign .., h | .borrow .., h
  | .destroyCaps .., h | .queue _, h | .push .., h | .pop .., h | .dropEmpty .., h => by
    simp [exprInW2] at h
  | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .coin _, _ | .read .., _
  | .structLit .., _ | .destroy .., _ | .discard .., _ | .forget .., _ => rfl
theorem exprsInW4_of_w2 : ∀ es : List Expr, exprsInW2 es = true → exprsInW4 es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [exprsInW2, Bool.and_eq_true] at h
    simp only [exprsInW4, exprInW4_of_w2 e h.1, exprsInW4_of_w2 es h.2, Bool.and_self]
end

mutual
/-- A body in tail position of a `linear`/`once` clause (`W3.tailInW3` over W₄ code): `resume
k(v)` and `cancel k` may end it, through `let`, `;`, `if` and the arms of either `match`. -/
def tailInW4 (k : String) : Expr → Bool
  | .resume _ k' v => k' == k && exprInW4 v
  | .cancel _ k' => k' == k
  | .let_ _ x ann a b => x != k && ann.all tyW4 && exprInW4 a && tailInW4 k b
  | .seq _ a b => exprInW4 a && tailInW4 k b
  | .if_ _ c t e => exprInW4 c && tailInW4 k t && tailInW4 k e
  | .match_ _ none x pats bodies =>
    pats.length == bodies.length && exprInW4 x &&
      pats.all (fun pat => !pat.binders.any (·.1 == k)) && tailsInW4 k bodies
  | .match_ _ (some _) (.read _ _) pats bodies =>
    pats.length == bodies.length &&
      pats.all (fun pat => !pat.binders.any (·.1 == k)) && tailsInW4 k bodies
  | e => exprInW4 e
def tailsInW4 (k : String) : List Expr → Bool
  | [] => true
  | e :: es => tailInW4 k e && tailsInW4 k es
end

mutual
theorem tailInW4_of_w3 (k : String) : ∀ e : Expr, W3.tailInW3 k e = true → tailInW4 k e = true
  | .resume _ _ v, h => by
    simp only [W3.tailInW3, Bool.and_eq_true] at h
    simp only [tailInW4, h.1, exprInW4_of_w2 v h.2, Bool.and_self]
  | .cancel .., h => by simpa [W3.tailInW3, tailInW4] using h
  | .let_ _ _ ann a b, h => by
    simp only [W3.tailInW3, Bool.and_eq_true] at h
    simp only [tailInW4, Bool.and_eq_true]
    exact ⟨⟨⟨h.1.1.1, annW4 h.1.1.2⟩, exprInW4_of_w2 a h.1.2⟩,
      tailInW4_of_w3 k b h.2⟩
  | .seq _ a b, h => by
    simp only [W3.tailInW3, Bool.and_eq_true] at h
    simp only [tailInW4, exprInW4_of_w2 a h.1, tailInW4_of_w3 k b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [W3.tailInW3, Bool.and_eq_true] at h
    simp only [tailInW4, exprInW4_of_w2 c h.1.1, tailInW4_of_w3 k t h.1.2, tailInW4_of_w3 k e h.2,
      Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [W3.tailInW3, Bool.and_eq_true] at h
    simp only [tailInW4, h.1.1.1, exprInW4_of_w2 x h.1.1.2, h.1.2, tailsInW4_of_w3 k bodies h.2,
      Bool.and_self]
  | .match_ _ (some _) .., h => by simp [W3.tailInW3, exprInW2] at h
  | .unit _, h | .int .., h | .bool .., h | .str .., h | .read .., h | .bin .., h
  | .structLit .., h | .destroy .., h | .destroyCaps .., h | .discard .., h | .forget .., h
  | .borrow .., h | .assign .., h | .call .., h | .perform .., h | .with_ .., h | .variant .., h
  | .onAbort .., h | .abort .., h | .coin _, h | .event .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h => by
    simp only [W3.tailInW3] at h; simp only [tailInW4]; exact exprInW4_of_w2 _ h
theorem tailsInW4_of_w3 (k : String) : ∀ es : List Expr, W3.tailsInW3 k es = true →
    tailsInW4 k es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [W3.tailsInW3, Bool.and_eq_true] at h
    simp only [tailsInW4, tailInW4_of_w3 k e h.1, tailsInW4_of_w3 k es h.2, Bool.and_self]
end

/-- A W₄ handler: fields of W₂ types (no borrow, `Cont` or `Queue`), `shared` allowed; clauses
as W₃'s, over W₄ code and parameter types. -/
def handlerInW4 (h : HandlerDecl) : Bool :=
  h.fields.all (tyW2 ·.ty) &&
    h.clauses.all (fun cl => cl.params.all (tyW4 ·.ty) &&
      match cl.cont with
      | some k => kindS cl.kind && k != "self" && !cl.params.any (·.name == k) && tailInW4 k cl.body
      | none => !kindS cl.kind && exprInW4 cl.body) &&
    h.finBody.all exprInW4

theorem handlerInW4_of_w3 {h : HandlerDecl} (hh : W3.handlerInW3 h = true) :
    handlerInW4 h = true := by
  simp only [W3.handlerInW3, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_iff] at hh
  obtain ⟨⟨⟨-, hf⟩, hcl⟩, hfin⟩ := hh
  simp only [handlerInW4, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun x hx => by simp [hf] at hx, fun cl hc => ?_⟩, ?_⟩
  · obtain ⟨hp, hb⟩ := hcl cl hc
    refine ⟨fun q hq => tyW4_of_tyW2 (hp q hq), ?_⟩
    revert hb
    cases cl.cont with
    | some k =>
      simp only [Bool.and_eq_true]
      exact fun hb => ⟨hb.1, tailInW4_of_w3 k _ hb.2⟩
    | none =>
      simp only [Bool.and_eq_true]
      exact fun hb => ⟨hb.1, exprInW4_of_w2 _ hb.2⟩
  · revert hfin; cases h.finBody <;> simp; exact exprInW4_of_w2 _

/-- A struct of F1, fields as plain data (cert-reach.md §3): `WR.structInWR`'s field conditions
without its glue clause. Distinct field names, fields of W₂ types, copy fields in a bitcopy struct,
no linear field, and a linear struct holds nothing that must be destroyed, nor does one that need
not be destroyed (`md`; per level, so that no proof unfolds `heldAny`'s fuel). A struct with fields
has no drop glue: glue on an `fobj` runs with `self` a cell holding the object `dropBody` holds
too, which the object invariant (`ObjInv`, `heldObjs`) counts twice (decision 9965). -/
def fieldsF (p : Program) (s : StructDecl) : Bool :=
  decide (s.fields.map (·.name)).Nodup && s.fields.all (tyW2 ·.ty) &&
    (!s.copy || s.fields.all (fun f => match f.ty with
      | .unit | .int | .bool | .str => true
      | .struct n => bitcopy p n
      | _ => false)) &&
    s.fields.all (fun f => destrTy p f.ty != .linear) &&
    (s.destr != .linear || s.fields.all (fun f => !md p f.ty)) &&
    (md p (.struct s.name) || s.fields.all (fun f => !md p f.ty)) &&
    (s.fields.isEmpty || s.drop.isNone)

/-- Kernel W₄ syntax: `W3.inW3`'s shape with W₄ code, types and handlers (w4-kernel.md §1). The
proved fragment `inW4` (end of this file) is inside it (`inW4k_of_inW4`). -/
def inW4k (p : Program) : Bool :=
  p.fns.all (fun fd => exprInW4 fd.body && fd.params.all (tyW4 ·.ty) && retW4 fd.ret) &&
    (p.structs.all fun s => s.dropCaps.isEmpty && fieldsF p s && s.drop.all exprInW4) &&
    p.handlers.all handlerInW4 &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW4 ·.ty) && retW4 od.ret) &&
    p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)

private theorem fieldsF_of_bare (p : Program) {s : StructDecl} (h : s.bare = true) :
    (s.dropCaps.isEmpty && fieldsF p s) = true := by
  simp [fieldsF, StructDecl.bare_caps h, StructDecl.bare_fields h]

theorem inW4k_of_inW3 {p : Program} (h : W3.inW3 p = true) : inW4k p = true := by
  simp only [W3.inW3, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩ := h
  simp only [inW4k, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨fun fd hfd => ?_, fun s hs => ?_⟩, fun h hh' => handlerInW4_of_w3 (hh h hh')⟩,
    fun ed hed od hod => ?_⟩, hen⟩
  · obtain ⟨⟨hb, hp⟩, hr⟩ := hfn fd hfd
    exact ⟨⟨exprInW4_of_w2 _ hb, fun q hq => tyW4_of_tyW2 (hp q hq)⟩, retW4_of_retW2 hr⟩
  · obtain ⟨hc, hd⟩ := hst s hs
    have hf := fieldsF_of_bare p hc
    simp only [Bool.and_eq_true] at hf
    refine ⟨hf, ?_⟩
    revert hd; cases s.drop <;> simp; exact exprInW4_of_w2 _
  · obtain ⟨hp, hr⟩ := heff ed hed od hod
    exact ⟨fun q hq => tyW4_of_tyW2 (hp q hq), retW4_of_retW2 hr⟩

/-! ## Without borrows (w4-kernel.md §7, step 4)

The soundness proof reaches W₄ in steps. Step 4 covers handler state without borrows: `inW4s` is
`inW4k` without `&place`, by-borrow `match` and borrow types. Reads of `*q` and writes through a
borrow need a borrow local, which such a program never binds, so they need no exclusion here. -/

mutual
def exprInW4s : Expr → Bool
  | .unit _ | .int .. | .bool .. | .str .. | .coin _ | .read .. | .structLit .. => true
  | .destroy .. | .discard .. | .forget .. => true
  | .assign _ _ e => exprInW4s e
  | .let_ _ _ ann a b => ann.all tyW2 && exprInW4s a && exprInW4s b
  | .seq _ a b | .bin _ _ a b | .onAbort _ a b => exprInW4s a && exprInW4s b
  | .if_ _ c t e => exprInW4s c && exprInW4s t && exprInW4s e
  | .event _ e | .abort _ e => exprInW4s e
  | .call _ _ _ _ args | .perform _ _ _ args => exprsInW4s args
  | .with_ _ _ _ _ args body => exprsInW4s args && exprInW4s body
  | .variant _ _ _ args => exprsInW4s args
  | .match_ _ none x pats bodies =>
    (pats.length == bodies.length) && exprInW4s x && exprsInW4s bodies
  | _ => false
def exprsInW4s : List Expr → Bool
  | [] => true
  | e :: es => exprInW4s e && exprsInW4s es
end

mutual
/-- `tailInW4` over `exprInW4s`, without by-borrow `match`. -/
def tailInW4s (k : String) : Expr → Bool
  | .resume _ k' v => k' == k && exprInW4s v
  | .cancel _ k' => k' == k
  | .let_ _ x ann a b => x != k && ann.all tyW2 && exprInW4s a && tailInW4s k b
  | .seq _ a b => exprInW4s a && tailInW4s k b
  | .if_ _ c t e => exprInW4s c && tailInW4s k t && tailInW4s k e
  | .match_ _ none x pats bodies =>
    pats.length == bodies.length && exprInW4s x &&
      pats.all (fun pat => !pat.binders.any (·.1 == k)) && tailsInW4s k bodies
  | e => exprInW4s e
def tailsInW4s (k : String) : List Expr → Bool
  | [] => true
  | e :: es => tailInW4s k e && tailsInW4s k es
end

/-- A W₄ handler without borrows: fields and clause parameters of W₂ types, `shared` allowed. -/
def handlerInW4s (h : HandlerDecl) : Bool :=
  h.fields.all (tyW2 ·.ty) &&
    h.clauses.all (fun cl => cl.params.all (tyW2 ·.ty) &&
      match cl.cont with
      | some k => kindS cl.kind && k != "self" && !cl.params.any (·.name == k) && tailInW4s k cl.body
      | none => !kindS cl.kind && exprInW4s cl.body) &&
    h.finBody.all exprInW4s

/-- Kernel W₄ without borrows: `W3.inW3`'s shape with `exprInW4s` code and `handlerInW4s`
handlers; every type a W₂ one. -/
def inW4s (p : Program) : Bool :=
  p.fns.all (fun fd => exprInW4s fd.body && fd.params.all (tyW2 ·.ty) && retW2 fd.ret) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4s) &&
    p.handlers.all handlerInW4s &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW2 ·.ty) && retW2 od.ret) &&
    p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)

mutual
theorem exprInW4s_of_w2 : ∀ e : Expr, exprInW2 e = true → exprInW4s e = true
  | .let_ _ _ ann a b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [exprInW4s, Bool.and_eq_true]
    exact ⟨⟨h.1.1, exprInW4s_of_w2 a h.1.2⟩, exprInW4s_of_w2 b h.2⟩
  | .seq _ a b, h | .bin _ _ a b, h | .onAbort _ a b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [exprInW4s, exprInW4s_of_w2 a h.1, exprInW4s_of_w2 b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [exprInW4s, exprInW4s_of_w2 c h.1.1, exprInW4s_of_w2 t h.1.2, exprInW4s_of_w2 e h.2,
      Bool.and_self]
  | .event _ e, h | .abort _ e, h => by
    simp only [exprInW2] at h; simp only [exprInW4s, exprInW4s_of_w2 e h]
  | .call _ _ _ _ args, h => by
    simp only [exprInW2, Bool.and_eq_true] at h; simp only [exprInW4s, exprsInW4s_of_w2 args h.2]
  | .perform _ _ _ args, h | .variant _ _ _ args, h => by
    simp only [exprInW2] at h; simp only [exprInW4s, exprsInW4s_of_w2 args h]
  | .with_ _ _ _ _ args body, h => by
    simp only [exprInW2, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, hb⟩ := h
    simp only [exprInW4s, exprsInW4s, exprInW4s_of_w2 body hb, Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [exprInW4s, h.1.1, exprInW4s_of_w2 x h.1.2, exprsInW4s_of_w2 bodies h.2,
      Bool.and_self]
  | .match_ _ (some _) .., h | .resume .., h | .cancel .., h | .assign .., h | .borrow .., h
  | .destroyCaps .., h | .queue _, h | .push .., h | .pop .., h | .dropEmpty .., h => by
    simp [exprInW2] at h
  | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .coin _, _ | .read .., _
  | .structLit .., _ | .destroy .., _ | .discard .., _ | .forget .., _ => rfl
theorem exprsInW4s_of_w2 : ∀ es : List Expr, exprsInW2 es = true → exprsInW4s es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [exprsInW2, Bool.and_eq_true] at h
    simp only [exprsInW4s, exprInW4s_of_w2 e h.1, exprsInW4s_of_w2 es h.2, Bool.and_self]
end

mutual
theorem tailInW4s_of_w3 (k : String) : ∀ e : Expr, W3.tailInW3 k e = true → tailInW4s k e = true
  | .resume _ _ v, h => by
    simp only [W3.tailInW3, Bool.and_eq_true] at h
    simp only [tailInW4s, h.1, exprInW4s_of_w2 v h.2, Bool.and_self]
  | .cancel .., h => by simpa [W3.tailInW3, tailInW4s] using h
  | .let_ _ _ ann a b, h => by
    simp only [W3.tailInW3, Bool.and_eq_true] at h
    simp only [tailInW4s, Bool.and_eq_true]
    exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, exprInW4s_of_w2 a h.1.2⟩, tailInW4s_of_w3 k b h.2⟩
  | .seq _ a b, h => by
    simp only [W3.tailInW3, Bool.and_eq_true] at h
    simp only [tailInW4s, exprInW4s_of_w2 a h.1, tailInW4s_of_w3 k b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [W3.tailInW3, Bool.and_eq_true] at h
    simp only [tailInW4s, exprInW4s_of_w2 c h.1.1, tailInW4s_of_w3 k t h.1.2,
      tailInW4s_of_w3 k e h.2, Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [W3.tailInW3, Bool.and_eq_true] at h
    simp only [tailInW4s, h.1.1.1, exprInW4s_of_w2 x h.1.1.2, h.1.2,
      tailsInW4s_of_w3 k bodies h.2, Bool.and_self]
  | .match_ _ (some _) .., h => by simp [W3.tailInW3, exprInW2] at h
  | .unit _, h | .int .., h | .bool .., h | .str .., h | .read .., h | .bin .., h
  | .structLit .., h | .destroy .., h | .destroyCaps .., h | .discard .., h | .forget .., h
  | .borrow .., h | .assign .., h | .call .., h | .perform .., h | .with_ .., h | .variant .., h
  | .onAbort .., h | .abort .., h | .coin _, h | .event .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h => by
    simp only [W3.tailInW3] at h; simp only [tailInW4s]; exact exprInW4s_of_w2 _ h
theorem tailsInW4s_of_w3 (k : String) : ∀ es : List Expr, W3.tailsInW3 k es = true →
    tailsInW4s k es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [W3.tailsInW3, Bool.and_eq_true] at h
    simp only [tailsInW4s, tailInW4s_of_w3 k e h.1, tailsInW4s_of_w3 k es h.2, Bool.and_self]
end

theorem handlerInW4s_of_w3 {h : HandlerDecl} (hh : W3.handlerInW3 h = true) :
    handlerInW4s h = true := by
  simp only [W3.handlerInW3, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_iff] at hh
  obtain ⟨⟨⟨-, hf⟩, hcl⟩, hfin⟩ := hh
  simp only [handlerInW4s, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun x hx => by simp [hf] at hx, fun cl hc => ?_⟩, ?_⟩
  · obtain ⟨hp, hb⟩ := hcl cl hc
    refine ⟨hp, ?_⟩
    revert hb
    cases cl.cont with
    | some k =>
      simp only [Bool.and_eq_true]
      exact fun hb => ⟨hb.1, tailInW4s_of_w3 k _ hb.2⟩
    | none =>
      simp only [Bool.and_eq_true]
      exact fun hb => ⟨hb.1, exprInW4s_of_w2 _ hb.2⟩
  · revert hfin; cases h.finBody <;> simp; exact exprInW4s_of_w2 _

theorem inW4s_of_inW3 {p : Program} (h : W3.inW3 p = true) : inW4s p = true := by
  simp only [W3.inW3, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩ := h
  simp only [inW4s, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨fun fd hfd => ?_, fun s hs => ?_⟩, fun h hh' => handlerInW4s_of_w3 (hh h hh')⟩,
    heff⟩, hen⟩
  · obtain ⟨⟨hb, hp⟩, hr⟩ := hfn fd hfd
    exact ⟨⟨exprInW4s_of_w2 _ hb, hp⟩, hr⟩
  · obtain ⟨hc, hd⟩ := hst s hs
    refine ⟨hc, ?_⟩
    revert hd; cases s.drop <;> simp; exact exprInW4s_of_w2 _

/-! ## Local borrows (w4-kernel.md §7, step 5a)

Step 5 adds borrows in sub-steps. 5a: `inW4l` is `inW4s` plus `&x` of a local and borrow types
on `let` annotations (so borrow locals, reads `*…*x` through them and assignments to them). Still
out: `&self.f`, by-borrow `match`, and borrow types in function parameters and results, op
signatures, clause parameters and handler fields, which keep `inW4s`'s W₂ types. So every borrow's
origins are locals (or dead), and every borrow value points at a cell. -/

mutual
def exprInW4l : Expr → Bool
  | .unit _ | .int .. | .bool .. | .str .. | .coin _ | .read .. | .structLit .. => true
  | .destroy .. | .discard .. | .forget .. | .borrow _ (.var _) => true
  | .assign _ _ e => exprInW4l e
  | .let_ _ _ ann a b => ann.all tyW4 && exprInW4l a && exprInW4l b
  | .seq _ a b | .bin _ _ a b | .onAbort _ a b => exprInW4l a && exprInW4l b
  | .if_ _ c t e => exprInW4l c && exprInW4l t && exprInW4l e
  | .event _ e | .abort _ e => exprInW4l e
  | .call _ _ _ _ args | .perform _ _ _ args => exprsInW4l args
  | .with_ _ _ _ _ args body => exprsInW4l args && exprInW4l body
  | .variant _ _ _ args => exprsInW4l args
  | .match_ _ none x pats bodies =>
    (pats.length == bodies.length) && exprInW4l x && exprsInW4l bodies
  | _ => false
def exprsInW4l : List Expr → Bool
  | [] => true
  | e :: es => exprInW4l e && exprsInW4l es
end

mutual
/-- `tailInW4s` over `exprInW4l`, with borrow types on `let` annotations. -/
def tailInW4l (k : String) : Expr → Bool
  | .resume _ k' v => k' == k && exprInW4l v
  | .cancel _ k' => k' == k
  | .let_ _ x ann a b => x != k && ann.all tyW4 && exprInW4l a && tailInW4l k b
  | .seq _ a b => exprInW4l a && tailInW4l k b
  | .if_ _ c t e => exprInW4l c && tailInW4l k t && tailInW4l k e
  | .match_ _ none x pats bodies =>
    pats.length == bodies.length && exprInW4l x &&
      pats.all (fun pat => !pat.binders.any (·.1 == k)) && tailsInW4l k bodies
  | e => exprInW4l e
def tailsInW4l (k : String) : List Expr → Bool
  | [] => true
  | e :: es => tailInW4l k e && tailsInW4l k es
end

/-- `handlerInW4s` over `exprInW4l` code: fields and clause parameters of W₂ types. -/
def handlerInW4l (h : HandlerDecl) : Bool :=
  h.fields.all (tyW2 ·.ty) &&
    h.clauses.all (fun cl => cl.params.all (tyW2 ·.ty) &&
      match cl.cont with
      | some k => kindS cl.kind && k != "self" && !cl.params.any (·.name == k) && tailInW4l k cl.body
      | none => !kindS cl.kind && exprInW4l cl.body) &&
    h.finBody.all exprInW4l

/-! ### Guards only over borrow-free code (decision W4g-1)

5a's soundness proof typed a guard's view (the context it was installed in) at an abort point from
the abort point's context. A borrow local the guard names but an inner guard's view killed in
`chk`'s abort record, or that a scope end pruned, had lost its origins there, so a unit that holds a
guard takes no borrow (`guardsOk`). Guards over borrows are sub-step 5a′; since decision 799 a
crossed guard is typed on the abort record's own context. -/

mutual
/-- The expression holds an `on_abort`. -/
def hasGuard : Expr → Bool
  | .onAbort .. => true
  | .let_ _ _ _ a b | .seq _ a b | .bin _ _ a b => hasGuard a || hasGuard b
  | .if_ _ c t e => hasGuard c || hasGuard t || hasGuard e
  | .assign _ _ e | .event _ e | .abort _ e | .resume _ _ e => hasGuard e
  | .call _ _ _ _ args | .perform _ _ _ args | .variant _ _ _ args => hasGuards args
  | .with_ _ _ _ _ args body => hasGuards args || hasGuard body
  | .match_ _ _ x _ bodies => hasGuard x || hasGuards bodies
  | _ => false
def hasGuards : List Expr → Bool
  | [] => false
  | e :: es => hasGuard e || hasGuards es
end

mutual
/-- The expression takes no borrow: no `&place` and no by-borrow `match`. -/
def noBorrow : Expr → Bool
  | .borrow .. | .match_ _ (some _) .. => false
  | .let_ _ _ _ a b | .seq _ a b | .bin _ _ a b | .onAbort _ a b => noBorrow a && noBorrow b
  | .if_ _ c t e => noBorrow c && noBorrow t && noBorrow e
  | .assign _ _ e | .event _ e | .abort _ e | .resume _ _ e => noBorrow e
  | .call _ _ _ _ args | .perform _ _ _ args | .variant _ _ _ args => noBorrows args
  | .with_ _ _ _ _ args body => noBorrows args && noBorrow body
  | .match_ _ none x _ bodies => noBorrow x && noBorrows bodies
  | _ => true
def noBorrows : List Expr → Bool
  | [] => true
  | e :: es => noBorrow e && noBorrows es
end

/-- Code that holds a guard takes no borrow. -/
def guardOk (e : Expr) : Bool := !hasGuard e || noBorrow e

/-- Every unit body of the program (function, drop glue, clause, `finally`) is `guardOk`. -/
def guardsOk (p : Program) : Bool :=
  p.fns.all (guardOk ·.body) && p.structs.all (·.drop.all guardOk) &&
    p.handlers.all fun h => h.clauses.all (guardOk ·.body) && h.finBody.all guardOk

/-- Kernel W₄ with local borrows: `inW4s` with `exprInW4l` code and `handlerInW4l` handlers;
every signature type a W₂ one; a unit that holds a guard takes no borrow (`guardsOk`). -/
def inW4l (p : Program) : Bool :=
  p.fns.all (fun fd => exprInW4l fd.body && fd.params.all (tyW2 ·.ty) && retW2 fd.ret) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all handlerInW4l &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW2 ·.ty) && retW2 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    guardsOk p

mutual
theorem exprInW4l_of_w4s : ∀ e : Expr, exprInW4s e = true → exprInW4l e = true
  | .assign _ _ e, h => by
    simp only [exprInW4s] at h; simp only [exprInW4l, exprInW4l_of_w4s e h]
  | .let_ _ _ ann a b, h => by
    simp only [exprInW4s, Bool.and_eq_true] at h
    simp only [exprInW4l, Bool.and_eq_true]
    exact ⟨⟨annW4 h.1.1, exprInW4l_of_w4s a h.1.2⟩, exprInW4l_of_w4s b h.2⟩
  | .seq _ a b, h | .bin _ _ a b, h | .onAbort _ a b, h => by
    simp only [exprInW4s, Bool.and_eq_true] at h
    simp only [exprInW4l, exprInW4l_of_w4s a h.1, exprInW4l_of_w4s b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [exprInW4s, Bool.and_eq_true] at h
    simp only [exprInW4l, exprInW4l_of_w4s c h.1.1, exprInW4l_of_w4s t h.1.2,
      exprInW4l_of_w4s e h.2, Bool.and_self]
  | .event _ e, h | .abort _ e, h => by
    simp only [exprInW4s] at h; simp only [exprInW4l, exprInW4l_of_w4s e h]
  | .call _ _ _ _ args, h | .perform _ _ _ args, h | .variant _ _ _ args, h => by
    simp only [exprInW4s] at h; simp only [exprInW4l, exprsInW4l_of_w4s args h]
  | .with_ _ _ _ _ args body, h => by
    simp only [exprInW4s, Bool.and_eq_true] at h
    simp only [exprInW4l, exprsInW4l_of_w4s args h.1, exprInW4l_of_w4s body h.2, Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [exprInW4s, Bool.and_eq_true] at h
    simp only [exprInW4l, h.1.1, exprInW4l_of_w4s x h.1.2, exprsInW4l_of_w4s bodies h.2,
      Bool.and_self]
  | .match_ _ (some _) .., h | .resume .., h | .cancel .., h | .borrow .., h
  | .destroyCaps .., h | .queue _, h | .push .., h | .pop .., h | .dropEmpty .., h => by
    simp [exprInW4s] at h
  | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .coin _, _ | .read .., _
  | .structLit .., _ | .destroy .., _ | .discard .., _ | .forget .., _ => rfl
theorem exprsInW4l_of_w4s : ∀ es : List Expr, exprsInW4s es = true → exprsInW4l es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [exprsInW4s, Bool.and_eq_true] at h
    simp only [exprsInW4l, exprInW4l_of_w4s e h.1, exprsInW4l_of_w4s es h.2, Bool.and_self]
end

mutual
theorem tailInW4l_of_w4s (k : String) : ∀ e : Expr, tailInW4s k e = true → tailInW4l k e = true
  | .resume _ _ v, h => by
    simp only [tailInW4s, Bool.and_eq_true] at h
    simp only [tailInW4l, h.1, exprInW4l_of_w4s v h.2, Bool.and_self]
  | .cancel .., h => by simpa [tailInW4s, tailInW4l] using h
  | .let_ _ _ ann a b, h => by
    simp only [tailInW4s, Bool.and_eq_true] at h
    simp only [tailInW4l, Bool.and_eq_true]
    exact ⟨⟨⟨h.1.1.1, annW4 h.1.1.2⟩, exprInW4l_of_w4s a h.1.2⟩, tailInW4l_of_w4s k b h.2⟩
  | .seq _ a b, h => by
    simp only [tailInW4s, Bool.and_eq_true] at h
    simp only [tailInW4l, exprInW4l_of_w4s a h.1, tailInW4l_of_w4s k b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [tailInW4s, Bool.and_eq_true] at h
    simp only [tailInW4l, exprInW4l_of_w4s c h.1.1, tailInW4l_of_w4s k t h.1.2,
      tailInW4l_of_w4s k e h.2, Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [tailInW4s, Bool.and_eq_true] at h
    simp only [tailInW4l, h.1.1.1, exprInW4l_of_w4s x h.1.1.2, h.1.2,
      tailsInW4l_of_w4s k bodies h.2, Bool.and_self]
  | .match_ _ (some _) .., h => by simp [tailInW4s, exprInW4s] at h
  | .unit _, h | .int .., h | .bool .., h | .str .., h | .read .., h | .bin .., h
  | .structLit .., h | .destroy .., h | .destroyCaps .., h | .discard .., h | .forget .., h
  | .borrow .., h | .assign .., h | .call .., h | .perform .., h | .with_ .., h | .variant .., h
  | .onAbort .., h | .abort .., h | .coin _, h | .event .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h => by
    simp only [tailInW4s] at h; simp only [tailInW4l]; exact exprInW4l_of_w4s _ h
theorem tailsInW4l_of_w4s (k : String) : ∀ es : List Expr, tailsInW4s k es = true →
    tailsInW4l k es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [tailsInW4s, Bool.and_eq_true] at h
    simp only [tailsInW4l, tailInW4l_of_w4s k e h.1, tailsInW4l_of_w4s k es h.2, Bool.and_self]
end

theorem handlerInW4l_of_w4s {h : HandlerDecl} (hh : handlerInW4s h = true) :
    handlerInW4l h = true := by
  simp only [handlerInW4s, Bool.and_eq_true, List.all_eq_true] at hh
  obtain ⟨⟨hf, hcl⟩, hfin⟩ := hh
  simp only [handlerInW4l, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨hf, fun cl hc => ?_⟩, ?_⟩
  · obtain ⟨hp, hb⟩ := hcl cl hc
    refine ⟨hp, ?_⟩
    revert hb
    cases cl.cont with
    | some k =>
      simp only [Bool.and_eq_true]
      exact fun hb => ⟨hb.1, tailInW4l_of_w4s k _ hb.2⟩
    | none =>
      simp only [Bool.and_eq_true]
      exact fun hb => ⟨hb.1, exprInW4l_of_w4s _ hb.2⟩
  · revert hfin; cases h.finBody <;> simp; exact exprInW4l_of_w4s _

mutual
theorem noBorrow_of_w4s : ∀ e : Expr, exprInW4s e = true → noBorrow e = true
  | .assign _ _ e, h | .event _ e, h | .abort _ e, h => by
    simp only [exprInW4s] at h; simp only [noBorrow, noBorrow_of_w4s e h]
  | .let_ _ _ _ a b, h => by
    simp only [exprInW4s, Bool.and_eq_true] at h
    simp only [noBorrow, noBorrow_of_w4s a h.1.2, noBorrow_of_w4s b h.2, Bool.and_self]
  | .seq _ a b, h | .bin _ _ a b, h | .onAbort _ a b, h => by
    simp only [exprInW4s, Bool.and_eq_true] at h
    simp only [noBorrow, noBorrow_of_w4s a h.1, noBorrow_of_w4s b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [exprInW4s, Bool.and_eq_true] at h
    simp only [noBorrow, noBorrow_of_w4s c h.1.1, noBorrow_of_w4s t h.1.2, noBorrow_of_w4s e h.2,
      Bool.and_self]
  | .call _ _ _ _ args, h | .perform _ _ _ args, h | .variant _ _ _ args, h => by
    simp only [exprInW4s] at h; simp only [noBorrow, noBorrows_of_w4s args h]
  | .with_ _ _ _ _ args body, h => by
    simp only [exprInW4s, Bool.and_eq_true] at h
    simp only [noBorrow, noBorrows_of_w4s args h.1, noBorrow_of_w4s body h.2, Bool.and_self]
  | .match_ _ none x _ bodies, h => by
    simp only [exprInW4s, Bool.and_eq_true] at h
    simp only [noBorrow, noBorrow_of_w4s x h.1.2, noBorrows_of_w4s bodies h.2, Bool.and_self]
  | .match_ _ (some _) .., h | .resume .., h | .borrow .., h => by simp [exprInW4s] at h
  | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .coin _, _ | .read .., _
  | .structLit .., _ | .destroy .., _ | .discard .., _ | .forget .., _ | .cancel .., _
  | .destroyCaps .., _ | .queue _, _ | .push .., _ | .pop .., _ | .dropEmpty .., _ => rfl
theorem noBorrows_of_w4s : ∀ es : List Expr, exprsInW4s es = true → noBorrows es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [exprsInW4s, Bool.and_eq_true] at h
    simp only [noBorrows, noBorrow_of_w4s e h.1, noBorrows_of_w4s es h.2, Bool.and_self]
end

mutual
theorem noBorrow_of_tailW4s (k : String) : ∀ e : Expr, tailInW4s k e = true → noBorrow e = true
  | .resume _ _ v, h => by
    simp only [tailInW4s, Bool.and_eq_true] at h; simp only [noBorrow, noBorrow_of_w4s v h.2]
  | .cancel .., _ => rfl
  | .let_ _ _ _ a b, h => by
    simp only [tailInW4s, Bool.and_eq_true] at h
    simp only [noBorrow, noBorrow_of_w4s a h.1.2, noBorrow_of_tailW4s k b h.2, Bool.and_self]
  | .seq _ a b, h => by
    simp only [tailInW4s, Bool.and_eq_true] at h
    simp only [noBorrow, noBorrow_of_w4s a h.1, noBorrow_of_tailW4s k b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [tailInW4s, Bool.and_eq_true] at h
    simp only [noBorrow, noBorrow_of_w4s c h.1.1, noBorrow_of_tailW4s k t h.1.2,
      noBorrow_of_tailW4s k e h.2, Bool.and_self]
  | .match_ _ none x _ bodies, h => by
    simp only [tailInW4s, Bool.and_eq_true] at h
    simp only [noBorrow, noBorrow_of_w4s x h.1.1.2, noBorrows_of_tailsW4s k bodies h.2,
      Bool.and_self]
  | .match_ _ (some _) .., h => by simp [tailInW4s, exprInW4s] at h
  | .unit _, h | .int .., h | .bool .., h | .str .., h | .read .., h | .bin .., h
  | .structLit .., h | .destroy .., h | .destroyCaps .., h | .discard .., h | .forget .., h
  | .borrow .., h | .assign .., h | .call .., h | .perform .., h | .with_ .., h | .variant .., h
  | .onAbort .., h | .abort .., h | .coin _, h | .event .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h => by
    simp only [tailInW4s] at h; exact noBorrow_of_w4s _ h
theorem noBorrows_of_tailsW4s (k : String) : ∀ es : List Expr, tailsInW4s k es = true →
    noBorrows es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [tailsInW4s, Bool.and_eq_true] at h
    simp only [noBorrows, noBorrow_of_tailW4s k e h.1, noBorrows_of_tailsW4s k es h.2,
      Bool.and_self]
end

theorem guardOk_of_noBorrow {e : Expr} (h : noBorrow e = true) : guardOk e = true := by
  simp [guardOk, h]

theorem guardsOk_of_inW4s {p : Program} (h : inW4s p = true) : guardsOk p = true := by
  simp only [inW4s, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hfn, hst⟩, hh⟩, -⟩, -⟩ := h
  simp only [guardsOk, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun fd hfd => guardOk_of_noBorrow (noBorrow_of_w4s _ (hfn fd hfd).1.1),
    fun s hs => ?_⟩, fun h hh' => ?_⟩
  · have hd := (hst s hs).2
    revert hd; cases s.drop <;> simp
    exact fun hb => guardOk_of_noBorrow (noBorrow_of_w4s _ hb)
  · have hx := hh h hh'
    simp only [handlerInW4s, Bool.and_eq_true, List.all_eq_true] at hx
    obtain ⟨⟨-, hcl⟩, hfin⟩ := hx
    refine ⟨fun cl hc => ?_, ?_⟩
    · have hb := (hcl cl hc).2
      revert hb
      cases cl.cont with
      | some k =>
        simp only [Bool.and_eq_true]
        exact fun hb => guardOk_of_noBorrow (noBorrow_of_tailW4s k _ hb.2)
      | none =>
        simp only [Bool.and_eq_true]
        exact fun hb => guardOk_of_noBorrow (noBorrow_of_w4s _ hb.2)
    · revert hfin; cases h.finBody <;> simp
      exact fun hb => guardOk_of_noBorrow (noBorrow_of_w4s _ hb)

theorem inW4l_of_inW4s {p : Program} (h : inW4s p = true) : inW4l p = true := by
  have hg := guardsOk_of_inW4s h
  simp only [inW4s, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩ := h
  simp only [inW4l, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨fun fd hfd => ?_, fun s hs => ?_⟩, fun h hh' => handlerInW4l_of_w4s (hh h hh')⟩,
    heff⟩, hen⟩, hg⟩
  · obtain ⟨⟨hb, hp⟩, hr⟩ := hfn fd hfd
    exact ⟨⟨exprInW4l_of_w4s _ hb, hp⟩, hr⟩
  · obtain ⟨hc, hd⟩ := hst s hs
    refine ⟨hc, ?_⟩
    revert hd; cases s.drop <;> simp; exact exprInW4l_of_w4s _

/-! ### Borrows of `shared` handler state (step 5b, w4-kernel.md §7)

5b: `inW4b` is `inW4l` whose `shared` handlers' clause and `finally` bodies may also take
`&self.f` (`exprInW4b`, `tailInW4b`). A `shared` instance's state is never invalidated by a
clause entry (`checkAccess` skips it), so no epoch is involved. Exclusive handlers, functions and
drop glue stay `exprInW4l` code, and every declaration keeps W₂ types. -/

mutual
def exprInW4b : Expr → Bool
  | .unit _ | .int .. | .bool .. | .str .. | .coin _ | .read .. | .structLit .. => true
  | .destroy .. | .discard .. | .forget .. | .borrow _ (.var _) | .borrow _ (.selfField _) => true
  | .assign _ _ e => exprInW4b e
  | .let_ _ _ ann a b => ann.all tyW4 && exprInW4b a && exprInW4b b
  | .seq _ a b | .bin _ _ a b | .onAbort _ a b => exprInW4b a && exprInW4b b
  | .if_ _ c t e => exprInW4b c && exprInW4b t && exprInW4b e
  | .event _ e | .abort _ e => exprInW4b e
  | .call _ _ _ _ args | .perform _ _ _ args => exprsInW4b args
  | .with_ _ _ _ _ args body => exprsInW4b args && exprInW4b body
  | .variant _ _ _ args => exprsInW4b args
  | .match_ _ none x pats bodies =>
    (pats.length == bodies.length) && exprInW4b x && exprsInW4b bodies
  | _ => false
def exprsInW4b : List Expr → Bool
  | [] => true
  | e :: es => exprInW4b e && exprsInW4b es
end

mutual
/-- `tailInW4l` over `exprInW4b`. -/
def tailInW4b (k : String) : Expr → Bool
  | .resume _ k' v => k' == k && exprInW4b v
  | .cancel _ k' => k' == k
  | .let_ _ x ann a b => x != k && ann.all tyW4 && exprInW4b a && tailInW4b k b
  | .seq _ a b => exprInW4b a && tailInW4b k b
  | .if_ _ c t e => exprInW4b c && tailInW4b k t && tailInW4b k e
  | .match_ _ none x pats bodies =>
    pats.length == bodies.length && exprInW4b x &&
      pats.all (fun pat => !pat.binders.any (·.1 == k)) && tailsInW4b k bodies
  | e => exprInW4b e
def tailsInW4b (k : String) : List Expr → Bool
  | [] => true
  | e :: es => tailInW4b k e && tailsInW4b k es
end

/-- A `shared` handler: `handlerInW4l` whose clause and `finally` bodies are `exprInW4b`/
`tailInW4b` code; any other is `handlerInW4l`. -/
def handlerInW4b (h : HandlerDecl) : Bool :=
  if h.shared then
    h.fields.all (tyW2 ·.ty) &&
      h.clauses.all (fun cl => cl.params.all (tyW2 ·.ty) &&
        match cl.cont with
        | some k => kindS cl.kind && k != "self" && !cl.params.any (·.name == k) && tailInW4b k cl.body
        | none => !kindS cl.kind && exprInW4b cl.body) &&
      h.finBody.all exprInW4b
  else handlerInW4l h

/-- Kernel W₄ with borrows of locals and, in clause bodies, of handler state: `inW4l` with
`handlerInW4b` handlers. -/
def inW4b (p : Program) : Bool :=
  p.fns.all (fun fd => exprInW4l fd.body && fd.params.all (tyW2 ·.ty) && retW2 fd.ret) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all handlerInW4b &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW2 ·.ty) && retW2 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    guardsOk p

mutual
theorem exprInW4b_of_w4l : ∀ e : Expr, exprInW4l e = true → exprInW4b e = true
  | .assign _ _ e, h => by
    simp only [exprInW4l] at h; simp only [exprInW4b, exprInW4b_of_w4l e h]
  | .let_ _ _ ann a b, h => by
    simp only [exprInW4l, Bool.and_eq_true] at h
    simp only [exprInW4b, Bool.and_eq_true]
    exact ⟨⟨h.1.1, exprInW4b_of_w4l a h.1.2⟩, exprInW4b_of_w4l b h.2⟩
  | .seq _ a b, h | .bin _ _ a b, h | .onAbort _ a b, h => by
    simp only [exprInW4l, Bool.and_eq_true] at h
    simp only [exprInW4b, exprInW4b_of_w4l a h.1, exprInW4b_of_w4l b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [exprInW4l, Bool.and_eq_true] at h
    simp only [exprInW4b, exprInW4b_of_w4l c h.1.1, exprInW4b_of_w4l t h.1.2,
      exprInW4b_of_w4l e h.2, Bool.and_self]
  | .event _ e, h | .abort _ e, h => by
    simp only [exprInW4l] at h; simp only [exprInW4b, exprInW4b_of_w4l e h]
  | .call _ _ _ _ args, h | .perform _ _ _ args, h | .variant _ _ _ args, h => by
    simp only [exprInW4l] at h; simp only [exprInW4b, exprsInW4b_of_w4l args h]
  | .with_ _ _ _ _ args body, h => by
    simp only [exprInW4l, Bool.and_eq_true] at h
    simp only [exprInW4b, exprsInW4b_of_w4l args h.1, exprInW4b_of_w4l body h.2, Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [exprInW4l, Bool.and_eq_true] at h
    simp only [exprInW4b, h.1.1, exprInW4b_of_w4l x h.1.2, exprsInW4b_of_w4l bodies h.2,
      Bool.and_self]
  | .borrow _ (.var _), _ | .borrow _ (.selfField _), _ => rfl
  | .borrow _ (.deref _), h => by simp [exprInW4l] at h
  | .match_ _ (some _) .., h | .resume .., h | .cancel .., h
  | .destroyCaps .., h | .queue _, h | .push .., h | .pop .., h | .dropEmpty .., h => by
    simp [exprInW4l] at h
  | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .coin _, _ | .read .., _
  | .structLit .., _ | .destroy .., _ | .discard .., _ | .forget .., _ => rfl
theorem exprsInW4b_of_w4l : ∀ es : List Expr, exprsInW4l es = true → exprsInW4b es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [exprsInW4l, Bool.and_eq_true] at h
    simp only [exprsInW4b, exprInW4b_of_w4l e h.1, exprsInW4b_of_w4l es h.2, Bool.and_self]
end

mutual
theorem tailInW4b_of_w4l (k : String) : ∀ e : Expr, tailInW4l k e = true → tailInW4b k e = true
  | .resume _ _ v, h => by
    simp only [tailInW4l, Bool.and_eq_true] at h
    simp only [tailInW4b, h.1, exprInW4b_of_w4l v h.2, Bool.and_self]
  | .cancel .., h => by simpa [tailInW4l, tailInW4b] using h
  | .let_ _ _ ann a b, h => by
    simp only [tailInW4l, Bool.and_eq_true] at h
    simp only [tailInW4b, Bool.and_eq_true]
    exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, exprInW4b_of_w4l a h.1.2⟩, tailInW4b_of_w4l k b h.2⟩
  | .seq _ a b, h => by
    simp only [tailInW4l, Bool.and_eq_true] at h
    simp only [tailInW4b, exprInW4b_of_w4l a h.1, tailInW4b_of_w4l k b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [tailInW4l, Bool.and_eq_true] at h
    simp only [tailInW4b, exprInW4b_of_w4l c h.1.1, tailInW4b_of_w4l k t h.1.2,
      tailInW4b_of_w4l k e h.2, Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [tailInW4l, Bool.and_eq_true] at h
    simp only [tailInW4b, h.1.1.1, exprInW4b_of_w4l x h.1.1.2, h.1.2,
      tailsInW4b_of_w4l k bodies h.2, Bool.and_self]
  | .match_ _ (some _) .., h => by simp [tailInW4l, exprInW4l] at h
  | .unit _, h | .int .., h | .bool .., h | .str .., h | .read .., h | .bin .., h
  | .structLit .., h | .destroy .., h | .destroyCaps .., h | .discard .., h | .forget .., h
  | .borrow .., h | .assign .., h | .call .., h | .perform .., h | .with_ .., h | .variant .., h
  | .onAbort .., h | .abort .., h | .coin _, h | .event .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h => by
    simp only [tailInW4l] at h; simp only [tailInW4b]; exact exprInW4b_of_w4l _ h
theorem tailsInW4b_of_w4l (k : String) : ∀ es : List Expr, tailsInW4l k es = true →
    tailsInW4b k es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [tailsInW4l, Bool.and_eq_true] at h
    simp only [tailsInW4b, tailInW4b_of_w4l k e h.1, tailsInW4b_of_w4l k es h.2, Bool.and_self]
end

mutual
/-- Code without borrows is `exprInW4l` code wherever it is `exprInW4b` code. -/
theorem exprInW4l_of_noBorrow : ∀ e : Expr, exprInW4b e = true → noBorrow e = true →
    exprInW4l e = true
  | .assign _ _ e, h, hn => by
    simp only [exprInW4b] at h; simp only [noBorrow] at hn
    simp only [exprInW4l, exprInW4l_of_noBorrow e h hn]
  | .let_ _ _ ann a b, h, hn => by
    simp only [exprInW4b, Bool.and_eq_true] at h; simp only [noBorrow, Bool.and_eq_true] at hn
    simp only [exprInW4l, Bool.and_eq_true]
    exact ⟨⟨h.1.1, exprInW4l_of_noBorrow a h.1.2 hn.1⟩, exprInW4l_of_noBorrow b h.2 hn.2⟩
  | .seq _ a b, h, hn | .bin _ _ a b, h, hn | .onAbort _ a b, h, hn => by
    simp only [exprInW4b, Bool.and_eq_true] at h; simp only [noBorrow, Bool.and_eq_true] at hn
    simp only [exprInW4l, exprInW4l_of_noBorrow a h.1 hn.1, exprInW4l_of_noBorrow b h.2 hn.2,
      Bool.and_self]
  | .if_ _ c t e, h, hn => by
    simp only [exprInW4b, Bool.and_eq_true] at h; simp only [noBorrow, Bool.and_eq_true] at hn
    simp only [exprInW4l, exprInW4l_of_noBorrow c h.1.1 hn.1.1,
      exprInW4l_of_noBorrow t h.1.2 hn.1.2, exprInW4l_of_noBorrow e h.2 hn.2, Bool.and_self]
  | .event _ e, h, hn | .abort _ e, h, hn => by
    simp only [exprInW4b] at h; simp only [noBorrow] at hn
    simp only [exprInW4l, exprInW4l_of_noBorrow e h hn]
  | .call _ _ _ _ args, h, hn | .perform _ _ _ args, h, hn | .variant _ _ _ args, h, hn => by
    simp only [exprInW4b] at h; simp only [noBorrow] at hn
    simp only [exprInW4l, exprsInW4l_of_noBorrows args h hn]
  | .with_ _ _ _ _ args body, h, hn => by
    simp only [exprInW4b, Bool.and_eq_true] at h; simp only [noBorrow, Bool.and_eq_true] at hn
    simp only [exprInW4l, exprsInW4l_of_noBorrows args h.1 hn.1,
      exprInW4l_of_noBorrow body h.2 hn.2, Bool.and_self]
  | .match_ _ none x pats bodies, h, hn => by
    simp only [exprInW4b, Bool.and_eq_true] at h; simp only [noBorrow, Bool.and_eq_true] at hn
    simp only [exprInW4l, h.1.1, exprInW4l_of_noBorrow x h.1.2 hn.1,
      exprsInW4l_of_noBorrows bodies h.2 hn.2, Bool.and_self]
  | .borrow .., _, hn => by simp [noBorrow] at hn
  | .match_ _ (some _) .., h, _ | .resume .., h, _ | .cancel .., h, _
  | .destroyCaps .., h, _ | .queue _, h, _ | .push .., h, _ | .pop .., h, _ | .dropEmpty .., h, _ => by
    simp [exprInW4b] at h
  | .unit _, _, _ | .int .., _, _ | .bool .., _, _ | .str .., _, _ | .coin _, _, _ | .read .., _, _
  | .structLit .., _, _ | .destroy .., _, _ | .discard .., _, _ | .forget .., _, _ => rfl
theorem exprsInW4l_of_noBorrows : ∀ es : List Expr, exprsInW4b es = true → noBorrows es = true →
    exprsInW4l es = true
  | [], _, _ => rfl
  | e :: es, h, hn => by
    simp only [exprsInW4b, Bool.and_eq_true] at h; simp only [noBorrows, Bool.and_eq_true] at hn
    simp only [exprsInW4l, exprInW4l_of_noBorrow e h.1 hn.1, exprsInW4l_of_noBorrows es h.2 hn.2,
      Bool.and_self]

end

theorem handlerInW4b_of_w4l {h : HandlerDecl} (hh : handlerInW4l h = true) :
    handlerInW4b h = true := by
  unfold handlerInW4b
  split
  · simp only [handlerInW4l, Bool.and_eq_true, List.all_eq_true] at hh
    obtain ⟨⟨hf, hcl⟩, hfin⟩ := hh
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨hf, fun cl hc => ?_⟩, ?_⟩
    · obtain ⟨hp, hb⟩ := hcl cl hc
      refine ⟨hp, ?_⟩
      revert hb
      cases cl.cont with
      | some k =>
        simp only [Bool.and_eq_true]
        exact fun hb => ⟨hb.1, tailInW4b_of_w4l k _ hb.2⟩
      | none =>
        simp only [Bool.and_eq_true]
        exact fun hb => ⟨hb.1, exprInW4b_of_w4l _ hb.2⟩
    · revert hfin; cases h.finBody <;> simp; exact exprInW4b_of_w4l _
  · exact hh

theorem inW4b_of_inW4l {p : Program} (h : inW4l p = true) : inW4b p = true := by
  simp only [inW4l, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, hg⟩ := h
  simp only [inW4b, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨hfn, hst⟩, fun h hh' => handlerInW4b_of_w4l (hh h hh')⟩, heff⟩, hen⟩, hg⟩

/-! ### Borrows of exclusive handler state in clauses (step 5b-excl, decision W4k-1)

An exclusive handler's clause may borrow its `self`'s fields too: no capability of a clause's
context enters its own instance, so the instance's entry count, which the borrow's epoch must
equal (`checkAccess`), stays while the clause context is realized. An exclusive `finally` may enter
its own instance through its own capability; its borrows of state are sub-step 5b-fin. -/

/-- Every handler's clause bodies are `exprInW4b`/`tailInW4b` code; `finally` is `exprInW4b` code
for a `shared` handler, `exprInW4l` code otherwise. -/
def handlerInW4e (h : HandlerDecl) : Bool :=
  h.fields.all (tyW2 ·.ty) &&
    h.clauses.all (fun cl => cl.params.all (tyW2 ·.ty) &&
      match cl.cont with
      | some k => kindS cl.kind && k != "self" && !cl.params.any (·.name == k) && tailInW4b k cl.body
      | none => !kindS cl.kind && exprInW4b cl.body) &&
    (if h.shared then h.finBody.all exprInW4b else h.finBody.all exprInW4l)

/-- Kernel W₄ with borrows of locals and, in clause bodies, of handler state (`shared` or not), and
in `finally` bodies of `shared` handler state: `inW4b` with `handlerInW4e` handlers. -/
def inW4e (p : Program) : Bool :=
  p.fns.all (fun fd => exprInW4l fd.body && fd.params.all (tyW2 ·.ty) && retW2 fd.ret) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all handlerInW4e &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW2 ·.ty) && retW2 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    guardsOk p

theorem handlerInW4e_of_w4b {h : HandlerDecl} (hh : handlerInW4b h = true) :
    handlerInW4e h = true := by
  unfold handlerInW4b at hh
  unfold handlerInW4e
  split at hh
  · next hs => simpa [hs] using hh
  · next hs =>
    simp only [handlerInW4l, Bool.and_eq_true, List.all_eq_true] at hh
    obtain ⟨⟨hf, hcl⟩, hfin⟩ := hh
    simp only [hs, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨hf, fun cl hc => ?_⟩, hfin⟩
    obtain ⟨hp, hb⟩ := hcl cl hc
    refine ⟨hp, ?_⟩
    revert hb
    cases cl.cont with
    | some k =>
      simp only [Bool.and_eq_true]
      exact fun hb => ⟨hb.1, tailInW4b_of_w4l k _ hb.2⟩
    | none =>
      simp only [Bool.and_eq_true]
      exact fun hb => ⟨hb.1, exprInW4b_of_w4l _ hb.2⟩

theorem inW4e_of_inW4b {p : Program} (h : inW4b p = true) : inW4e p = true := by
  simp only [inW4b, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, hg⟩ := h
  simp only [inW4e, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨hfn, hst⟩, fun h hh' => handlerInW4e_of_w4b (hh h hh')⟩, heff⟩, hen⟩, hg⟩

/-! ### Borrows of an exclusive handler's state in its `finally` (step 5b-fin, decision W4m-1)

An exclusive handler's `finally` may borrow its `self`'s fields when it installs no `with`: its own
capability enters its own instance, and `check₂` kills the borrows at that use (`Ctx.use`). The
code predicate where such a `self` is bound is `finIn fb`, which mirrors `exprInW4l`: `fb = false`
is `exprInW4l` (no `&self.f`), `fb = true` allows `&self.f` and forbids `with`. -/

mutual
/-- `exprInW4l` (`fb = false`), or `exprInW4b` code without `with` (`fb = true`). -/
def finIn (fb : Bool) : Expr → Bool
  | .unit _ | .int .. | .bool .. | .str .. | .coin _ | .read .. | .structLit .. => true
  | .destroy .. | .discard .. | .forget .. | .borrow _ (.var _) => true
  | .borrow _ (.selfField _) => fb
  | .assign _ _ e => finIn fb e
  | .let_ _ _ ann a b => ann.all tyW4 && finIn fb a && finIn fb b
  | .seq _ a b | .bin _ _ a b | .onAbort _ a b => finIn fb a && finIn fb b
  | .if_ _ c t e => finIn fb c && finIn fb t && finIn fb e
  | .event _ e | .abort _ e => finIn fb e
  | .call _ _ _ _ args | .perform _ _ _ args => finsIn fb args
  | .with_ _ _ _ _ args body => (!fb && finsIn fb args) && finIn fb body
  | .variant _ _ _ args => finsIn fb args
  | .match_ _ none x pats bodies =>
    (pats.length == bodies.length) && finIn fb x && finsIn fb bodies
  | _ => false
def finsIn (fb : Bool) : List Expr → Bool
  | [] => true
  | e :: es => finIn fb e && finsIn fb es
end

mutual
/-- `tailInW4l` over `finIn fb`. -/
def finTail (fb : Bool) (k : String) : Expr → Bool
  | .resume _ k' v => k' == k && finIn fb v
  | .cancel _ k' => k' == k
  | .let_ _ x ann a b => x != k && ann.all tyW4 && finIn fb a && finTail fb k b
  | .seq _ a b => finIn fb a && finTail fb k b
  | .if_ _ c t e => finIn fb c && finTail fb k t && finTail fb k e
  | .match_ _ none x pats bodies =>
    pats.length == bodies.length && finIn fb x &&
      pats.all (fun pat => !pat.binders.any (·.1 == k)) && finTails fb k bodies
  | e => finIn fb e
def finTails (fb : Bool) (k : String) : List Expr → Bool
  | [] => true
  | e :: es => finTail fb k e && finTails fb k es
end

mutual
theorem finIn_false : ∀ e : Expr, finIn false e = exprInW4l e
  | .assign _ _ e => by simp only [finIn, exprInW4l, finIn_false e]
  | .let_ _ _ ann a b => by simp only [finIn, exprInW4l, finIn_false a, finIn_false b]
  | .seq _ a b | .bin _ _ a b | .onAbort _ a b => by
    simp only [finIn, exprInW4l, finIn_false a, finIn_false b]
  | .if_ _ c t e => by simp only [finIn, exprInW4l, finIn_false c, finIn_false t, finIn_false e]
  | .event _ e | .abort _ e => by simp only [finIn, exprInW4l, finIn_false e]
  | .call _ _ _ _ args | .perform _ _ _ args | .variant _ _ _ args => by
    simp only [finIn, exprInW4l, finsIn_false args]
  | .with_ _ _ _ _ args body => by
    simp only [finIn, exprInW4l, finsIn_false args, finIn_false body, Bool.not_false, Bool.true_and]
  | .match_ _ none x pats bodies => by
    simp only [finIn, exprInW4l, finIn_false x, finsIn_false bodies]
  | .borrow _ (.var _) | .borrow _ (.selfField _) | .borrow _ (.deref _) | .borrow _ (.field ..)
  | .borrow _ (.gen ..) => rfl
  | .match_ _ (some _) .. | .resume .. | .cancel .. | .destroyCaps .. | .queue _ | .push ..
  | .pop .. | .dropEmpty .. | .fieldLit .. | .project .. | .borrowMut .. | .new .. | .arena ..
  | .activate .. | .allocRef .. | .tracked .. | .pool .. | .genNew .. | .genGet .. | .genSet ..
  | .genFree .. | .genLive .. => rfl
  | .unit _ | .int .. | .bool .. | .str .. | .coin _ | .read .. | .structLit .. | .destroy ..
  | .discard .. | .forget .. => rfl
theorem finsIn_false : ∀ es : List Expr, finsIn false es = exprsInW4l es
  | [] => rfl
  | e :: es => by simp only [finsIn, exprsInW4l, finIn_false e, finsIn_false es]
end

mutual
theorem finTail_false (k : String) : ∀ e : Expr, finTail false k e = tailInW4l k e
  | .resume _ _ v => by simp only [finTail, tailInW4l, finIn_false v]
  | .cancel .. => rfl
  | .let_ _ _ ann a b => by simp only [finTail, tailInW4l, finIn_false a, finTail_false k b]
  | .seq _ a b => by simp only [finTail, tailInW4l, finIn_false a, finTail_false k b]
  | .if_ _ c t e => by
    simp only [finTail, tailInW4l, finIn_false c, finTail_false k t, finTail_false k e]
  | .match_ _ none x pats bodies => by
    simp only [finTail, tailInW4l, finIn_false x, finTails_false k bodies]
  | .match_ _ (some _) .. => by simp only [finTail, tailInW4l, finIn_false]
  | .unit _ | .int .. | .bool .. | .str .. | .read .. | .bin .. | .structLit .. | .destroy ..
  | .destroyCaps .. | .discard .. | .forget .. | .borrow .. | .assign .. | .call .. | .perform ..
  | .with_ .. | .variant .. | .onAbort .. | .abort .. | .coin _ | .event .. | .queue _ | .push ..
  | .pop .. | .dropEmpty .. | .fieldLit .. | .project .. | .borrowMut .. | .new .. | .arena ..
  | .activate .. | .allocRef .. | .tracked .. | .pool .. | .genNew .. | .genGet .. | .genSet ..
  | .genFree .. | .genLive .. => by
    simp only [finTail, tailInW4l, finIn_false]
theorem finTails_false (k : String) : ∀ es : List Expr, finTails false k es = tailsInW4l k es
  | [] => rfl
  | e :: es => by simp only [finTails, tailsInW4l, finTail_false k e, finTails_false k es]
end

mutual
theorem exprInW4b_of_finIn {fb : Bool} : ∀ e : Expr, finIn fb e = true → exprInW4b e = true
  | .assign _ _ e, h => by
    simp only [finIn] at h; simp only [exprInW4b, exprInW4b_of_finIn e h]
  | .let_ _ _ ann a b, h => by
    simp only [finIn, Bool.and_eq_true] at h
    simp only [exprInW4b, Bool.and_eq_true]
    exact ⟨⟨h.1.1, exprInW4b_of_finIn a h.1.2⟩, exprInW4b_of_finIn b h.2⟩
  | .seq _ a b, h | .bin _ _ a b, h | .onAbort _ a b, h => by
    simp only [finIn, Bool.and_eq_true] at h
    simp only [exprInW4b, exprInW4b_of_finIn a h.1, exprInW4b_of_finIn b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [finIn, Bool.and_eq_true] at h
    simp only [exprInW4b, exprInW4b_of_finIn c h.1.1, exprInW4b_of_finIn t h.1.2,
      exprInW4b_of_finIn e h.2, Bool.and_self]
  | .event _ e, h | .abort _ e, h => by
    simp only [finIn] at h; simp only [exprInW4b, exprInW4b_of_finIn e h]
  | .call _ _ _ _ args, h | .perform _ _ _ args, h | .variant _ _ _ args, h => by
    simp only [finIn] at h; simp only [exprInW4b, exprsInW4b_of_finsIn args h]
  | .with_ _ _ _ _ args body, h => by
    simp only [finIn, Bool.and_eq_true] at h
    simp only [exprInW4b, exprsInW4b_of_finsIn args h.1.2, exprInW4b_of_finIn body h.2,
      Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [finIn, Bool.and_eq_true] at h
    simp only [exprInW4b, h.1.1, exprInW4b_of_finIn x h.1.2, exprsInW4b_of_finsIn bodies h.2,
      Bool.and_self]
  | .borrow _ (.var _), _ | .borrow _ (.selfField _), _ => rfl
  | .borrow _ (.deref _), h => by simp [finIn] at h
  | .match_ _ (some _) .., h | .resume .., h | .cancel .., h
  | .destroyCaps .., h | .queue _, h | .push .., h | .pop .., h | .dropEmpty .., h => by
    simp [finIn] at h
  | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .coin _, _ | .read .., _
  | .structLit .., _ | .destroy .., _ | .discard .., _ | .forget .., _ => rfl
theorem exprsInW4b_of_finsIn {fb : Bool} : ∀ es : List Expr, finsIn fb es = true →
    exprsInW4b es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [finsIn, Bool.and_eq_true] at h
    simp only [exprsInW4b, exprInW4b_of_finIn e h.1, exprsInW4b_of_finsIn es h.2, Bool.and_self]
end

/-- Handler `h`'s `finally` borrows-capable form: `finIn true` code (no `with`). -/
def finB (h : HandlerDecl) : Bool := h.finBody.any (finIn true)

/-- Every handler's clause bodies are `exprInW4b`/`tailInW4b` code; `finally` is `exprInW4b` code
for a `shared` handler, `finIn true` (`&self.f`, no `with`) or `exprInW4l` code otherwise. -/
def handlerInW4f (h : HandlerDecl) : Bool :=
  h.fields.all (tyW2 ·.ty) &&
    h.clauses.all (fun cl => cl.params.all (tyW2 ·.ty) &&
      match cl.cont with
      | some k => kindS cl.kind && k != "self" && !cl.params.any (·.name == k) && tailInW4b k cl.body
      | none => !kindS cl.kind && exprInW4b cl.body) &&
    (if h.shared then h.finBody.all exprInW4b
     else h.finBody.all fun fb => finIn true fb || exprInW4l fb)

/-- Kernel W₄ with borrows of locals and of handler state in clauses and `finally` (an exclusive
handler's `finally` that borrows installs no `with`): `inW4e` with `handlerInW4f` handlers. -/
def inW4f (p : Program) : Bool :=
  p.fns.all (fun fd => exprInW4l fd.body && fd.params.all (tyW2 ·.ty) && retW2 fd.ret) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all handlerInW4f &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW2 ·.ty) && retW2 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    guardsOk p

theorem handlerInW4f_of_w4e {h : HandlerDecl} (hh : handlerInW4e h = true) :
    handlerInW4f h = true := by
  unfold handlerInW4e at hh
  unfold handlerInW4f
  simp only [Bool.and_eq_true] at hh ⊢
  refine ⟨hh.1, ?_⟩
  have h2 := hh.2
  split at h2
  · next hs => simpa [hs] using h2
  · next hs =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
    revert h2; cases h.finBody <;> simp
    exact fun h' => .inr h'

theorem inW4f_of_inW4e {p : Program} (h : inW4e p = true) : inW4f p = true := by
  simp only [inW4e, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, hg⟩ := h
  simp only [inW4f, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨hfn, hst⟩, fun h hh' => handlerInW4f_of_w4e (hh h hh')⟩, heff⟩, hen⟩, hg⟩

/-! ### Borrow parameters (5c-param, decision W4o-2)

A function may take one borrow parameter, its last: `chkArgs` then pushes and pops the borrow
operand's pending pseudo-local with no operand evaluated in between. Results stay W₂. A function
with a borrow parameter holds no guard (its context's borrow is live). If any function takes a
borrow, no handler has fields, so a parameter's referent is a cell below the callee. -/

/-- A function's parameters: of W₂ types but the last, which may be a borrow (`tyW4`). -/
def paramsP (ps : List Param) : Bool := ps.dropLast.all (tyW2 ·.ty) && ps.getLast?.all (tyW4 ·.ty)

/-- The function takes a borrow parameter. -/
def fnRef (fd : FnDecl) : Bool := fd.params.any (isRefTy ·.ty)

/-- Kernel W₄ with borrow parameters of functions (5c-param): `inW4f` with `paramsP` parameters. -/
def inW4p (p : Program) : Bool :=
  p.fns.all (fun fd => exprInW4l fd.body && paramsP fd.params && retW2 fd.ret &&
      (!fnRef fd || !hasGuard fd.body)) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all handlerInW4f &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW2 ·.ty) && retW2 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    guardsOk p && (!p.fns.any fnRef || p.handlers.all (·.fields.isEmpty))

theorem paramsP_of_w2 {ps : List Param} (h : ps.all (tyW2 ·.ty) = true) : paramsP ps = true := by
  simp only [List.all_eq_true] at h
  simp only [paramsP, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun q hq => h q (List.dropLast_subset _ hq), ?_⟩
  cases hl : ps.getLast? with
  | none => rfl
  | some q => simpa using tyW4_of_tyW2 (h q (List.mem_of_getLast? hl))

theorem fnRef_of_w2 {fd : FnDecl} (h : fd.params.all (tyW2 ·.ty) = true) : fnRef fd = false := by
  simp only [List.all_eq_true] at h
  simp only [fnRef, List.any_eq_false]
  intro q hq hr
  have := h q hq
  cases hq' : q.ty <;> simp_all [tyW2, isRefTy]

theorem inW4p_of_inW4f {p : Program} (h : inW4f p = true) : inW4p p = true := by
  simp only [inW4f, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, hg⟩ := h
  have hnr : ∀ fd ∈ p.fns, fnRef fd = false := fun fd hfd => by
    have := (hfn fd hfd).1.2; exact fnRef_of_w2 (by simpa [List.all_eq_true] using this)
  simp only [inW4p, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨fun fd hfd => ?_, hst⟩, hh⟩, heff⟩, hen⟩, hg⟩, ?_⟩
  · obtain ⟨⟨hb, hp⟩, hr⟩ := hfn fd hfd
    exact ⟨⟨⟨hb, paramsP_of_w2 (by simpa [List.all_eq_true] using hp)⟩, hr⟩, by simp [hnr fd hfd]⟩
  · have : p.fns.any fnRef = false := List.any_eq_false.mpr fun fd hfd h => by
      rw [hnr fd hfd] at h; cases h
    simp [this]

/-! ### Borrow results (5c-res-a, decision W4r-1)

A function's result may be a borrow. A function that returns one takes no capability, so a call's
result borrows only what its operands reach (`callBorrows` is empty). If any function takes or
returns a borrow, no handler has fields, so every borrow a callee reaches through its parameters
is a cell below it. -/

/-- The function's result: W₄, and a borrow only if it takes no capability. -/
def retR (fd : FnDecl) : Bool := retW4 fd.ret && (!isRefTy fd.ret || fd.caps.isEmpty)

/-- The function's signature has a borrow: a parameter or its result. -/
def fnSigRef (fd : FnDecl) : Bool := fnRef fd || isRefTy fd.ret

/-- Kernel W₄ with borrow results of functions (5c-res-a): `inW4p` with `retR` results. -/
def inW4r (p : Program) : Bool :=
  p.fns.all (fun fd => exprInW4l fd.body && paramsP fd.params && retR fd &&
      (!fnRef fd || !hasGuard fd.body)) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all handlerInW4f &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW2 ·.ty) && retW2 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    guardsOk p && (!p.fns.any fnSigRef || p.handlers.all (·.fields.isEmpty))

theorem isRefTy_of_retW2' {t : Ty} (h : retW2 t = true) : isRefTy t = false := by
  cases t with
  | ref u | refMut u => revert h; simp only [retW2, tyW2, Bool.or_false]; intro h; cases h
  | _ => rfl

theorem retR_of_w2 {fd : FnDecl} (h : retW2 fd.ret = true) : retR fd = true := by
  have hr := isRefTy_of_retW2' h
  have hw : retW4 fd.ret = true := by
    unfold retW4; unfold retW2 at h
    simp only [Bool.or_eq_true] at h ⊢
    exact h.imp_right tyW4_of_tyW2
  simp [retR, hw, hr]

theorem inW4r_of_inW4p {p : Program} (h : inW4p p = true) : inW4r p = true := by
  simp only [inW4p, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, hg⟩, hnf⟩ := h
  have hret : ∀ fd ∈ p.fns, isRefTy fd.ret = false := fun fd hfd =>
    isRefTy_of_retW2' (hfn fd hfd).1.2
  simp only [inW4r, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨fun fd hfd => ?_, hst⟩, hh⟩, heff⟩, hen⟩, hg⟩, ?_⟩
  · obtain ⟨⟨⟨hb, hp⟩, hr⟩, hgd⟩ := hfn fd hfd
    exact ⟨⟨⟨hb, hp⟩, retR_of_w2 hr⟩, hgd⟩
  · have : p.fns.any fnSigRef = p.fns.any fnRef := by
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      exact ⟨fun ⟨fd, hfd, h⟩ => ⟨fd, hfd, by simpa [fnSigRef, hret fd hfd] using h⟩,
        fun ⟨fd, hfd, h⟩ => ⟨fd, hfd, by simp [fnSigRef, h]⟩⟩
    rw [this]; exact hnf

/-! ### Borrow operands that are not last (5c-res-b, decision W4r-2)

A function may take borrow parameters anywhere, several of them. `chkArgs` holds each evaluated
borrow operand as a pending pseudo-local `""` while the later operands are checked above it, which
the machine's environment does not bind; so a call's operands after its first borrow operand are
atomic (`atomic`: they leave the context as `chk` found it but for moving a named local, abort
nowhere and name no pseudo-local), checked per call site against the callee's parameter types
(`argsIn`, a code predicate the configuration typing carries beside `exprInW4b`). -/

/-- An operand checked the same above pending pseudo-locals: a literal, `coin()`, `Name {}`, a read
or `&` of a named local. -/
def atomic : Expr → Bool
  | .unit _ | .int .. | .bool .. | .str .. | .coin _ | .structLit .. => true
  | .read _ (.var x) | .borrow _ (.var x) => x != ""
  | _ => false

/-- The operands at the parameter types `ts` are atomic (those beyond `ts` are no operands). -/
def atomsTs : List Ty → List Expr → Bool
  | _ :: ts, e :: es => atomic e && atomsTs ts es
  | _, _ => true

/-- The operands after the first one at a borrow parameter type are atomic. -/
def argsOkTs : List Ty → List Expr → Bool
  | t :: ts, _ :: es => if isRefTy t then atomsTs ts es else argsOkTs ts es
  | _, _ => true

/-- Parameter types by name (5c-res-b, 5c-op-a): a function's (none for an unknown one), and
those of every op of that name (a perform names its op, not its effect). -/
structure Sigs where
  fn : String → List Ty
  op : String → List (List Ty)
  /-- Fields `&self.f` may be taken of (`fieldB`, decision 795). -/
  fb : String → Bool

/-- Type `t` may hold a borrow of a `u`: it is `&u`, `&&u`, …, or a borrow of such a type. -/
def refTo (u : Ty) : Ty → Bool
  | .ref t => decide (t = u) || refTo u t
  | _ => false

/-- Some function or op parameter may hold a borrow of a `u` (decision 795). -/
def paramRefTo (p : Program) (u : Ty) : Bool :=
  p.fns.any (·.params.any fun q => refTo u q.ty) ||
    p.effects.any (·.ops.any (·.params.any fun q => refTo u q.ty))

/-- `&self.f` may be taken (decision 795): no handler field named `f` is of a type some function or
op parameter may hold a borrow of. Code that takes `&self.f` only of such fields hands no field to a
parameter: a borrow of a field is of the field's type. -/
def fieldB (p : Program) (f : String) : Bool :=
  !p.handlers.any (·.fields.any fun q => q.name == f && paramRefTo p q.ty)

theorem isRefTy_of_refTo {u t : Ty} (h : refTo u t = true) : isRefTy t = true := by
  cases t <;> simp_all [refTo, isRefTy]

/-- Where no function or op parameter is a borrow, or no handler has fields, every field may be
borrowed. -/
theorem fieldB_of {p : Program}
    (hop : ∀ ed ∈ p.effects, ∀ od ∈ ed.ops, ∀ q ∈ od.params, isRefTy q.ty = false)
    (hfn : (∀ fd ∈ p.fns, ∀ q ∈ fd.params, isRefTy q.ty = false) ∨
      p.handlers.all (·.fields.isEmpty) = true) (f : String) : fieldB p f = true := by
  simp only [fieldB, Bool.not_eq_true', List.any_eq_false]
  intro hd hhd hq
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hq
  obtain ⟨q, hq, -, hr⟩ := hq
  rcases hfn with hfn | hfn
  · simp only [paramRefTo, Bool.or_eq_true, List.any_eq_true] at hr
    rcases hr with ⟨fd, hfd, r, hr, h⟩ | ⟨ed, hed, od, hod, r, hr, h⟩
    · have := isRefTy_of_refTo h; rw [hfn fd hfd r hr] at this; cases this
    · have := isRefTy_of_refTo h; rw [hop ed hed od hod r hr] at this; cases this
  · simp only [List.all_eq_true, List.isEmpty_iff] at hfn
    rw [hfn hd hhd] at hq; cases hq

theorem refTo_self (u : Ty) : refTo u (.ref u) = true := by simp [refTo]

theorem refTo_ref {u t : Ty} (h : refTo u t = true) : refTo u (.ref t) = true := by simp [refTo, h]

/-- A field `&self.f` may be taken of is of no type a parameter may hold a borrow of. -/
theorem paramRefTo_of_fieldB {p : Program} {f : String} (h : fieldB p f = true) {hd : HandlerDecl}
    (hhd : hd ∈ p.handlers) {q : Param} (hq : q ∈ hd.fields) (hn : q.name = f) :
    paramRefTo p q.ty = false := by
  cases hr : paramRefTo p q.ty
  · rfl
  · have : p.handlers.any (·.fields.any fun q => q.name == f && paramRefTo p q.ty) = true :=
      List.any_eq_true.mpr ⟨hd, hhd, List.any_eq_true.mpr ⟨q, hq, by simp [hn, hr]⟩⟩
    simp [fieldB, this] at h

/-- A program's parameter types by name, and the fields `&self.f` may be taken of. -/
def sigOf (p : Program) : Sigs :=
  ⟨fun f => ((findFn p f).map fun fd => fd.params.map (·.ty)).getD [],
   fun op => ((p.effects.flatMap (·.ops)).filter (·.name == op)).map fun od => od.params.map (·.ty),
   fieldB p⟩

mutual
/-- Every call and perform in `e` has its operands after its first borrow operand atomic
(`argsOkTs` at the callee's parameter types `sig.fn f`, or at those of every op named `op`), and
every `&self.f` in it is of a field `sig.fb` admits (decision 795). -/
def argsIn (sig : Sigs) : Expr → Bool
  | .unit _ | .int .. | .bool .. | .str .. | .read .. | .structLit .. | .destroy ..
  | .destroyCaps .. | .discard .. | .forget .. | .borrow _ (.var _) | .borrow _ (.deref _)
  | .borrow _ (.field ..) | .borrow _ (.gen ..) | .borrowMut .. | .cancel .. | .coin _ | .queue _
  | .push .. | .pop .. | .dropEmpty .. => true
  | .borrow _ (.selfField f) => sig.fb f
  | .let_ _ _ _ a b | .seq _ a b | .bin _ _ a b | .onAbort _ a b => argsIn sig a && argsIn sig b
  | .if_ _ c t e => argsIn sig c && argsIn sig t && argsIn sig e
  | .assign _ _ e | .abort _ e | .resume _ _ e | .event _ e => argsIn sig e
  | .call _ f _ _ args => argsOkTs (sig.fn f) args && argsIns sig args
  | .perform _ _ op args => (sig.op op).all (argsOkTs · args) && argsIns sig args
  | .variant _ _ _ args => argsIns sig args
  | .fieldLit _ _ _ args => argsIns sig args
  | .project _ x _ | .new _ _ x | .activate _ _ x | .allocRef _ _ _ x => argsIn sig x
  | .arena .. | .tracked .. | .pool .. | .genNew .. | .genGet ..
  | .genSet .. | .genFree .. | .genLive .. => true
  | .with_ _ _ _ _ args body => argsIns sig args && argsIn sig body
  | .match_ _ _ x _ bodies => argsIn sig x && argsIns sig bodies
/-- `argsIn` of each. -/
def argsIns (sig : Sigs) : List Expr → Bool
  | [] => true
  | e :: es => argsIn sig e && argsIns sig es
end

/-- No `raise` clause takes a borrow parameter: `naEnter` marks a continuation-less clause's `&T`
parameter, and a `raise` clause's argument, handed across the unwind, may borrow state the unwind
ends, which no invariant of the proofs follows (a boundary of the Lean fragment only). -/
def raiseNoRef (p : Program) : Bool :=
  p.handlers.all fun h => h.clauses.all fun cl => cl.kind != .raise || !cl.params.any (isRefTy ·.ty)

/-- Every function body, drop glue, clause body and `finally` of `p` is `argsIn` code, and no
`raise` clause takes a borrow parameter (`raiseNoRef`). -/
def progArgsOk (p : Program) : Bool :=
  p.fns.all (argsIn (sigOf p) ·.body) && p.structs.all (·.drop.all (argsIn (sigOf p))) &&
    (p.handlers.all fun h => h.clauses.all (argsIn (sigOf p) ·.body) &&
      h.finBody.all (argsIn (sigOf p))) && raiseNoRef p

/-- Kernel W₄ with borrow parameters of functions anywhere (5c-res-b): `inW4r` whose functions'
parameters are all of W₄ types, with `argsIn` code. -/
def inW4a (p : Program) : Bool :=
  p.fns.all (fun fd => exprInW4l fd.body && fd.params.all (tyW4 ·.ty) && retR fd &&
      (!fnRef fd || !hasGuard fd.body)) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all handlerInW4f &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW2 ·.ty) && retW2 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    guardsOk p && (!p.fns.any fnSigRef || p.handlers.all (·.fields.isEmpty)) && progArgsOk p

/-- Operands at parameter types of which only the last may be a borrow: `argsOkTs` holds. -/
theorem argsOkTs_of_last : ∀ {ts : List Ty} (es : List Expr), (∀ t ∈ ts.dropLast, isRefTy t = false) →
    argsOkTs ts es = true
  | [], _, _ => by simp [argsOkTs]
  | _ :: _, [], _ => by simp [argsOkTs]
  | t :: ts, _ :: es, h => by
    simp only [argsOkTs]
    cases ts with
    | nil => cases hr : isRefTy t <;> simp [atomsTs, argsOkTs]
    | cons t' ts' =>
      have ht : isRefTy t = false := h t (by simp)
      simp only [ht, Bool.false_eq_true, ite_false]
      exact argsOkTs_of_last es fun u hu => h u (by
        rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hu)

mutual
/-- Where every signature has a borrow parameter only last and every field may be borrowed, all
code is `argsIn` code. -/
theorem argsIn_of_last {sig : Sigs} (h : ∀ f, ∀ t ∈ (sig.fn f).dropLast, isRefTy t = false)
    (ho : ∀ op, ∀ ts ∈ sig.op op, ∀ t ∈ ts.dropLast, isRefTy t = false) (hb : ∀ f, sig.fb f = true) :
    ∀ e : Expr, argsIn sig e = true
  | .unit _ | .int .. | .bool .. | .str .. | .read .. | .structLit .. | .destroy ..
  | .destroyCaps .. | .discard .. | .forget .. | .borrow _ (.var _) | .borrow _ (.deref _)
  | .borrow _ (.field ..) | .borrow _ (.gen ..) | .borrowMut .. | .cancel .. | .coin _ | .queue _
  | .push .. | .pop .. | .dropEmpty .. => by
    simp [argsIn]
  | .borrow _ (.selfField f) => by simp [argsIn, hb f]
  | .project _ x _ | .new _ _ x | .activate _ _ x | .allocRef _ _ _ x => by
    simp [argsIn, argsIn_of_last h ho hb x]
  | .arena .. | .tracked .. | .pool .. | .genNew .. | .genGet ..
  | .genSet .. | .genFree .. | .genLive .. => by simp [argsIn]
  | .let_ _ _ _ a b | .seq _ a b | .bin _ _ a b | .onAbort _ a b => by
    simp [argsIn, argsIn_of_last h ho hb a, argsIn_of_last h ho hb b]
  | .if_ _ c t e => by
    simp [argsIn, argsIn_of_last h ho hb c, argsIn_of_last h ho hb t, argsIn_of_last h ho hb e]
  | .assign _ _ e | .abort _ e | .resume _ _ e | .event _ e => by
    simp [argsIn, argsIn_of_last h ho hb e]
  | .call _ f _ _ args => by
    simp [argsIn, argsOkTs_of_last args (h f), argsIns_of_last h ho hb args]
  | .perform _ _ op args => by
    simp only [argsIn, argsIns_of_last h ho hb args, Bool.and_true, List.all_eq_true]
    exact fun ts hts => argsOkTs_of_last args (ho op ts hts)
  | .variant _ _ _ args => by simp [argsIn, argsIns_of_last h ho hb args]
  | .fieldLit _ _ _ args => by simp [argsIn, argsIns_of_last h ho hb args]
  | .with_ _ _ _ _ args body => by
    simp [argsIn, argsIns_of_last h ho hb args, argsIn_of_last h ho hb body]
  | .match_ _ _ x _ bodies => by
    simp [argsIn, argsIn_of_last h ho hb x, argsIns_of_last h ho hb bodies]
theorem argsIns_of_last {sig : Sigs} (h : ∀ f, ∀ t ∈ (sig.fn f).dropLast, isRefTy t = false)
    (ho : ∀ op, ∀ ts ∈ sig.op op, ∀ t ∈ ts.dropLast, isRefTy t = false) (hb : ∀ f, sig.fb f = true) :
    ∀ es : List Expr, argsIns sig es = true
  | [] => by simp [argsIns]
  | e :: es => by simp [argsIns, argsIn_of_last h ho hb e, argsIns_of_last h ho hb es]
end

theorem sigOf_last {p : Program} (h : ∀ fd ∈ p.fns, ∀ q ∈ fd.params.dropLast, isRefTy q.ty = false) :
    ∀ f, ∀ t ∈ ((sigOf p).fn f).dropLast, isRefTy t = false := by
  intro f t ht
  unfold sigOf at ht
  cases hf : findFn p f with
  | none => simp [hf] at ht
  | some fd =>
    simp only [hf, Option.map_some, Option.getD_some] at ht
    rw [← List.map_dropLast] at ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    exact h fd (List.mem_of_find?_eq_some hf) q hq

/-- An op's parameter types are among those `sigOf` lists for its name. -/
theorem sigOf_op {p : Program} {ed : EffectDecl} (hed : ed ∈ p.effects) {od : OpDecl}
    (hod : od ∈ ed.ops) : od.params.map (·.ty) ∈ (sigOf p).op od.name := by
  simp only [sigOf, List.mem_map, List.mem_filter, List.mem_flatMap]
  exact ⟨od, ⟨⟨ed, hed, hod⟩, by simp⟩, rfl⟩

theorem sigOf_op_last {p : Program}
    (h : ∀ ed ∈ p.effects, ∀ od ∈ ed.ops, ∀ q ∈ od.params.dropLast, isRefTy q.ty = false) :
    ∀ op, ∀ ts ∈ (sigOf p).op op, ∀ t ∈ ts.dropLast, isRefTy t = false := by
  intro op ts hts t ht
  simp only [sigOf, List.mem_map, List.mem_filter, List.mem_flatMap] at hts
  obtain ⟨od, ⟨⟨ed, hed, hod⟩, -⟩, rfl⟩ := hts
  rw [← List.map_dropLast] at ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
  exact h ed hed od hod q hq

theorem isRefTy_of_tyW2' {t : Ty} (h : tyW2 t = true) : isRefTy t = false := by
  cases t <;> simp_all [tyW2, isRefTy]

/-- Clauses whose parameters are of W₂ types take no borrow. -/
theorem raiseNoRef_of_w2 {p : Program}
    (h : ∀ hd ∈ p.handlers, ∀ cl ∈ hd.clauses, ∀ q ∈ cl.params, tyW2 q.ty = true) :
    raiseNoRef p = true := by
  simp only [raiseNoRef, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.any_eq_false]
  exact fun hd hhd cl hcl => .inr fun q hq => by simp [isRefTy_of_tyW2' (h hd hhd cl hcl q hq)]

theorem progArgsOk_of_last {p : Program}
    (h : ∀ fd ∈ p.fns, ∀ q ∈ fd.params.dropLast, isRefTy q.ty = false)
    (hop : ∀ ed ∈ p.effects, ∀ od ∈ ed.ops, ∀ q ∈ od.params.dropLast, isRefTy q.ty = false)
    (hfb : ∀ f, fieldB p f = true) (hr : raiseNoRef p = true) : progArgsOk p = true := by
  have ha := argsIn_of_last (sigOf_last h) (sigOf_op_last hop) (by simpa [sigOf] using hfb)
  have ho : ∀ o : Option Expr, o.all (argsIn (sigOf p)) = true := fun o => by cases o <;> simp [ha]
  simp [progArgsOk, ha, ho, hr]

theorem inW4a_of_inW4r {p : Program} (h : inW4r p = true) : inW4a p = true := by
  simp only [inW4r, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, hg⟩, hnf⟩ := h
  have hlast : ∀ fd ∈ p.fns, ∀ q ∈ fd.params.dropLast, isRefTy q.ty = false := fun fd hfd q hq => by
    have := (hfn fd hfd).1.1.2
    simp only [paramsP, Bool.and_eq_true, List.all_eq_true] at this
    exact isRefTy_of_tyW2' (this.1 q hq)
  have hop : ∀ ed ∈ p.effects, ∀ od ∈ ed.ops, ∀ q ∈ od.params.dropLast, isRefTy q.ty = false :=
    fun ed hed od hod q hq => isRefTy_of_tyW2' ((heff ed hed od hod).1 q (List.dropLast_subset _ hq))
  simp only [inW4a, Bool.and_eq_true, List.all_eq_true]
  have hfb : ∀ f, fieldB p f = true := fieldB_of
    (fun ed hed od hod q hq => isRefTy_of_tyW2' ((heff ed hed od hod).1 q hq)) (by
      cases hr : p.fns.any fnSigRef
      · refine .inl fun fd hfd q hq => ?_
        simp only [List.any_eq_false, fnSigRef, fnRef, Bool.or_eq_true, List.any_eq_true,
          not_or, not_exists, not_and] at hr
        cases hq' : isRefTy q.ty
        · rfl
        · exact absurd hq' ((hr fd hfd).1 q hq)
      · rw [hr] at hnf; exact .inr (by simpa using hnf))
  refine ⟨⟨⟨⟨⟨⟨⟨fun fd hfd => ?_, hst⟩, hh⟩, heff⟩, hen⟩, hg⟩, hnf⟩,
    progArgsOk_of_last hlast hop hfb (raiseNoRef_of_w2 fun hd hhd cl hcl q hq => by
      have hb := hh hd hhd
      unfold handlerInW4f at hb
      simp only [Bool.and_eq_true, List.all_eq_true] at hb
      exact (hb.1.2 cl hcl).1 q hq)⟩
  obtain ⟨⟨⟨hb, hp⟩, hr⟩, hgd⟩ := hfn fd hfd
  refine ⟨⟨⟨hb, fun q hq => ?_⟩, hr⟩, hgd⟩
  simp only [paramsP, Bool.and_eq_true, List.all_eq_true] at hp
  have hne : fd.params ≠ [] := List.ne_nil_of_mem hq
  rw [← List.dropLast_concat_getLast hne] at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact tyW4_of_tyW2 (hp.1 q hq)
  · simp only [List.mem_singleton] at hq; subst hq
    have := hp.2; rw [List.getLast?_eq_some_getLast hne] at this; simpa using this

/-! ### Op and clause borrow parameters (5c-op-a, DEC-W4t-1)

An op's and a clause's parameters may be borrows; op results stay W₂. A clause's borrow parameter
points into the perform site's frame, below the clause (`clauseCtxW`'s `frame` origin), as a
function's into `ext`. A clause with a borrow parameter holds no guard, as a function's; a
perform's operands after its first borrow operand are atomic, as a call's (`argsIn`). If any
function, op or clause signature has a borrow, no handler has fields, so every borrow a unit
reaches through its parameters is a cell below it. -/

/-- The clause takes a borrow parameter. -/
def clauseRef (cl : Clause) : Bool := cl.params.any (isRefTy ·.ty)

/-- A handler of 5c-op-a: `handlerInW4f` with clause parameters of W₄ types, and no guard in a
clause that takes a borrow. -/
def handlerInW4oa (h : HandlerDecl) : Bool :=
  h.fields.all (tyW2 ·.ty) &&
    h.clauses.all (fun cl => cl.params.all (tyW4 ·.ty) && (!clauseRef cl || !hasGuard cl.body) &&
      match cl.cont with
      | some k => kindS cl.kind && k != "self" && !cl.params.any (·.name == k) && tailInW4b k cl.body
      | none => !kindS cl.kind && exprInW4b cl.body) &&
    (if h.shared then h.finBody.all exprInW4b
     else h.finBody.all fun fb => finIn true fb || exprInW4l fb)

/-- Some function, op or clause signature of `p` has a borrow. -/
def sigsRef (p : Program) : Bool :=
  p.fns.any fnSigRef || p.effects.any (·.ops.any fun od => od.params.any (isRefTy ·.ty)) ||
    p.handlers.any (·.clauses.any clauseRef)

/-- Kernel W₄ with borrow parameters of ops and clauses (5c-op-a): `inW4a` whose ops and clauses
take W₄ parameters, with `handlerInW4oa` handlers, and no handler fields beside any signature
borrow. -/
def inW4oa (p : Program) : Bool :=
  p.fns.all (fun fd => exprInW4l fd.body && fd.params.all (tyW4 ·.ty) && retR fd &&
      (!fnRef fd || !hasGuard fd.body)) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all handlerInW4oa &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW4 ·.ty) && retW2 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    guardsOk p && (!sigsRef p || p.handlers.all (·.fields.isEmpty)) && progArgsOk p

theorem clauseRef_of_w2 {cl : Clause} (h : ∀ q ∈ cl.params, tyW2 q.ty = true) :
    clauseRef cl = false := by
  simp only [clauseRef, List.any_eq_false]
  exact fun q hq hr => by rw [isRefTy_of_tyW2' (h q hq)] at hr; cases hr

theorem handlerInW4oa_of_w4f {h : HandlerDecl} (hh : handlerInW4f h = true) :
    handlerInW4oa h = true := by
  unfold handlerInW4f at hh
  unfold handlerInW4oa
  simp only [Bool.and_eq_true, List.all_eq_true] at hh ⊢
  refine ⟨⟨hh.1.1, fun cl hcl => ?_⟩, hh.2⟩
  obtain ⟨hp, hb⟩ := hh.1.2 cl hcl
  refine ⟨⟨fun q hq => tyW4_of_tyW2 (hp q hq), by simp [clauseRef_of_w2 hp]⟩, hb⟩

theorem inW4oa_of_inW4a {p : Program} (h : inW4a p = true) : inW4oa p = true := by
  simp only [inW4a, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, hg⟩, hnf⟩, hargs⟩ := h
  have hsr : sigsRef p = p.fns.any fnSigRef := by
    have h2 : p.effects.any (·.ops.any fun od => od.params.any (isRefTy ·.ty)) = false := by
      simp only [List.any_eq_false]
      intro ed hed hany
      obtain ⟨od, hod, hq⟩ := List.any_eq_true.mp hany
      obtain ⟨q, hq, hr⟩ := List.any_eq_true.mp hq
      rw [isRefTy_of_tyW2' ((heff ed hed od hod).1 q hq)] at hr; cases hr
    have h3 : p.handlers.any (·.clauses.any clauseRef) = false := by
      simp only [List.any_eq_false]
      intro hd hhd hany
      obtain ⟨cl, hcl, hr⟩ := List.any_eq_true.mp hany
      have hb := hh hd hhd
      unfold handlerInW4f at hb
      simp only [Bool.and_eq_true, List.all_eq_true] at hb
      rw [clauseRef_of_w2 (hb.1.2 cl hcl).1] at hr; cases hr
    simp [sigsRef, h2, h3]
  simp only [inW4oa, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨hfn, hst⟩, fun hd hhd => handlerInW4oa_of_w4f (hh hd hhd)⟩,
    fun ed hed od hod => ?_⟩, hen⟩, hg⟩, by rw [hsr]; exact hnf⟩, hargs⟩
  obtain ⟨hp, hr⟩ := heff ed hed od hod
  exact ⟨fun q hq => tyW4_of_tyW2 (hp q hq), hr⟩

/-! ### Op results that borrow the frame (5c-op-b, DEC-W4t-1)

An op's result may be a borrow. Where one is, the program has no handler state (`stateful p =
false`: no fields, no `shared` handler), so every capability is a `.cap` entry, a perform's result
borrows only what its operands reach (`chk`'s `.cap` arm), and a clause's value borrows only its
parameters' referents (`frame`); and no unit holds a guard (guarded code keeps every borrow dead,
which a perform's result borrowing an instance's state would not, `chk`'s `.inst` arm). -/

/-- Some op of `p` returns a borrow. -/
def opRetRef (p : Program) : Bool := p.effects.any (·.ops.any fun od => isRefTy od.ret)

/-- No unit body of `p` holds a guard. -/
def noGuards (p : Program) : Bool :=
  p.fns.all (!hasGuard ·.body) && p.structs.all (·.drop.all (!hasGuard ·)) &&
    p.handlers.all fun h => h.clauses.all (!hasGuard ·.body) && h.finBody.all (!hasGuard ·)

/-- Kernel W₄ with op results that borrow the frame (5c-op-b): `inW4oa` whose op results are of
W₄ result types, without handler state or guards once one is a borrow. -/
def inW4ob (p : Program) : Bool :=
  p.fns.all (fun fd => exprInW4l fd.body && fd.params.all (tyW4 ·.ty) && retR fd &&
      (!fnRef fd || !hasGuard fd.body)) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all handlerInW4oa &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW4 ·.ty) && retW4 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    guardsOk p && (!sigsRef p || p.handlers.all (·.fields.isEmpty)) && progArgsOk p &&
    (!opRetRef p || (!stateful p && noGuards p))

theorem inW4ob_of_inW4oa {p : Program} (h : inW4oa p = true) : inW4ob p = true := by
  simp only [inW4oa, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, hg⟩, hnf⟩, hargs⟩ := h
  have hor : opRetRef p = false := by
    simp only [opRetRef, List.any_eq_false]
    intro ed hed hany
    obtain ⟨od, hod, hr⟩ := List.any_eq_true.mp hany
    rw [isRefTy_of_retW2' (heff ed hed od hod).2] at hr; cases hr
  simp only [inW4ob, Bool.and_eq_true, List.all_eq_true, hor, Bool.not_false, Bool.true_or,
    and_true]
  exact ⟨⟨⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, fun ed hed od hod =>
    ⟨(heff ed hed od hod).1, retW4_of_retW2 (heff ed hed od hod).2⟩⟩, hen⟩, hg⟩, hnf⟩, hargs⟩

/-! ### Op results that borrow `shared` handler state (5c-op-c-shared, DEC-W4w-1)

An op's result may borrow handler state where every handler with fields is `shared`: no clause
entry invalidates such a borrow (`checkAccess` skips `shared` state), so it stays valid while its
capability does. Still no unit holds a guard once an op returns a borrow. -/

/-- Every handler of `p` with fields is `shared`. -/
def sharedState (p : Program) : Bool := p.handlers.all fun h => h.fields.isEmpty || h.shared

/-- Kernel W₄ with op results that borrow `shared` handler state (5c-op-c-shared): `inW4ob` whose
op results may borrow where every handler with fields is `shared`. -/
def inW4ocs (p : Program) : Bool :=
  p.fns.all (fun fd => exprInW4l fd.body && fd.params.all (tyW4 ·.ty) && retR fd &&
      (!fnRef fd || !hasGuard fd.body)) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all handlerInW4oa &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW4 ·.ty) && retW4 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    guardsOk p && (!sigsRef p || p.handlers.all (·.fields.isEmpty)) && progArgsOk p &&
    (!opRetRef p || (noGuards p && (!stateful p || sharedState p)))

theorem inW4ocs_of_inW4ob {p : Program} (h : inW4ob p = true) : inW4ocs p = true := by
  simp only [inW4ob, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  simp only [inW4ocs, Bool.and_eq_true]
  refine ⟨h1, ?_⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at h2 ⊢
  rcases h2 with h2 | ⟨h3, h4⟩
  · exact .inl h2
  · exact .inr ⟨h4, .inl h3⟩

/-! ### Op results that borrow exclusive handler state (5c-op-c-excl, 5c-op-d; DEC-W4z2-1, -2)

An op's result may borrow exclusive handler state where no handler has a `raise` clause and none
has a `finally`: a use that may enter the borrowed instance kills the borrow (`Ctx.use`), at every
boundary such a use pushes; the boundaries no use pushes (a `finally`, a `raise` clause) do not
exist. 5c-op-c-excl (`inW4oc`) also asks that no function take a capability; 5c-op-d (`inW4o`)
drops that: a function's entry is covered by its call site's `modesOk` and `loanBad`. -/

/-- Some handler of `p` has a `raise` clause. -/
def hasRaise (p : Program) : Bool := p.handlers.any (·.clauses.any (·.kind == .raise))

/-- Some handler of `p` has a `finally`. -/
def hasFin (p : Program) : Bool := p.handlers.any (·.finBody.isSome)

/-- Where an op result may borrow exclusive handler state: no handler has a `raise` clause or a
`finally`. -/
def exclOK (p : Program) : Bool := !hasRaise p && !hasFin p

/-- Kernel W₄ with op results that borrow handler state (5c-op-c-excl): `inW4ocs` whose op results
may also borrow exclusive handler state in an `exclOK` program none of whose functions takes a
capability. -/
def inW4oc (p : Program) : Bool :=
  p.fns.all (fun fd => exprInW4l fd.body && fd.params.all (tyW4 ·.ty) && retR fd &&
      (!fnRef fd || !hasGuard fd.body)) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all handlerInW4oa &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW4 ·.ty) && retW4 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    guardsOk p && (!sigsRef p || p.handlers.all (·.fields.isEmpty)) && progArgsOk p &&
    (!opRetRef p || (noGuards p && (!stateful p || sharedState p ||
      (p.fns.all (·.caps.isEmpty) && exclOK p))))

theorem inW4oc_of_inW4ocs {p : Program} (h : inW4ocs p = true) : inW4oc p = true := by
  simp only [inW4ocs, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  simp only [inW4oc, Bool.and_eq_true]
  refine ⟨h1, ?_⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at h2 ⊢
  rcases h2 with h2 | ⟨h3, h4⟩
  · exact .inl h2
  · exact .inr ⟨h3, by rcases h4 with h4 | h4 <;> simp [h4]⟩

/-- Kernel W₄ with op results that borrow handler state, functions taking capabilities
(5c-op-d): `inW4oc` without its condition on functions' capabilities. -/
def inW4o (p : Program) : Bool :=
  p.fns.all (fun fd => exprInW4l fd.body && fd.params.all (tyW4 ·.ty) && retR fd &&
      (!fnRef fd || !hasGuard fd.body)) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all handlerInW4oa &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW4 ·.ty) && retW4 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    guardsOk p && (!sigsRef p || p.handlers.all (·.fields.isEmpty)) && progArgsOk p &&
    (!opRetRef p || (noGuards p && (!stateful p || sharedState p || exclOK p)))

theorem inW4o_of_inW4oc {p : Program} (h : inW4oc p = true) : inW4o p = true := by
  simp only [inW4oc, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  simp only [inW4o, Bool.and_eq_true]
  refine ⟨h1, ?_⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at h2 ⊢
  rcases h2 with h2 | ⟨h3, h4⟩
  · exact .inl h2
  · refine .inr ⟨h3, ?_⟩
    rcases h4 with (h4 | h4) | ⟨-, h4⟩
    · exact .inl (.inl h4)
    · exact .inl (.inr h4)
    · exact .inr h4

/-! ### Guards over borrows (5a′, decision 682)

`inW4o` without what kept guards and borrows apart: `guardsOk` (a unit that holds a guard takes no
borrow), a function or clause that takes a borrow holding no guard, and no guard once an op
returns a borrow. Since decision 799 `chk` runs a crossed guard on each abort record's own context
(`guardArrs`) and a guard holds no borrow local, so the guard is typed from what the abort that
crosses it arrives with. -/

/-- A handler of 5a′: `handlerInW4oa` whose clauses may hold guards beside borrow parameters. -/
def handlerInW4g (h : HandlerDecl) : Bool :=
  h.fields.all (tyW2 ·.ty) &&
    h.clauses.all (fun cl => cl.params.all (tyW4 ·.ty) &&
      match cl.cont with
      | some k => kindS cl.kind && k != "self" && !cl.params.any (·.name == k) && tailInW4b k cl.body
      | none => !kindS cl.kind && exprInW4b cl.body) &&
    (if h.shared then h.finBody.all exprInW4b
     else h.finBody.all fun fb => finIn true fb || exprInW4l fb)

/-- Kernel W₄ with guards over borrows (5a′): `inW4o` without its guard restrictions. -/
def inW4g (p : Program) : Bool :=
  p.fns.all (fun fd => exprInW4l fd.body && fd.params.all (tyW4 ·.ty) && retR fd) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all handlerInW4g &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW4 ·.ty) && retW4 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    (!sigsRef p || p.handlers.all (·.fields.isEmpty)) && progArgsOk p &&
    (!opRetRef p || (!stateful p || sharedState p || exclOK p))

theorem handlerInW4g_of_w4oa {h : HandlerDecl} (hh : handlerInW4oa h = true) :
    handlerInW4g h = true := by
  unfold handlerInW4oa at hh
  unfold handlerInW4g
  simp only [Bool.and_eq_true, List.all_eq_true] at hh ⊢
  exact ⟨⟨hh.1.1, fun cl hcl => ⟨(hh.1.2 cl hcl).1.1, (hh.1.2 cl hcl).2⟩⟩, hh.2⟩

theorem inW4g_of_inW4o {p : Program} (h : inW4o p = true) : inW4g p = true := by
  simp only [inW4o, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, -⟩, hnf⟩, hargs⟩, hR⟩ := h
  simp only [inW4g, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨fun fd hfd => (hfn fd hfd).1, hst⟩, fun h hh' => handlerInW4g_of_w4oa (hh h hh')⟩,
    heff⟩, hen⟩, hnf⟩, hargs⟩, ?_⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hR ⊢
  rcases hR with hR | ⟨-, hR⟩
  · exact .inl hR
  · exact .inr hR

/-! ### `finally` beside exclusive op results (decision 614's item, decision 684)

`inW4g` where an op result may borrow exclusive handler state in a program whose handlers have a
`finally`: only a `raise` clause still keeps them apart. `finally` enters what its handler was
supplied, and `check₂` kills the borrows of that state on the way out (`finUse`) and on every abort
record that crosses the `with` (`finArrs`); the proof carries those kills to the frames that run
`finally` (`FinCover`). -/

/-- Kernel W₄ with `finally` beside op results that borrow exclusive handler state: `inW4g` whose
exclusive op results ask only that no handler have a `raise` clause. -/
def inW4n (p : Program) : Bool :=
  p.fns.all (fun fd => exprInW4l fd.body && fd.params.all (tyW4 ·.ty) && retR fd) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all handlerInW4g &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW4 ·.ty) && retW4 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    (!sigsRef p || p.handlers.all (·.fields.isEmpty)) && progArgsOk p &&
    (!opRetRef p || (!stateful p || sharedState p || !hasRaise p))

theorem inW4n_of_inW4g {p : Program} (h : inW4g p = true) : inW4n p = true := by
  simp only [inW4g, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  simp only [inW4n, Bool.and_eq_true]
  refine ⟨h1, ?_⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true', exclOK, Bool.and_eq_true] at h2 ⊢
  rcases h2 with h2 | (h2 | h2) | ⟨h2, -⟩
  · exact .inl h2
  · exact .inr (.inl (.inl h2))
  · exact .inr (.inl (.inr h2))
  · exact .inr (.inr h2)

/-! ### By-borrow `match` (step 6, decision 686 and on)

The code predicates `exprInW4b`, `tailInW4b`, `finIn`, `finTail`, with the by-borrow `match`es
`mk` admits: `match &q {…}` (`&mut q` when `mt`) where `mk mt q`. Step 6a's `mtA p` admits
`match &x {…}` of a local where no signature has a borrow (so a borrow into a payload never leaves
its activation); 6b's `mtB p` also `match &mut x {…}`. In `finally` a `self.f` scrutinee needs
`fb`, as `&self.f` does. -/

/-- A local, as a place. -/
def placeVar : Place → Bool
  | .var _ => true
  | _ => false

/-- A field of `self`, as a place. -/
def placeSelf : Place → Bool
  | .selfField _ => true
  | _ => false

/-- Step 6a: `match &x {…}` of a local, where no signature has a borrow. -/
def mtA (p : Program) (mt : Bool) (q : Place) : Bool := !sigsRef p && !mt && placeVar q

/-- Step 6b: `match &x {…}` and `match &mut x {…}` of a local, where no signature has a borrow. -/
def mtB (p : Program) (_mt : Bool) (q : Place) : Bool := !sigsRef p && placeVar q

mutual
/-- `exprInW4b` with the by-borrow `match`es `mk` admits. -/
def exprInW4m (mk : Bool → Place → Bool) : Expr → Bool
  | .unit _ | .int .. | .bool .. | .str .. | .coin _ | .read .. | .structLit .. => true
  | .destroy .. | .discard .. | .forget .. | .borrow _ (.var _) | .borrow _ (.selfField _) => true
  -- decision 8120: `&mut x` of a local
  | .borrowMut _ (.var _) => true
  | .assign _ _ e => exprInW4m mk e
  | .let_ _ _ ann a b => ann.all tyW4 && exprInW4m mk a && exprInW4m mk b
  | .seq _ a b | .bin _ _ a b | .onAbort _ a b => exprInW4m mk a && exprInW4m mk b
  | .if_ _ c t e => exprInW4m mk c && exprInW4m mk t && exprInW4m mk e
  | .event _ e | .abort _ e => exprInW4m mk e
  | .call _ _ _ _ args | .perform _ _ _ args => exprsInW4m mk args
  | .with_ _ _ _ _ args body => exprsInW4m mk args && exprInW4m mk body
  | .variant _ _ _ args => exprsInW4m mk args
  | .fieldLit _ _ fs args => !fs.isEmpty && exprsInW4m mk args
  | .match_ _ none x pats bodies =>
    (pats.length == bodies.length) && exprInW4m mk x && exprsInW4m mk bodies
  | .match_ _ (some mt) (.read _ q) pats bodies =>
    mk mt q && (pats.length == bodies.length) && exprsInW4m mk bodies
  | _ => false
def exprsInW4m (mk : Bool → Place → Bool) : List Expr → Bool
  | [] => true
  | e :: es => exprInW4m mk e && exprsInW4m mk es
end

mutual
/-- `tailInW4b` over `exprInW4m mk`, with by-borrow `match` arms as tails. -/
def tailInW4m (mk : Bool → Place → Bool) (k : String) : Expr → Bool
  | .resume _ k' v => k' == k && exprInW4m mk v
  | .cancel _ k' => k' == k
  | .let_ _ x ann a b => x != k && ann.all tyW4 && exprInW4m mk a && tailInW4m mk k b
  | .seq _ a b => exprInW4m mk a && tailInW4m mk k b
  | .if_ _ c t e => exprInW4m mk c && tailInW4m mk k t && tailInW4m mk k e
  | .match_ _ none x pats bodies =>
    pats.length == bodies.length && exprInW4m mk x &&
      pats.all (fun pat => !pat.binders.any (·.1 == k)) && tailsInW4m mk k bodies
  | .match_ _ (some mt) (.read _ q) pats bodies =>
    mk mt q && pats.length == bodies.length &&
      pats.all (fun pat => !pat.binders.any (·.1 == k)) && tailsInW4m mk k bodies
  | e => exprInW4m mk e
def tailsInW4m (mk : Bool → Place → Bool) (k : String) : List Expr → Bool
  | [] => true
  | e :: es => tailInW4m mk k e && tailsInW4m mk k es
end

mutual
/-- `finIn fb` with the by-borrow `match`es `mk` admits. -/
def finInM (mk : Bool → Place → Bool) (fb : Bool) : Expr → Bool
  | .unit _ | .int .. | .bool .. | .str .. | .coin _ | .read .. | .structLit .. => true
  | .destroy .. | .discard .. | .forget .. | .borrow _ (.var _) => true
  | .borrow _ (.selfField _) => fb
  -- decision 8120: `&mut x` of a local
  | .borrowMut _ (.var _) => true
  | .assign _ _ e => finInM mk fb e
  | .let_ _ _ ann a b => ann.all tyW4 && finInM mk fb a && finInM mk fb b
  | .seq _ a b | .bin _ _ a b | .onAbort _ a b => finInM mk fb a && finInM mk fb b
  | .if_ _ c t e => finInM mk fb c && finInM mk fb t && finInM mk fb e
  | .event _ e | .abort _ e => finInM mk fb e
  | .call _ _ _ _ args | .perform _ _ _ args => finsInM mk fb args
  | .with_ _ _ _ _ args body => (!fb && finsInM mk fb args) && finInM mk fb body
  | .variant _ _ _ args => finsInM mk fb args
  | .fieldLit _ _ fs args => !fs.isEmpty && finsInM mk fb args
  | .match_ _ none x pats bodies =>
    (pats.length == bodies.length) && finInM mk fb x && finsInM mk fb bodies
  | .match_ _ (some mt) (.read _ q) pats bodies =>
    mk mt q && (fb || !placeSelf q) && (pats.length == bodies.length) && finsInM mk fb bodies
  | _ => false
def finsInM (mk : Bool → Place → Bool) (fb : Bool) : List Expr → Bool
  | [] => true
  | e :: es => finInM mk fb e && finsInM mk fb es
end

mutual
/-- `finTail fb` over `finInM mk fb`. -/
def finTailM (mk : Bool → Place → Bool) (fb : Bool) (k : String) : Expr → Bool
  | .resume _ k' v => k' == k && finInM mk fb v
  | .cancel _ k' => k' == k
  | .let_ _ x ann a b => x != k && ann.all tyW4 && finInM mk fb a && finTailM mk fb k b
  | .seq _ a b => finInM mk fb a && finTailM mk fb k b
  | .if_ _ c t e => finInM mk fb c && finTailM mk fb k t && finTailM mk fb k e
  | .match_ _ none x pats bodies =>
    pats.length == bodies.length && finInM mk fb x &&
      pats.all (fun pat => !pat.binders.any (·.1 == k)) && finTailsM mk fb k bodies
  | .match_ _ (some mt) (.read _ q) pats bodies =>
    mk mt q && (fb || !placeSelf q) && pats.length == bodies.length &&
      pats.all (fun pat => !pat.binders.any (·.1 == k)) && finTailsM mk fb k bodies
  | e => finInM mk fb e
def finTailsM (mk : Bool → Place → Bool) (fb : Bool) (k : String) : List Expr → Bool
  | [] => true
  | e :: es => finTailM mk fb k e && finTailsM mk fb k es
end

/-- What a by-borrow `match` in `exprInW4m mk` code is: one of a place `mk` admits. -/
theorem exprInW4m_some {mk : Bool → Place → Bool} {ln : Nat} {mt : Bool} {x : Expr}
    {pats : List Pat} {bodies : List Expr}
    (h : exprInW4m mk (.match_ ln (some mt) x pats bodies) = true) :
    ∃ l q, x = .read l q ∧ mk mt q = true ∧ pats.length = bodies.length ∧
      exprsInW4m mk bodies = true := by
  cases x <;> try (simp [exprInW4m] at h; done)
  rename_i l q
  simp only [exprInW4m, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨l, q, rfl, h.1.1, h.1.2, h.2⟩

theorem tailInW4m_some {mk : Bool → Place → Bool} {k : String} {ln : Nat} {mt : Bool} {x : Expr}
    {pats : List Pat} {bodies : List Expr}
    (h : tailInW4m mk k (.match_ ln (some mt) x pats bodies) = true) :
    ∃ l q, x = .read l q ∧ mk mt q = true ∧ pats.length = bodies.length ∧
      pats.all (fun pat => !pat.binders.any (·.1 == k)) = true ∧ tailsInW4m mk k bodies = true := by
  cases x <;> try (simp [tailInW4m, exprInW4m] at h; done)
  rename_i l q
  simp only [tailInW4m, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨l, q, rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem finInM_some {mk : Bool → Place → Bool} {fb : Bool} {ln : Nat} {mt : Bool} {x : Expr}
    {pats : List Pat} {bodies : List Expr}
    (h : finInM mk fb (.match_ ln (some mt) x pats bodies) = true) :
    ∃ l q, x = .read l q ∧ mk mt q = true ∧ (fb || !placeSelf q) = true ∧
      pats.length = bodies.length ∧ finsInM mk fb bodies = true := by
  cases x <;> try (simp [finInM] at h; done)
  rename_i l q
  simp only [finInM, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨l, q, rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem finTailM_some {mk : Bool → Place → Bool} {fb : Bool} {k : String} {ln : Nat} {mt : Bool}
    {x : Expr} {pats : List Pat} {bodies : List Expr}
    (h : finTailM mk fb k (.match_ ln (some mt) x pats bodies) = true) :
    ∃ l q, x = .read l q ∧ mk mt q = true ∧ (fb || !placeSelf q) = true ∧
      pats.length = bodies.length ∧ pats.all (fun pat => !pat.binders.any (·.1 == k)) = true ∧
      finTailsM mk fb k bodies = true := by
  cases x <;> try (simp [finTailM, finInM] at h; done)
  rename_i l q
  simp only [finTailM, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨l, q, rfl, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

mutual
theorem exprInW4m_of_w4b (mk : Bool → Place → Bool) : ∀ e : Expr, exprInW4b e = true →
    exprInW4m mk e = true
  | .assign _ _ e, h => by
    simp only [exprInW4b] at h; simp only [exprInW4m, exprInW4m_of_w4b mk e h]
  | .let_ _ _ ann a b, h => by
    simp only [exprInW4b, Bool.and_eq_true] at h
    simp only [exprInW4m, Bool.and_eq_true]
    exact ⟨⟨h.1.1, exprInW4m_of_w4b mk a h.1.2⟩, exprInW4m_of_w4b mk b h.2⟩
  | .seq _ a b, h | .bin _ _ a b, h | .onAbort _ a b, h => by
    simp only [exprInW4b, Bool.and_eq_true] at h
    simp only [exprInW4m, exprInW4m_of_w4b mk a h.1, exprInW4m_of_w4b mk b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [exprInW4b, Bool.and_eq_true] at h
    simp only [exprInW4m, exprInW4m_of_w4b mk c h.1.1, exprInW4m_of_w4b mk t h.1.2,
      exprInW4m_of_w4b mk e h.2, Bool.and_self]
  | .event _ e, h | .abort _ e, h => by
    simp only [exprInW4b] at h; simp only [exprInW4m, exprInW4m_of_w4b mk e h]
  | .call _ _ _ _ args, h | .perform _ _ _ args, h | .variant _ _ _ args, h => by
    simp only [exprInW4b] at h; simp only [exprInW4m, exprsInW4m_of_w4b mk args h]
  | .with_ _ _ _ _ args body, h => by
    simp only [exprInW4b, Bool.and_eq_true] at h
    simp only [exprInW4m, exprsInW4m_of_w4b mk args h.1, exprInW4m_of_w4b mk body h.2,
      Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [exprInW4b, Bool.and_eq_true] at h
    simp only [exprInW4m, h.1.1, exprInW4m_of_w4b mk x h.1.2, exprsInW4m_of_w4b mk bodies h.2,
      Bool.and_self]
  | .borrow _ (.var _), _ | .borrow _ (.selfField _), _ => rfl
  | .borrow _ (.deref _), h => by simp [exprInW4b] at h
  | .match_ _ (some _) .., h | .resume .., h | .cancel .., h
  | .destroyCaps .., h | .queue _, h | .push .., h | .pop .., h | .dropEmpty .., h => by
    simp [exprInW4b] at h
  | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .coin _, _ | .read .., _
  | .structLit .., _ | .destroy .., _ | .discard .., _ | .forget .., _ => rfl
theorem exprsInW4m_of_w4b (mk : Bool → Place → Bool) : ∀ es : List Expr, exprsInW4b es = true →
    exprsInW4m mk es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [exprsInW4b, Bool.and_eq_true] at h
    simp only [exprsInW4m, exprInW4m_of_w4b mk e h.1, exprsInW4m_of_w4b mk es h.2, Bool.and_self]
end

mutual
theorem tailInW4m_of_w4b (mk : Bool → Place → Bool) (k : String) : ∀ e : Expr,
    tailInW4b k e = true → tailInW4m mk k e = true
  | .resume _ _ v, h => by
    simp only [tailInW4b, Bool.and_eq_true] at h
    simp only [tailInW4m, h.1, exprInW4m_of_w4b mk v h.2, Bool.and_self]
  | .cancel .., h => by simpa [tailInW4b, tailInW4m] using h
  | .let_ _ _ ann a b, h => by
    simp only [tailInW4b, Bool.and_eq_true] at h
    simp only [tailInW4m, Bool.and_eq_true]
    exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, exprInW4m_of_w4b mk a h.1.2⟩, tailInW4m_of_w4b mk k b h.2⟩
  | .seq _ a b, h => by
    simp only [tailInW4b, Bool.and_eq_true] at h
    simp only [tailInW4m, exprInW4m_of_w4b mk a h.1, tailInW4m_of_w4b mk k b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [tailInW4b, Bool.and_eq_true] at h
    simp only [tailInW4m, exprInW4m_of_w4b mk c h.1.1, tailInW4m_of_w4b mk k t h.1.2,
      tailInW4m_of_w4b mk k e h.2, Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [tailInW4b, Bool.and_eq_true] at h
    simp only [tailInW4m, h.1.1.1, exprInW4m_of_w4b mk x h.1.1.2, h.1.2,
      tailsInW4m_of_w4b mk k bodies h.2, Bool.and_self]
  | .match_ _ (some _) .., h => by simp [tailInW4b, exprInW4b] at h
  | .unit _, h | .int .., h | .bool .., h | .str .., h | .read .., h | .bin .., h
  | .structLit .., h | .destroy .., h | .destroyCaps .., h | .discard .., h | .forget .., h
  | .borrow .., h | .assign .., h | .call .., h | .perform .., h | .with_ .., h | .variant .., h
  | .onAbort .., h | .abort .., h | .coin _, h | .event .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h => by
    simp only [tailInW4b] at h; simp only [tailInW4m]; exact exprInW4m_of_w4b mk _ h
theorem tailsInW4m_of_w4b (mk : Bool → Place → Bool) (k : String) : ∀ es : List Expr,
    tailsInW4b k es = true → tailsInW4m mk k es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [tailsInW4b, Bool.and_eq_true] at h
    simp only [tailsInW4m, tailInW4m_of_w4b mk k e h.1, tailsInW4m_of_w4b mk k es h.2,
      Bool.and_self]
end

mutual
theorem finInM_of_finIn (mk : Bool → Place → Bool) {fb : Bool} : ∀ e : Expr, finIn fb e = true →
    finInM mk fb e = true
  | .assign _ _ e, h => by
    simp only [finIn] at h; simp only [finInM, finInM_of_finIn mk e h]
  | .let_ _ _ ann a b, h => by
    simp only [finIn, Bool.and_eq_true] at h
    simp only [finInM, Bool.and_eq_true]
    exact ⟨⟨h.1.1, finInM_of_finIn mk a h.1.2⟩, finInM_of_finIn mk b h.2⟩
  | .seq _ a b, h | .bin _ _ a b, h | .onAbort _ a b, h => by
    simp only [finIn, Bool.and_eq_true] at h
    simp only [finInM, finInM_of_finIn mk a h.1, finInM_of_finIn mk b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [finIn, Bool.and_eq_true] at h
    simp only [finInM, finInM_of_finIn mk c h.1.1, finInM_of_finIn mk t h.1.2,
      finInM_of_finIn mk e h.2, Bool.and_self]
  | .event _ e, h | .abort _ e, h => by
    simp only [finIn] at h; simp only [finInM, finInM_of_finIn mk e h]
  | .call _ _ _ _ args, h | .perform _ _ _ args, h | .variant _ _ _ args, h => by
    simp only [finIn] at h; simp only [finInM, finsInM_of_finsIn mk args h]
  | .with_ _ _ _ _ args body, h => by
    simp only [finIn, Bool.and_eq_true] at h
    simp only [finInM, Bool.and_eq_true]
    exact ⟨⟨h.1.1, finsInM_of_finsIn mk args h.1.2⟩, finInM_of_finIn mk body h.2⟩
  | .match_ _ none x pats bodies, h => by
    simp only [finIn, Bool.and_eq_true] at h
    simp only [finInM, h.1.1, finInM_of_finIn mk x h.1.2, finsInM_of_finsIn mk bodies h.2,
      Bool.and_self]
  | .borrow _ (.var _), _ => rfl
  | .borrow _ (.selfField _), h => by simpa [finIn, finInM] using h
  | .borrow _ (.deref _), h => by simp [finIn] at h
  | .match_ _ (some _) .., h | .resume .., h | .cancel .., h
  | .destroyCaps .., h | .queue _, h | .push .., h | .pop .., h | .dropEmpty .., h => by
    simp [finIn] at h
  | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .coin _, _ | .read .., _
  | .structLit .., _ | .destroy .., _ | .discard .., _ | .forget .., _ => rfl
theorem finsInM_of_finsIn (mk : Bool → Place → Bool) {fb : Bool} : ∀ es : List Expr,
    finsIn fb es = true → finsInM mk fb es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [finsIn, Bool.and_eq_true] at h
    simp only [finsInM, finInM_of_finIn mk e h.1, finsInM_of_finsIn mk es h.2, Bool.and_self]
end

mutual
theorem finTailM_of_finTail (mk : Bool → Place → Bool) {fb : Bool} (k : String) : ∀ e : Expr,
    finTail fb k e = true → finTailM mk fb k e = true
  | .resume _ _ v, h => by
    simp only [finTail, Bool.and_eq_true] at h
    simp only [finTailM, h.1, finInM_of_finIn mk v h.2, Bool.and_self]
  | .cancel .., h => by simpa [finTail, finTailM] using h
  | .let_ _ _ ann a b, h => by
    simp only [finTail, Bool.and_eq_true] at h
    simp only [finTailM, Bool.and_eq_true]
    exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, finInM_of_finIn mk a h.1.2⟩, finTailM_of_finTail mk k b h.2⟩
  | .seq _ a b, h => by
    simp only [finTail, Bool.and_eq_true] at h
    simp only [finTailM, finInM_of_finIn mk a h.1, finTailM_of_finTail mk k b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [finTail, Bool.and_eq_true] at h
    simp only [finTailM, finInM_of_finIn mk c h.1.1, finTailM_of_finTail mk k t h.1.2,
      finTailM_of_finTail mk k e h.2, Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [finTail, Bool.and_eq_true] at h
    simp only [finTailM, h.1.1.1, finInM_of_finIn mk x h.1.1.2, h.1.2,
      finTailsM_of_finTails mk k bodies h.2, Bool.and_self]
  | .match_ _ (some _) .., h => by simp [finTail, finIn] at h
  | .unit _, h | .int .., h | .bool .., h | .str .., h | .read .., h | .bin .., h
  | .structLit .., h | .destroy .., h | .destroyCaps .., h | .discard .., h | .forget .., h
  | .borrow .., h | .assign .., h | .call .., h | .perform .., h | .with_ .., h | .variant .., h
  | .onAbort .., h | .abort .., h | .coin _, h | .event .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h => by
    simp only [finTail] at h; simp only [finTailM]; exact finInM_of_finIn mk _ h
theorem finTailsM_of_finTails (mk : Bool → Place → Bool) {fb : Bool} (k : String) :
    ∀ es : List Expr, finTails fb k es = true → finTailsM mk fb k es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [finTails, Bool.and_eq_true] at h
    simp only [finTailsM, finTailM_of_finTail mk k e h.1, finTailsM_of_finTails mk k es h.2,
      Bool.and_self]
end

mutual
theorem exprInW4m_of_finInM {mk : Bool → Place → Bool} {fb : Bool} : ∀ e : Expr,
    finInM mk fb e = true → exprInW4m mk e = true
  | .borrowMut _ q, _ => by cases q <;> simp_all [finInM, exprInW4m]
  | .assign _ _ e, h => by
    simp only [finInM] at h; simp only [exprInW4m, exprInW4m_of_finInM e h]
  | .let_ _ _ ann a b, h => by
    simp only [finInM, Bool.and_eq_true] at h
    simp only [exprInW4m, Bool.and_eq_true]
    exact ⟨⟨h.1.1, exprInW4m_of_finInM a h.1.2⟩, exprInW4m_of_finInM b h.2⟩
  | .seq _ a b, h | .bin _ _ a b, h | .onAbort _ a b, h => by
    simp only [finInM, Bool.and_eq_true] at h
    simp only [exprInW4m, exprInW4m_of_finInM a h.1, exprInW4m_of_finInM b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [finInM, Bool.and_eq_true] at h
    simp only [exprInW4m, exprInW4m_of_finInM c h.1.1, exprInW4m_of_finInM t h.1.2,
      exprInW4m_of_finInM e h.2, Bool.and_self]
  | .event _ e, h | .abort _ e, h => by
    simp only [finInM] at h; simp only [exprInW4m, exprInW4m_of_finInM e h]
  | .call _ _ _ _ args, h | .perform _ _ _ args, h | .variant _ _ _ args, h => by
    simp only [finInM] at h; simp only [exprInW4m, exprsInW4m_of_finsInM args h]
  | .fieldLit _ _ _ args, h => by
    simp only [finInM, Bool.and_eq_true] at h
    simp only [exprInW4m, h.1, exprsInW4m_of_finsInM args h.2, Bool.and_self]
  | .with_ _ _ _ _ args body, h => by
    simp only [finInM, Bool.and_eq_true] at h
    simp only [exprInW4m, exprsInW4m_of_finsInM args h.1.2, exprInW4m_of_finInM body h.2,
      Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [finInM, Bool.and_eq_true] at h
    simp only [exprInW4m, h.1.1, exprInW4m_of_finInM x h.1.2, exprsInW4m_of_finsInM bodies h.2,
      Bool.and_self]
  | .match_ _ (some mt) x pats bodies, h => by
    obtain ⟨l, q, rfl, hm, -, hlen, hb⟩ := finInM_some h
    have := exprsInW4m_of_finsInM bodies hb
    simp only [exprInW4m, hm, hlen, beq_self_eq_true, this, Bool.and_self]
  | .borrow _ (.var _), _ | .borrow _ (.selfField _), _ => rfl
  | .borrow _ (.deref _), h => by simp [finInM] at h
  | .resume .., h | .cancel .., h
  | .destroyCaps .., h | .queue _, h | .push .., h | .pop .., h | .dropEmpty .., h => by
    simp [finInM] at h
  | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .coin _, _ | .read .., _
  | .structLit .., _ | .destroy .., _ | .discard .., _ | .forget .., _ => rfl

theorem exprsInW4m_of_finsInM {mk : Bool → Place → Bool} {fb : Bool} : ∀ es : List Expr,
    finsInM mk fb es = true → exprsInW4m mk es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [finsInM, Bool.and_eq_true] at h
    simp only [exprsInW4m, exprInW4m_of_finInM e h.1, exprsInW4m_of_finsInM es h.2, Bool.and_self]
end

/-! The code predicates grow with the by-borrow `match`es they admit. -/

mutual
theorem exprInW4m_mono {f g : Bool → Place → Bool} (hfg : ∀ mt q, f mt q = true → g mt q = true) :
    ∀ e : Expr, exprInW4m f e = true → exprInW4m g e = true
  | .borrowMut _ q, h => by cases q <;> simp_all [exprInW4m]
  | .assign _ _ e, h => by
    simp only [exprInW4m] at h ⊢; exact exprInW4m_mono hfg e h
  | .let_ _ _ ann a b, h => by
    simp only [exprInW4m, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, exprInW4m_mono hfg a h.1.2⟩, exprInW4m_mono hfg b h.2⟩
  | .seq _ a b, h | .bin _ _ a b, h | .onAbort _ a b, h => by
    simp only [exprInW4m, Bool.and_eq_true] at h ⊢
    exact ⟨exprInW4m_mono hfg a h.1, exprInW4m_mono hfg b h.2⟩
  | .if_ _ c t e, h => by
    simp only [exprInW4m, Bool.and_eq_true] at h ⊢
    exact ⟨⟨exprInW4m_mono hfg c h.1.1, exprInW4m_mono hfg t h.1.2⟩, exprInW4m_mono hfg e h.2⟩
  | .event _ e, h | .abort _ e, h => by
    simp only [exprInW4m] at h ⊢; exact exprInW4m_mono hfg e h
  | .call _ _ _ _ args, h | .perform _ _ _ args, h | .variant _ _ _ args, h => by
    simp only [exprInW4m] at h ⊢; exact exprsInW4m_mono hfg args h
  | .fieldLit _ _ _ args, h => by
    simp only [exprInW4m, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, exprsInW4m_mono hfg args h.2⟩
  | .with_ _ _ _ _ args body, h => by
    simp only [exprInW4m, Bool.and_eq_true] at h ⊢
    exact ⟨exprsInW4m_mono hfg args h.1, exprInW4m_mono hfg body h.2⟩
  | .match_ _ none x pats bodies, h => by
    simp only [exprInW4m, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, exprInW4m_mono hfg x h.1.2⟩, exprsInW4m_mono hfg bodies h.2⟩
  | .match_ _ (some mt) x pats bodies, h => by
    obtain ⟨l, q, rfl, hm, hlen, hb⟩ := exprInW4m_some h
    simp only [exprInW4m, hfg mt q hm, hlen, beq_self_eq_true, exprsInW4m_mono hfg bodies hb,
      Bool.and_self]
  | .borrow _ (.var _), _ | .borrow _ (.selfField _), _ => rfl
  | .borrow _ (.deref _), h => by simp [exprInW4m] at h
  | .resume .., h | .cancel .., h
  | .destroyCaps .., h | .queue _, h | .push .., h | .pop .., h | .dropEmpty .., h => by
    simp [exprInW4m] at h
  | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .coin _, _ | .read .., _
  | .structLit .., _ | .destroy .., _ | .discard .., _ | .forget .., _ => rfl

theorem exprsInW4m_mono {f g : Bool → Place → Bool} (hfg : ∀ mt q, f mt q = true → g mt q = true) :
    ∀ es : List Expr, exprsInW4m f es = true → exprsInW4m g es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [exprsInW4m, Bool.and_eq_true] at h ⊢
    exact ⟨exprInW4m_mono hfg e h.1, exprsInW4m_mono hfg es h.2⟩
end

mutual
theorem tailInW4m_mono {f g : Bool → Place → Bool} (hfg : ∀ mt q, f mt q = true → g mt q = true)
    (k : String) : ∀ e : Expr, tailInW4m f k e = true → tailInW4m g k e = true
  | .borrowMut _ q, h => by cases q <;> simp_all [tailInW4m, exprInW4m]
  | .resume _ _ v, h => by
    simp only [tailInW4m, Bool.and_eq_true] at h ⊢; exact ⟨h.1, exprInW4m_mono hfg v h.2⟩
  | .cancel .., h => by simpa [tailInW4m] using h
  | .let_ _ _ ann a b, h => by
    simp only [tailInW4m, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, exprInW4m_mono hfg a h.1.2⟩, tailInW4m_mono hfg k b h.2⟩
  | .seq _ a b, h => by
    simp only [tailInW4m, Bool.and_eq_true] at h ⊢
    exact ⟨exprInW4m_mono hfg a h.1, tailInW4m_mono hfg k b h.2⟩
  | .if_ _ c t e, h => by
    simp only [tailInW4m, Bool.and_eq_true] at h ⊢
    exact ⟨⟨exprInW4m_mono hfg c h.1.1, tailInW4m_mono hfg k t h.1.2⟩, tailInW4m_mono hfg k e h.2⟩
  | .match_ _ none x pats bodies, h => by
    simp only [tailInW4m, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1, exprInW4m_mono hfg x h.1.1.2⟩, h.1.2⟩, tailsInW4m_mono hfg k bodies h.2⟩
  | .match_ _ (some mt) x pats bodies, h => by
    obtain ⟨l, q, rfl, hm, hlen, hp, hb⟩ := tailInW4m_some h
    simp only [tailInW4m, hfg mt q hm, hlen, beq_self_eq_true, hp, tailsInW4m_mono hfg k bodies hb,
      Bool.and_self]
  | .unit _, h | .int .., h | .bool .., h | .str .., h | .read .., h | .bin .., h
  | .structLit .., h | .destroy .., h | .destroyCaps .., h | .discard .., h | .forget .., h
  | .borrow .., h | .assign .., h | .call .., h | .perform .., h | .with_ .., h | .variant .., h
  | .onAbort .., h | .abort .., h | .coin _, h | .event .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h | .fieldLit .., h => by
    simp only [tailInW4m] at h ⊢; exact exprInW4m_mono hfg _ h

theorem tailsInW4m_mono {f g : Bool → Place → Bool} (hfg : ∀ mt q, f mt q = true → g mt q = true)
    (k : String) : ∀ es : List Expr, tailsInW4m f k es = true → tailsInW4m g k es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [tailsInW4m, Bool.and_eq_true] at h ⊢
    exact ⟨tailInW4m_mono hfg k e h.1, tailsInW4m_mono hfg k es h.2⟩
end

mutual
theorem finInM_mono {f g : Bool → Place → Bool} (hfg : ∀ mt q, f mt q = true → g mt q = true)
    {fb : Bool} : ∀ e : Expr, finInM f fb e = true → finInM g fb e = true
  | .borrowMut _ q, h => by cases q <;> simp_all [finInM]
  | .assign _ _ e, h => by
    simp only [finInM] at h ⊢; exact finInM_mono hfg e h
  | .let_ _ _ ann a b, h => by
    simp only [finInM, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, finInM_mono hfg a h.1.2⟩, finInM_mono hfg b h.2⟩
  | .seq _ a b, h | .bin _ _ a b, h | .onAbort _ a b, h => by
    simp only [finInM, Bool.and_eq_true] at h ⊢
    exact ⟨finInM_mono hfg a h.1, finInM_mono hfg b h.2⟩
  | .if_ _ c t e, h => by
    simp only [finInM, Bool.and_eq_true] at h ⊢
    exact ⟨⟨finInM_mono hfg c h.1.1, finInM_mono hfg t h.1.2⟩, finInM_mono hfg e h.2⟩
  | .event _ e, h | .abort _ e, h => by
    simp only [finInM] at h ⊢; exact finInM_mono hfg e h
  | .call _ _ _ _ args, h | .perform _ _ _ args, h | .variant _ _ _ args, h => by
    simp only [finInM] at h ⊢; exact finsInM_mono hfg args h
  | .fieldLit _ _ _ args, h => by
    simp only [finInM, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, finsInM_mono hfg args h.2⟩
  | .with_ _ _ _ _ args body, h => by
    simp only [finInM, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, finsInM_mono hfg args h.1.2⟩, finInM_mono hfg body h.2⟩
  | .match_ _ none x pats bodies, h => by
    simp only [finInM, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, finInM_mono hfg x h.1.2⟩, finsInM_mono hfg bodies h.2⟩
  | .match_ _ (some mt) x pats bodies, h => by
    obtain ⟨l, q, rfl, hm, hs, hlen, hb⟩ := finInM_some h
    simp only [finInM, hfg mt q hm, hs, hlen, beq_self_eq_true, finsInM_mono hfg bodies hb,
      Bool.and_self]
  | .borrow _ (.var _), _ => rfl
  | .borrow _ (.selfField _), h => by simpa [finInM] using h
  | .borrow _ (.deref _), h => by simp [finInM] at h
  | .resume .., h | .cancel .., h
  | .destroyCaps .., h | .queue _, h | .push .., h | .pop .., h | .dropEmpty .., h => by
    simp [finInM] at h
  | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .coin _, _ | .read .., _
  | .structLit .., _ | .destroy .., _ | .discard .., _ | .forget .., _ => rfl

theorem finsInM_mono {f g : Bool → Place → Bool} (hfg : ∀ mt q, f mt q = true → g mt q = true)
    {fb : Bool} : ∀ es : List Expr, finsInM f fb es = true → finsInM g fb es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [finsInM, Bool.and_eq_true] at h ⊢
    exact ⟨finInM_mono hfg e h.1, finsInM_mono hfg es h.2⟩
end

/-- `exprInW4l` code is `finInM mk false` code. -/
theorem finInM_of_w4l (mk : Bool → Place → Bool) {e : Expr} (h : exprInW4l e = true) :
    finInM mk false e = true :=
  finInM_of_finIn mk e (by rw [finIn_false]; exact h)

/-- Handler `h`'s `finally` may borrow its `self` (`finInM mk true` code, no `with`). -/
def finBm (mk : Bool → Place → Bool) (h : HandlerDecl) : Bool := h.finBody.any (finInM mk true)

/-- A handler of step 6: `handlerInW4g` over `exprInW4m mk`, `tailInW4m mk`, `finInM mk`. -/
def handlerInW4m (mk : Bool → Place → Bool) (h : HandlerDecl) : Bool :=
  h.fields.all (tyW2 ·.ty) &&
    h.clauses.all (fun cl => cl.params.all (tyW4 ·.ty) &&
      match cl.cont with
      | some k => kindS cl.kind && k != "self" && !cl.params.any (·.name == k) &&
          tailInW4m mk k cl.body
      | none => !kindS cl.kind && exprInW4m mk cl.body) &&
    (if h.shared then h.finBody.all (exprInW4m mk)
     else h.finBody.all fun fb => finInM mk true fb || finInM mk false fb)

/-- Kernel W₄ with `match &x {…}` of a local (step 6a): `inW4n` whose code may hold one where no
signature has a borrow (`mtA`). -/
def inW4m (p : Program) : Bool :=
  p.fns.all (fun fd => finInM (mtA p) false fd.body && fd.params.all (tyW4 ·.ty) && retR fd) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all (handlerInW4m (mtA p)) &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW4 ·.ty) && retW4 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    (!sigsRef p || p.handlers.all (·.fields.isEmpty)) && progArgsOk p &&
    (!opRetRef p || (!stateful p || sharedState p || !hasRaise p))

/-- Kernel W₄ with `match &x {…}` and `match &mut x {…}` of a local (step 6b): `inW4m` whose code
may also bind `&mut` payload borrows where no signature has a borrow (`mtB`). -/
def inW4mb (p : Program) : Bool :=
  p.fns.all (fun fd => finInM (mtB p) false fd.body && fd.params.all (tyW4 ·.ty) && retR fd) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all (handlerInW4m (mtB p)) &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW4 ·.ty) && retW4 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    (!sigsRef p || p.handlers.all (·.fields.isEmpty)) && progArgsOk p &&
    (!opRetRef p || (!stateful p || sharedState p || !hasRaise p))

theorem handlerInW4m_of_w4g (mk : Bool → Place → Bool) {h : HandlerDecl}
    (hh : handlerInW4g h = true) : handlerInW4m mk h = true := by
  unfold handlerInW4g at hh
  unfold handlerInW4m
  simp only [Bool.and_eq_true, List.all_eq_true] at hh ⊢
  refine ⟨⟨hh.1.1, fun cl hcl => ⟨(hh.1.2 cl hcl).1, ?_⟩⟩, ?_⟩
  · have h2 := (hh.1.2 cl hcl).2
    split at h2
    · rename_i k hk
      simp only [Bool.and_eq_true] at h2 ⊢
      exact ⟨h2.1, tailInW4m_of_w4b mk k _ h2.2⟩
    · rename_i hk
      simp only [Bool.and_eq_true] at h2 ⊢
      exact ⟨h2.1, exprInW4m_of_w4b mk _ h2.2⟩
  · have h3 := hh.2
    cases hs : h.shared
    · rw [hs] at h3; simp only [Bool.false_eq_true, ↓reduceIte] at h3 ⊢
      cases hf : h.finBody with
      | none => rfl
      | some fb =>
        rw [hf] at h3; simp only [Option.all_some, Bool.or_eq_true] at h3 ⊢
        exact h3.imp (finInM_of_finIn mk _) (finInM_of_w4l mk)
    · rw [hs] at h3; simp only [↓reduceIte] at h3 ⊢
      cases hf : h.finBody with
      | none => rfl
      | some fb => rw [hf] at h3; simp only [Option.all_some] at h3 ⊢; exact exprInW4m_of_w4b mk _ h3

theorem handlerInW4m_mono {f g : Bool → Place → Bool} (hfg : ∀ mt q, f mt q = true → g mt q = true)
    {h : HandlerDecl} (hh : handlerInW4m f h = true) : handlerInW4m g h = true := by
  unfold handlerInW4m at hh ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hh ⊢
  refine ⟨⟨hh.1.1, fun cl hcl => ⟨(hh.1.2 cl hcl).1, ?_⟩⟩, ?_⟩
  · have h2 := (hh.1.2 cl hcl).2
    split at h2
    · rename_i k hk
      simp only [Bool.and_eq_true] at h2 ⊢
      exact ⟨h2.1, tailInW4m_mono hfg k _ h2.2⟩
    · rename_i hk
      simp only [Bool.and_eq_true] at h2 ⊢
      exact ⟨h2.1, exprInW4m_mono hfg _ h2.2⟩
  · have h3 := hh.2
    cases hs : h.shared
    · rw [hs] at h3; simp only [Bool.false_eq_true, ↓reduceIte] at h3 ⊢
      cases hf : h.finBody with
      | none => rfl
      | some fb =>
        rw [hf] at h3; simp only [Option.all_some, Bool.or_eq_true] at h3 ⊢
        exact h3.imp (finInM_mono hfg _) (finInM_mono hfg _)
    · rw [hs] at h3; simp only [↓reduceIte] at h3 ⊢
      cases hf : h.finBody with
      | none => rfl
      | some fb => rw [hf] at h3; simp only [Option.all_some] at h3 ⊢; exact exprInW4m_mono hfg _ h3

theorem inW4m_of_inW4n {p : Program} (h : inW4n p = true) : inW4m p = true := by
  simp only [inW4n, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, hnf⟩, hargs⟩, hR⟩ := h
  simp only [inW4m, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨fun fd hfd => ⟨⟨finInM_of_w4l _ (hfn fd hfd).1.1, (hfn fd hfd).1.2⟩, (hfn fd hfd).2⟩,
    hst⟩, fun h hh' => handlerInW4m_of_w4g _ (hh h hh')⟩, heff⟩, hen⟩, hnf⟩, hargs⟩, hR⟩

theorem mtB_of_mtA {p : Program} : ∀ mt q, mtA p mt q = true → mtB p mt q = true := by
  intro mt q h
  simp only [mtA, mtB, Bool.and_eq_true] at h ⊢
  exact ⟨h.1.1, h.2⟩

theorem inW4mb_of_inW4m {p : Program} (h : inW4m p = true) : inW4mb p = true := by
  simp only [inW4m, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, hnf⟩, hargs⟩, hR⟩ := h
  simp only [inW4mb, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨fun fd hfd => ⟨⟨finInM_mono mtB_of_mtA _ (hfn fd hfd).1.1, (hfn fd hfd).1.2⟩,
    (hfn fd hfd).2⟩, hst⟩, fun h hh' => handlerInW4m_mono mtB_of_mtA (hh h hh')⟩, heff⟩, hen⟩, hnf⟩,
    hargs⟩, hR⟩

/-! ### `match &*o {…}` (step 6c) -/

/-- A type that holds a borrow of a scalar, the type of an enum payload. -/
def payRefTy : Ty → Bool
  | .ref u => payloadW2 u || payRefTy u
  | _ => false

theorem isRefTy_of_payRefTy {t : Ty} (h : payRefTy t = true) : isRefTy t = true := by
  cases t <;> simp_all [payRefTy, isRefTy]

/-- Some function, op or clause parameter may hold a borrow into an enum payload (step 6c: where
none does, a payload borrow is never an operand). -/
def payParam (p : Program) : Bool :=
  p.fns.any (·.params.any (payRefTy ·.ty)) ||
    p.effects.any (·.ops.any (·.params.any (payRefTy ·.ty))) ||
    p.handlers.any (·.clauses.any (·.params.any (payRefTy ·.ty)))

theorem sigsRef_of_payParam {p : Program} (h : payParam p = true) : sigsRef p = true := by
  simp only [payParam, Bool.or_eq_true, List.any_eq_true] at h
  simp only [sigsRef, fnSigRef, fnRef, clauseRef, Bool.or_eq_true, List.any_eq_true]
  rcases h with (⟨fd, hfd, q, hq, hr⟩ | ⟨ed, hed, od, hod, q, hq, hr⟩) | ⟨h, hh, cl, hcl, q, hq, hr⟩
  · exact .inl (.inl ⟨fd, hfd, .inl ⟨q, hq, isRefTy_of_payRefTy hr⟩⟩)
  · exact .inl (.inr ⟨ed, hed, od, hod, q, hq, isRefTy_of_payRefTy hr⟩)
  · exact .inr ⟨h, hh, cl, hcl, q, hq, isRefTy_of_payRefTy hr⟩

/-- Step 6c: `match &x {…}` and `match &mut x {…}` of a local, and `match &*o {…}` through a borrow
local where no handler has fields, in a program none of whose parameters may hold a payload
borrow. -/
def mtC (p : Program) (mt : Bool) (q : Place) : Bool :=
  !payParam p && match q with
    | .var _ => true
    | .deref (.var _) => !mt && p.handlers.all (·.fields.isEmpty)
    | _ => false

theorem mtC_of_mtB {p : Program} : ∀ mt q, mtB p mt q = true → mtC p mt q = true := by
  intro mt q h
  simp only [mtB, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  have hp : payParam p = false := by
    cases hp : payParam p
    · rfl
    · rw [sigsRef_of_payParam hp] at h1; cases h1
  cases q <;> simp_all [mtC, placeVar]

/-- Kernel W₄ with `match &*o {…}` through a borrow (step 6c): `inW4mb` whose code may also match
through a borrow local where no handler has fields, and no parameter may hold a payload borrow
(`mtC`). -/
def inW4mc (p : Program) : Bool :=
  p.fns.all (fun fd => finInM (mtC p) false fd.body && fd.params.all (tyW4 ·.ty) && retR fd) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all (handlerInW4m (mtC p)) &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW4 ·.ty) && retW4 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    (!sigsRef p || p.handlers.all (·.fields.isEmpty)) && progArgsOk p &&
    (!opRetRef p || (!stateful p || sharedState p || !hasRaise p))

theorem inW4mc_of_inW4mb {p : Program} (h : inW4mb p = true) : inW4mc p = true := by
  simp only [inW4mb, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, hnf⟩, hargs⟩, hR⟩ := h
  simp only [inW4mc, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨fun fd hfd => ⟨⟨finInM_mono mtC_of_mtB _ (hfn fd hfd).1.1, (hfn fd hfd).1.2⟩,
    (hfn fd hfd).2⟩, hst⟩, fun h hh' => handlerInW4m_mono mtC_of_mtB (hh h hh')⟩, heff⟩, hen⟩, hnf⟩,
    hargs⟩, hR⟩

/-! ### `match &self.f {…}` (step 6d) -/

/-- Step 6d: also `match &self.f {…}`, in a program whose handlers with fields are `shared` and
have no `finally`: a clause's `self` is a non-unique path there, so `check₂` rejects a named binder
(R-ShapeStable's `nu`), and only `finally` moves a field out. -/
def mtD (p : Program) (mt : Bool) (q : Place) : Bool :=
  mtC p mt q || (!mt && placeSelf q &&
    p.handlers.all (fun h => h.fields.isEmpty || (h.shared && h.finBody.isNone)))

theorem mtD_of_mtC {p : Program} : ∀ mt q, mtC p mt q = true → mtD p mt q = true := by
  intro mt q h; simp [mtD, h]

/-- Kernel W₄ with `match &self.f {…}` (step 6d): `inW4mc` whose code may also match a field of
`self` by borrow where every handler with fields is `shared` without `finally` (`mtD`). -/
def inW4md (p : Program) : Bool :=
  p.fns.all (fun fd => finInM (mtD p) false fd.body && fd.params.all (tyW4 ·.ty) && retR fd) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all (handlerInW4m (mtD p)) &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW4 ·.ty) && retW4 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    (!sigsRef p || p.handlers.all (·.fields.isEmpty)) && progArgsOk p &&
    (!opRetRef p || (!stateful p || sharedState p || !hasRaise p))

theorem inW4md_of_inW4mc {p : Program} (h : inW4mc p = true) : inW4md p = true := by
  simp only [inW4mc, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, hnf⟩, hargs⟩, hR⟩ := h
  simp only [inW4md, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨fun fd hfd => ⟨⟨finInM_mono mtD_of_mtC _ (hfn fd hfd).1.1, (hfn fd hfd).1.2⟩,
    (hfn fd hfd).2⟩, hst⟩, fun h hh' => handlerInW4m_mono mtD_of_mtC (hh h hh')⟩, heff⟩, hen⟩, hnf⟩,
    hargs⟩, hR⟩

/-! ### Borrow results beside capabilities (5c-res-c) -/

/-- Some function, op or clause parameter of `p` is a borrow (`sigsRef` without function
results). -/
def paramRef (p : Program) : Bool :=
  p.fns.any fnRef || p.effects.any (·.ops.any fun od => od.params.any (isRefTy ·.ty)) ||
    p.handlers.any (·.clauses.any clauseRef)

theorem paramRef_of_sigsRef {p : Program} (h : sigsRef p = false) : paramRef p = false := by
  simp only [sigsRef, fnSigRef, Bool.or_eq_false_iff, List.any_eq_false] at h
  simp only [paramRef, Bool.or_eq_false_iff, List.any_eq_false]
  exact ⟨⟨fun fd hfd hr => h.1.1 fd hfd (by simp [hr]), h.1.2⟩, h.2⟩

/-- Kernel W₄ with borrow results of functions beside capabilities (5c-res-c): `inW4md` whose
functions may return a borrow whatever capabilities they take, a call's result borrowing the
states its capability arguments enter (`callBorrows`), and whose handlers may have fields beside
a function's borrow result (not beside a borrow parameter, `paramRef`). -/
def inW4me (p : Program) : Bool :=
  p.fns.all (fun fd => finInM (mtD p) false fd.body && fd.params.all (tyW4 ·.ty) && retW4 fd.ret) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all (handlerInW4m (mtD p)) &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW4 ·.ty) && retW4 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    (!paramRef p || p.handlers.all (·.fields.isEmpty)) && progArgsOk p &&
    (!opRetRef p || (!stateful p || sharedState p || !hasRaise p))

theorem inW4me_of_inW4md {p : Program} (h : inW4md p = true) : inW4me p = true := by
  simp only [inW4md, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, hnf⟩, hargs⟩, hR⟩ := h
  simp only [inW4me, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨fun fd hfd => ⟨(hfn fd hfd).1, ?_⟩, hst⟩, hh⟩, heff⟩, hen⟩, ?_⟩, hargs⟩, hR⟩
  · have := (hfn fd hfd).2; simp only [retR, Bool.and_eq_true] at this; exact this.1
  · cases hs : sigsRef p
    · simp [paramRef_of_sigsRef hs]
    · rw [hs] at hnf; simp only [Bool.not_true, Bool.false_or] at hnf; simp [hnf]

/-! ### `match &self.f {…}` of an exclusive handler (step 6d) -/

/-- Step 6d, handlers without `finally`: also `match &self.f {…}` where every handler with fields has
no `finally`, `shared` (`mtD`: a clause's `self` binds no payload, `nu`) or exclusive, in a program
none of whose parameters may hold a payload borrow (the binders borrow the field's payload, which
stays present: only `finally` moves a field out; as 6c's, they are never operands). -/
def mtE (p : Program) (mt : Bool) (q : Place) : Bool :=
  mtD p mt q || (!mt && placeSelf q && !payParam p &&
    p.handlers.all (fun h => h.fields.isEmpty || h.finBody.isNone))

theorem mtE_of_mtD {p : Program} : ∀ mt q, mtD p mt q = true → mtE p mt q = true := by
  intro mt q h; simp [mtE, h]

/-- Kernel W₄ with `match &self.f {…}` of an exclusive handler without `finally` (step 6d):
`inW4me` whose code may also match a field of an exclusive handler's `self` by borrow (`mtE`). -/
def inW4mf (p : Program) : Bool :=
  p.fns.all (fun fd => finInM (mtE p) false fd.body && fd.params.all (tyW4 ·.ty) && retW4 fd.ret) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all (handlerInW4m (mtE p)) &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW4 ·.ty) && retW4 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    (!paramRef p || p.handlers.all (·.fields.isEmpty)) && progArgsOk p &&
    (!opRetRef p || (!stateful p || sharedState p || !hasRaise p))

theorem inW4mf_of_inW4me {p : Program} (h : inW4me p = true) : inW4mf p = true := by
  simp only [inW4me, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, hnf⟩, hargs⟩, hR⟩ := h
  simp only [inW4mf, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨fun fd hfd => ⟨⟨finInM_mono mtE_of_mtD _ (hfn fd hfd).1.1, (hfn fd hfd).1.2⟩,
    (hfn fd hfd).2⟩, hst⟩, fun h hh' => handlerInW4m_mono mtE_of_mtD (hh h hh')⟩, heff⟩, hen⟩, hnf⟩,
    hargs⟩, hR⟩

/-! ### `match &self.f {…}` of an exclusive handler with `finally` (step 6d) -/

/-- Step 6d, handlers with `finally`: what `match &self.f {…}` asks of handler `h`. It has no
fields or no `finally`, or it is exclusive, its `finally` may borrow its `self` (`finBm`: no
`with`, so a context binding that `self` sees each use entering it, `FinReach`), and a clause names
`f` if `f` is a field of `h` (a clause's entry from a context binding that `finally`'s `self`
checked `f` owned, `Ctx.reentryOk`). -/
def finG (p : Program) (f : String) (h : HandlerDecl) : Bool :=
  h.fields.isEmpty || h.finBody.isNone ||
    (!h.shared && finBm (mtE p) h &&
      (!h.fields.any (·.name == f) ||
        (h.clauses.flatMap fun cl => Check.selfFieldsOf cl.body).contains f))

/-- Step 6d, handlers with `finally`: also `match &self.f {…}` where every handler with fields and
a `finally` is as `finG` says, in a program none of whose parameters may hold a payload borrow. -/
def mtG (p : Program) (mt : Bool) (q : Place) : Bool :=
  mtE p mt q || (!mt && !payParam p && match q with
    | .selfField f => p.handlers.all (finG p f)
    | _ => false)

theorem mtG_of_mtE {p : Program} : ∀ mt q, mtE p mt q = true → mtG p mt q = true := by
  intro mt q h; simp [mtG, h]

/-- Kernel W₄ with `match &self.f {…}` of an exclusive handler with `finally` (step 6d): `inW4mf`
whose code may also match a field of `self` by borrow where handlers with fields have a
`finally` (`mtG`). -/
def inW4mg (p : Program) : Bool :=
  p.fns.all (fun fd => finInM (mtG p) false fd.body && fd.params.all (tyW4 ·.ty) && retW4 fd.ret) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all (handlerInW4m (mtG p)) &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW4 ·.ty) && retW4 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    (!paramRef p || p.handlers.all (·.fields.isEmpty)) && progArgsOk p &&
    (!opRetRef p || (!stateful p || sharedState p || !hasRaise p))

theorem inW4mg_of_inW4mf {p : Program} (h : inW4mf p = true) : inW4mg p = true := by
  simp only [inW4mf, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, hnf⟩, hargs⟩, hR⟩ := h
  simp only [inW4mg, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨fun fd hfd => ⟨⟨finInM_mono mtG_of_mtE _ (hfn fd hfd).1.1, (hfn fd hfd).1.2⟩,
    (hfn fd hfd).2⟩, hst⟩, fun h hh' => handlerInW4m_mono mtG_of_mtE (hh h hh')⟩, heff⟩, hen⟩, hnf⟩,
    hargs⟩, hR⟩

/-! ### Handler fields beside borrow parameters, apart by type -/

/-- A value of type `t` may hold a borrow of the type of some handler field of `p`. -/
def fieldRefTy (p : Program) (t : Ty) : Bool :=
  p.handlers.any (·.fields.any fun q => refTo q.ty t)

/-- No function or op parameter may hold a borrow of a handler field's type, so no field is ever a
borrow operand (a clause's parameters are its op's). -/
def fieldsApart (p : Program) : Bool :=
  p.fns.all (·.params.all fun q => !fieldRefTy p q.ty) &&
    p.effects.all (·.ops.all (·.params.all fun q => !fieldRefTy p q.ty))

theorem fieldsApart_of_noFields {p : Program} (h : p.handlers.all (·.fields.isEmpty) = true) :
    fieldsApart p = true := by
  have hf : ∀ t, fieldRefTy p t = false := fun t => by
    simp only [List.all_eq_true, List.isEmpty_iff] at h
    cases hr : fieldRefTy p t
    · rfl
    · simp only [fieldRefTy, List.any_eq_true] at hr
      obtain ⟨hd, hhd, q, hq, -⟩ := hr
      rw [h hd hhd] at hq; cases hq
  simp [fieldsApart, hf]

/-- Kernel W₄ with handler fields beside borrow parameters (decision 794): `inW4mg` whose handlers
may have fields beside a borrow parameter where no function or op parameter may hold a borrow of a
field's type (`fieldsApart`). -/
def inW4mh (p : Program) : Bool :=
  p.fns.all (fun fd => finInM (mtG p) false fd.body && fd.params.all (tyW4 ·.ty) && retW4 fd.ret) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all (handlerInW4m (mtG p)) &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW4 ·.ty) && retW4 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    (!paramRef p || fieldsApart p) && progArgsOk p &&
    (!opRetRef p || (!stateful p || sharedState p || !hasRaise p))

theorem inW4mh_of_inW4mg {p : Program} (h : inW4mg p = true) : inW4mh p = true := by
  simp only [inW4mg, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, hnf⟩, hargs⟩, hR⟩ := h
  simp only [inW4mh, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, ?_⟩, hargs⟩, hR⟩
  cases hr : paramRef p
  · rfl
  · rw [hr] at hnf; simp only [Bool.not_true, Bool.false_or] at hnf
    simp [fieldsApart_of_noFields hnf]

/-! ### Handler fields beside borrow parameters, apart by code (decision 795) -/

/-- Kernel W₄ with handler fields beside borrow parameters, apart by code (decision 795): `inW4mh`
without `fieldsApart`. Its code takes `&self.f` only of fields of no type a function or op parameter
may hold a borrow of (`progArgsOk`'s `argsIn` at `fieldB`), so no field is ever a borrow operand. -/
def inW4mi (p : Program) : Bool :=
  p.fns.all (fun fd => finInM (mtG p) false fd.body && fd.params.all (tyW4 ·.ty) && retW4 fd.ret) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all (handlerInW4m (mtG p)) &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW4 ·.ty) && retW4 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    progArgsOk p && (!opRetRef p || (!stateful p || sharedState p || !hasRaise p))

theorem inW4mi_of_inW4mh {p : Program} (h : inW4mh p = true) : inW4mi p = true := by
  simp only [inW4mh, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, -⟩, hargs⟩, hR⟩ := h
  simp only [inW4mi, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, hargs⟩, hR⟩

/-! ### `match &*o {…}` beside handler fields no code borrows (decision 796) -/

/-- Decision 796: `match &*o {…}` through a borrow local (not `&mut`) beside handler fields none of
which code takes `&self.f` of (`fieldB` fails for each: some parameter may hold a borrow of its
type), in a program none of whose parameters may hold a payload borrow: no borrow of a field then
exists, so the referent is a cell. -/
def mtJ (p : Program) (mt : Bool) (q : Place) : Bool :=
  !mt && !payParam p && match q with
    | .deref (.var _) => p.handlers.all (·.fields.all fun f => !fieldB p f.name)
    | _ => false

/-- `mtG`, or `match &*o {…}` beside fields no code borrows (`mtJ`). -/
def mtI (p : Program) (mt : Bool) (q : Place) : Bool := mtG p mt q || mtJ p mt q

theorem mtI_of_mtG {p : Program} : ∀ mt q, mtG p mt q = true → mtI p mt q = true := by
  intro mt q h; simp [mtI, h]

/-- Kernel W₄ with `match &*o {…}` beside handler fields no code borrows (decision 796): `inW4mi`
whose code may also match through a borrow local beside fields of which code takes no `&self.f`
(`mtJ`). -/
def inW4mj (p : Program) : Bool :=
  p.fns.all (fun fd => finInM (mtI p) false fd.body && fd.params.all (tyW4 ·.ty) && retW4 fd.ret) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW4l) &&
    p.handlers.all (handlerInW4m (mtI p)) &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW4 ·.ty) && retW4 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    progArgsOk p && (!opRetRef p || (!stateful p || sharedState p || !hasRaise p))

theorem inW4mj_of_inW4mi {p : Program} (h : inW4mi p = true) : inW4mj p = true := by
  simp only [inW4mi, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, hargs⟩, hR⟩ := h
  simp only [inW4mj, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨⟨fun fd hfd => ⟨⟨finInM_mono mtI_of_mtG _ (hfn fd hfd).1.1, (hfn fd hfd).1.2⟩,
    (hfn fd hfd).2⟩, hst⟩, fun h hh' => handlerInW4m_mono mtI_of_mtG (hh h hh')⟩, heff⟩, hen⟩,
    hargs⟩, hR⟩

/-! ### Payload borrows as operands (decision 797) -/

/-- No parameter but the last may hold a payload borrow: a payload borrow operand is a call's or
perform's last, so it is never pending while another operand runs. -/
def payLastPs (ps : List Param) : Bool := ps.dropLast.all (!payRefTy ·.ty)

/-- Every function and op takes a parameter that may hold a payload borrow only last
(decision 797). -/
def payLast (p : Program) : Bool :=
  p.fns.all (payLastPs ·.params) && p.effects.all (·.ops.all (payLastPs ·.params))

theorem payLastPs_of {ps : List Param} (h : ∀ q ∈ ps, payRefTy q.ty = false) :
    payLastPs ps = true := by
  simp only [payLastPs, List.all_eq_true, Bool.not_eq_true']
  exact fun q hq => h q (List.dropLast_subset _ hq)

/-- Where no parameter may hold a payload borrow, every one is last. -/
theorem payLast_of_payParam {p : Program} (h : payParam p = false) : payLast p = true := by
  simp only [payParam, Bool.or_eq_false_iff] at h
  obtain ⟨⟨hf, he⟩, -⟩ := h
  simp only [payLast, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun fd hfd => payLastPs_of fun q hq => ?_, fun ed hed od hod => payLastPs_of fun q hq => ?_⟩
  · cases hr : payRefTy q.ty
    · rfl
    · rw [List.any_eq_true.mpr ⟨fd, hfd, List.any_eq_true.mpr ⟨q, hq, hr⟩⟩] at hf; cases hf
  · cases hr : payRefTy q.ty
    · rfl
    · rw [List.any_eq_true.mpr ⟨ed, hed, List.any_eq_true.mpr ⟨od, hod,
        List.any_eq_true.mpr ⟨q, hq, hr⟩⟩⟩] at he; cases he

/-- `match &x {…}` or `match &mut x {…}` of a local, or `match &*o {…}` through a borrow local (not
`&mut`) beside fields no code borrows, in a program whose parameters hold a payload borrow only
last (decision 797): `mtC`'s and `mtJ`'s cases without `!payParam p`. -/
def mtL (p : Program) (mt : Bool) (q : Place) : Bool :=
  payLast p && match q with
    | .var _ => true
    | .deref (.var _) => !mt && p.handlers.all (·.fields.all fun f => !fieldB p f.name)
    | _ => false

theorem mtL_of_mtC {p : Program} : ∀ mt q, mtC p mt q = true → mtL p mt q = true := by
  intro mt q h
  simp only [mtC, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hp, h⟩ := h
  simp only [mtL, payLast_of_payParam hp, Bool.true_and]
  cases q with
  | var _ => rfl
  | deref q' =>
    cases q' with
    | var _ =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.isEmpty_iff] at h ⊢
      exact ⟨h.1, fun hd hh f hf => by rw [h.2 hd hh] at hf; cases hf⟩
    | _ => simp at h
  | _ => simp at h

theorem mtL_of_mtJ {p : Program} : ∀ mt q, mtJ p mt q = true → mtL p mt q = true := by
  intro mt q h
  simp only [mtJ, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hm, hp⟩, h⟩ := h
  simp only [mtL, payLast_of_payParam hp, Bool.true_and]
  cases q with
  | deref q' =>
    cases q' with
    | var _ => simp only [hm, Bool.not_false, Bool.true_and]; exact h
    | _ => simp at h
  | _ => simp at h

/-- `mtI`, or a by-borrow `match` `mtL` admits (decision 797). -/
def mtK (p : Program) (mt : Bool) (q : Place) : Bool := mtI p mt q || mtL p mt q

theorem mtK_of_mtI {p : Program} : ∀ mt q, mtI p mt q = true → mtK p mt q = true := by
  intro mt q h; simp [mtK, h]

/-- **Kernel W₄**, the fragment `w4_sound` proves (decision 798): Kernel W₄ syntax (`inW4k`, which
contains it by `inW4k_of_inW4`) whose
- code is `finInM (mtK p) false` (`exprInW4l` code plus `match &x`/`&mut x` of a local, `*b = e`,
  and `match &*o` through a borrow local, `mtK`) and drop glue `exprInW4l`;
- handlers are `handlerInW4m (mtK p)` (fields of W₂ types; `&self.f` in clause bodies; a `shared`
  handler's `finally` any such code, an exclusive one's `finInM` code, which may borrow `self` but
  installs no `with` while it does);
- functions', ops' and clauses' arguments are `argsIn`/`progArgsOk` (operands after a call's or
  perform's first borrow operand atomic; a borrow of a field handed to a parameter only as
  `fieldB` allows; a parameter that may hold a payload borrow last, `payLast`);
- op results borrow handler state only where it is `shared`, or no handler has a `raise` clause;
- no `raise` clause takes a borrow parameter (`raiseNoRef` in `progArgsOk`; `naEnter` marks it).
It is `inW4mj` over `mtK` (payload borrows as operands, decision 797; `inW4_of_inW4mj`). -/
def inW4 (p : Program) : Bool :=
  p.fns.all (fun fd => finInM (mtK p) false fd.body && fd.params.all (tyW4 ·.ty) && retW4 fd.ret) &&
    (p.structs.all fun s => s.dropCaps.isEmpty && fieldsF p s && s.drop.all exprInW4l) &&
    p.handlers.all (handlerInW4m (mtK p)) &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW4 ·.ty) && retW4 od.ret) &&
    (p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)) &&
    progArgsOk p && (!opRetRef p || (!stateful p || sharedState p || !hasRaise p))

/-- Decision 797's name for `inW4`, kept for `w4mk_sound`'s statement. -/
abbrev inW4mk (p : Program) : Bool := inW4 p

theorem inW4_of_inW4mk {p : Program} (h : inW4mk p = true) : inW4 p = true := h

theorem inW4_of_inW4mj {p : Program} (h : inW4mj p = true) : inW4 p = true := by
  simp only [inW4mj, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, hargs⟩, hR⟩ := h
  simp only [inW4, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨⟨fun fd hfd => ⟨⟨finInM_mono mtK_of_mtI _ (hfn fd hfd).1.1, (hfn fd hfd).1.2⟩,
    (hfn fd hfd).2⟩, fun s hs => ⟨by simpa using fieldsF_of_bare p (hst s hs).1, (hst s hs).2⟩⟩,
    fun h hh' => handlerInW4m_mono mtK_of_mtI (hh h hh')⟩, heff⟩,
    hen⟩, hargs⟩, hR⟩

/-! ### The fragment is inside the syntax -/

mutual
theorem exprInW4_of_w4m {mk : Bool → Place → Bool} : ∀ e : Expr,
    exprInW4m mk e = true → exprInW4 e = true
  | .borrowMut _ q, _ => by cases q <;> simp_all [exprInW4m, exprInW4]
  | .assign _ _ e, h => by
    simp only [exprInW4m] at h; simp only [exprInW4, exprInW4_of_w4m e h]
  | .let_ _ _ ann a b, h => by
    simp only [exprInW4m, Bool.and_eq_true] at h
    simp only [exprInW4, h.1.1, exprInW4_of_w4m a h.1.2, exprInW4_of_w4m b h.2, Bool.and_self]
  | .seq _ a b, h | .bin _ _ a b, h | .onAbort _ a b, h => by
    simp only [exprInW4m, Bool.and_eq_true] at h
    simp only [exprInW4, exprInW4_of_w4m a h.1, exprInW4_of_w4m b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [exprInW4m, Bool.and_eq_true] at h
    simp only [exprInW4, exprInW4_of_w4m c h.1.1, exprInW4_of_w4m t h.1.2, exprInW4_of_w4m e h.2,
      Bool.and_self]
  | .event _ e, h | .abort _ e, h => by
    simp only [exprInW4m] at h; simp only [exprInW4, exprInW4_of_w4m e h]
  | .call _ _ _ _ args, h | .perform _ _ _ args, h | .variant _ _ _ args, h => by
    simp only [exprInW4m] at h; simp only [exprInW4, exprsInW4_of_w4m args h]
  | .fieldLit _ _ _ args, h => by
    simp only [exprInW4m, Bool.and_eq_true] at h
    simp only [exprInW4, h.1, exprsInW4_of_w4m args h.2, Bool.and_self]
  | .with_ _ _ _ _ args body, h => by
    simp only [exprInW4m, Bool.and_eq_true] at h
    simp only [exprInW4, exprsInW4_of_w4m args h.1, exprInW4_of_w4m body h.2, Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [exprInW4m, Bool.and_eq_true] at h
    simp only [exprInW4, h.1.1, exprInW4_of_w4m x h.1.2, exprsInW4_of_w4m bodies h.2,
      Bool.and_self]
  | .match_ _ (some _) x pats bodies, h => by
    cases x with
    | read l q =>
      simp only [exprInW4m, Bool.and_eq_true] at h
      simp only [exprInW4, h.1.2, exprsInW4_of_w4m bodies h.2, Bool.and_self]
    | _ => simp [exprInW4m] at h
  | .resume .., h | .cancel .., h
  | .destroyCaps .., h | .queue _, h | .push .., h | .pop .., h | .dropEmpty .., h => by
    simp [exprInW4m] at h
  | .borrow .., _ | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .coin _, _ | .read .., _
  | .structLit .., _ | .destroy .., _ | .discard .., _ | .forget .., _ => rfl

theorem exprsInW4_of_w4m {mk : Bool → Place → Bool} : ∀ es : List Expr,
    exprsInW4m mk es = true → exprsInW4 es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [exprsInW4m, Bool.and_eq_true] at h
    simp only [exprsInW4, exprInW4_of_w4m e h.1, exprsInW4_of_w4m es h.2, Bool.and_self]
end

mutual
theorem tailInW4_of_w4m {mk : Bool → Place → Bool} (k : String) : ∀ e : Expr,
    tailInW4m mk k e = true → tailInW4 k e = true
  | .borrowMut _ q, h => by cases q <;> simp_all [tailInW4m, exprInW4m, tailInW4, exprInW4]
  | .resume _ _ v, h => by
    simp only [tailInW4m, Bool.and_eq_true] at h
    simp only [tailInW4, h.1, exprInW4_of_w4m v h.2, Bool.and_self]
  | .cancel .., h => by simpa [tailInW4m, tailInW4] using h
  | .let_ _ _ ann a b, h => by
    simp only [tailInW4m, Bool.and_eq_true] at h
    simp only [tailInW4, h.1.1.1, h.1.1.2, exprInW4_of_w4m a h.1.2, tailInW4_of_w4m k b h.2,
      Bool.and_self]
  | .seq _ a b, h => by
    simp only [tailInW4m, Bool.and_eq_true] at h
    simp only [tailInW4, exprInW4_of_w4m a h.1, tailInW4_of_w4m k b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [tailInW4m, Bool.and_eq_true] at h
    simp only [tailInW4, exprInW4_of_w4m c h.1.1, tailInW4_of_w4m k t h.1.2,
      tailInW4_of_w4m k e h.2, Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [tailInW4m, Bool.and_eq_true] at h
    simp only [tailInW4, h.1.1.1, exprInW4_of_w4m x h.1.1.2, h.1.2, tailsInW4_of_w4m k bodies h.2,
      Bool.and_self]
  | .match_ _ (some _) x pats bodies, h => by
    cases x with
    | read l q =>
      simp only [tailInW4m, Bool.and_eq_true] at h
      simp only [tailInW4, h.1.1.2, h.1.2, tailsInW4_of_w4m k bodies h.2, Bool.and_self]
    | _ => simp [tailInW4m, exprInW4m] at h
  | .unit _, h | .int .., h | .bool .., h | .str .., h | .read .., h | .bin .., h
  | .structLit .., h | .destroy .., h | .destroyCaps .., h | .discard .., h | .forget .., h
  | .borrow .., h | .assign .., h | .call .., h | .perform .., h | .with_ .., h | .variant .., h
  | .onAbort .., h | .abort .., h | .coin _, h | .event .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h | .fieldLit .., h => by
    simp only [tailInW4m] at h; simp only [tailInW4]; exact exprInW4_of_w4m _ h

theorem tailsInW4_of_w4m {mk : Bool → Place → Bool} (k : String) : ∀ es : List Expr,
    tailsInW4m mk k es = true → tailsInW4 k es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [tailsInW4m, Bool.and_eq_true] at h
    simp only [tailsInW4, tailInW4_of_w4m k e h.1, tailsInW4_of_w4m k es h.2, Bool.and_self]
end

theorem handlerInW4_of_w4m {mk : Bool → Place → Bool} {h : HandlerDecl}
    (hh : handlerInW4m mk h = true) : handlerInW4 h = true := by
  simp only [handlerInW4m, Bool.and_eq_true, List.all_eq_true] at hh
  obtain ⟨⟨hf, hcl⟩, hfin⟩ := hh
  simp only [handlerInW4, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨hf, fun cl hc => ?_⟩, ?_⟩
  · obtain ⟨hp, hb⟩ := hcl cl hc
    refine ⟨hp, ?_⟩
    revert hb
    cases cl.cont with
    | some k =>
      simp only [Bool.and_eq_true]
      exact fun hb => ⟨hb.1, tailInW4_of_w4m k _ hb.2⟩
    | none =>
      simp only [Bool.and_eq_true]
      exact fun hb => ⟨hb.1, exprInW4_of_w4m _ hb.2⟩
  · revert hfin
    cases h.shared <;> cases h.finBody <;> simp
    all_goals first
      | exact exprInW4_of_w4m _
      | exact fun h1 => h1.elim (fun h1 => exprInW4_of_w4m _ (exprInW4m_of_finInM _ h1))
          (fun h1 => exprInW4_of_w4m _ (exprInW4m_of_finInM _ h1))

/-- The proved fragment is inside Kernel W₄ syntax. -/
theorem inW4k_of_inW4 {p : Program} (h : inW4 p = true) : inW4k p = true := by
  simp only [inW4, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hfn, hst⟩, hh⟩, heff⟩, hen⟩, -⟩, -⟩ := h
  simp only [inW4k, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨fun fd hfd => ?_, fun s hs => ?_⟩, fun h hh' => handlerInW4_of_w4m (hh h hh')⟩,
    heff⟩, hen⟩
  · obtain ⟨⟨hb, hp⟩, hr⟩ := hfn fd hfd
    exact ⟨⟨exprInW4_of_w4m _ (exprInW4m_of_finInM _ hb), hp⟩, hr⟩
  · obtain ⟨hc, hd⟩ := hst s hs
    refine ⟨hc, ?_⟩
    revert hd; cases s.drop <;> simp
    exact fun hd => exprInW4_of_w4m (mk := fun _ _ => true) _
      (exprInW4m_of_finInM _ (finInM_of_w4l _ hd))

/-! ## Side conditions of the refinement on W₄ (step 9, stage 0) -/

/-- Whether a local bound to `e` may be of a type that must be destroyed, read off `e`'s syntax:
`false` only for a literal, an arithmetic or comparison, a borrow, a read through a borrow, a
read of such a local, a struct literal or a call whose type needs no destruction. `E` says it of
the locals in scope. -/
def mdVal (p : Program) (E : List (String × Bool)) : Expr → Bool
  | .unit _ | .int .. | .bool .. | .str .. | .bin .. | .coin _ | .borrow .. | .read _ (.deref _) => false
  | .read _ (.var y) => (E.lookup y).getD true
  | .structLit _ n | .fieldLit _ n .. => md p (.struct n)
  | .call _ f _ _ _ => (findFn p f).all fun fd => md p fd.ret
  | _ => true

mutual
/-- The locals `e` assigns that may be of a type that must be destroyed, innermost binding by
`E`. -/
def assignsMd (p : Program) (E : List (String × Bool)) : Expr → List String
  | .assign _ (.var x) e => (if (E.lookup x).getD true then [x] else []) ++ assignsMd p E e
  | .assign _ _ e | .event _ e | .abort _ e | .resume _ _ e => assignsMd p E e
  | .let_ _ x ann a b =>
    assignsMd p E a ++ assignsMd p ((x, (ann.map (md p)).getD (mdVal p E a)) :: E) b
  | .seq _ a b | .bin _ _ a b | .onAbort _ a b => assignsMd p E a ++ assignsMd p E b
  | .if_ _ c t e => assignsMd p E c ++ assignsMd p E t ++ assignsMd p E e
  | .call _ _ _ _ args | .perform _ _ _ args | .variant _ _ _ args | .fieldLit _ _ _ args =>
    assignsMdL p E args
  | .with_ _ c _ _ args body => assignsMdL p E args ++ assignsMd p ((c, false) :: E) body
  | .match_ _ b x pats bodies => assignsMd p E x ++ assignsArms p E b.isNone pats bodies
  | _ => []
def assignsMdL (p : Program) (E : List (String × Bool)) : List Expr → List String
  | [] => []
  | e :: es => assignsMd p E e ++ assignsMdL p E es
/-- By value a binder takes a payload (whose type the pattern does not say), by borrow a borrow. -/
def assignsArms (p : Program) (E : List (String × Bool)) (bv : Bool) : List Pat → List Expr → List String
  | pat :: pats, body :: bodies =>
    assignsMd p (pat.binders.map (·.1, bv) ++ E) body ++ assignsArms p E bv pats bodies
  | _, _ => []
end

mutual
/-- The locals `e` may consume: read by value (a move unless a copy), destroyed, discarded or
forgotten. By name, so a shadowed local counts with the one shadowing it. -/
def consumes : Expr → List String
  | .read _ (.var x) | .destroy _ x | .destroyCaps _ _ x | .discard _ x | .forget _ x => [x]
  | .assign _ _ e | .event _ e | .abort _ e | .resume _ _ e => consumes e
  | .let_ _ _ _ a b | .seq _ a b | .bin _ _ a b | .onAbort _ a b => consumes a ++ consumes b
  | .if_ _ c t e => consumes c ++ consumes t ++ consumes e
  | .call _ _ _ _ args | .perform _ _ _ args | .variant _ _ _ args | .fieldLit _ _ _ args =>
    consumesL args
  | .with_ _ _ _ _ args body => consumesL args ++ consumes body
  | .match_ _ none x _ bodies => consumes x ++ consumesL bodies
  | .match_ _ (some _) _ _ bodies => consumesL bodies
  | _ => []
def consumesL : List Expr → List String
  | [] => []
  | e :: es => consumes e ++ consumesL es
end

/-- A unit body with parameters `ps` assigns no local it may consume that must be destroyed. -/
def reinitFree (p : Program) (ps : List Param) (b : Expr) : Bool :=
  (assignsMd p (ps.map fun q => (q.name, md p q.ty)) b).all fun x => !(consumes b).contains x

/-- A side condition of the refinement on W₄ (core.md §9 *Refinement*): no unit assigns a local
that must be destroyed and that it may have moved. `check₂` re-initialises a moved local only if
it needs no destruction (`chk`'s `.assign` arm, so that `Entry.GLe`'s ownership clause still binds
what must be destroyed; step 8.6); weir and `KW.check` re-initialise any moved local
(W-ExplicitDrop rejects only an owned one that must be destroyed). -/
def NoReinit (p : Program) : Prop :=
  (∀ fd ∈ p.fns, reinitFree p fd.params fd.body = true) ∧
  (∀ s ∈ p.structs, ∀ b, s.drop = some b → reinitFree p [] b = true) ∧
  ∀ h ∈ p.handlers, (∀ cl ∈ h.clauses, reinitFree p cl.params cl.body = true) ∧
    ∀ b, h.finBody = some b → reinitFree p [] b = true

/-- A side condition of the refinement on W₄: a `shared` handler with fields and a `finally`
declares a `mut` field. `check₂` kills the payload borrows into `self`'s state at every entry of
the own capability; weir only where a clause may write it (decision 768: `mut` fields,
A-finally-own-op-no-mut). -/
def OwnWrites (p : Program) : Prop :=
  ∀ h ∈ p.handlers, h.shared = true → h.finBody.isSome = true → h.fields ≠ [] →
    ∃ f ∈ h.fields, f.name ∈ h.mutFields

mutual
/-- `W3.contUse` over W₄ tails: a by-borrow `match`'s arms are tails too (§1). -/
def contUse (k : String) : Expr → Bool
  | .resume _ _ v => !(fv v).contains k
  | .cancel .. => true
  | .let_ _ _ _ a b => !(fv a).contains k && contUse k b
  | .seq _ a b => !(fv a).contains k && contUse k b
  | .if_ _ c t e => !(fv c).contains k && contUse k t && contUse k e
  | .match_ _ none x _ bodies => !(fv x).contains k && contUses k bodies
  | e@(.match_ _ (some _) x _ bodies) => !(fv e).contains k || (!(fv x).contains k && contUses k bodies)
  | e => !(fv e).contains k
def contUses (k : String) : List Expr → Bool
  | [] => true
  | e :: es => contUse k e && contUses k es
end

/-- `W3.ContSyn` over W₄ tails. -/
def ContSyn (p : Program) : Prop :=
  ∀ h ∈ p.handlers, ∀ cl ∈ h.clauses, ∀ k, cl.cont = some k → kindS cl.kind = true →
    contUse k cl.body = true

instance (p : Program) : Decidable (NoReinit p) := by unfold NoReinit; infer_instance
instance (p : Program) : Decidable (OwnWrites p) := by unfold OwnWrites; infer_instance

instance (p : Program) : Decidable (ContSyn p) := by unfold ContSyn; infer_instance
instance (p : Program) : Decidable (W3.CancelLive p) := by unfold W3.CancelLive; infer_instance

/-- The side conditions of the refinement on W₄: W₃'s, and the two above, each vacuous on W₃. -/
def W4Side (p : Program) : Prop := ContSyn p ∧ W3.CancelLive p ∧ NoReinit p ∧ OwnWrites p

instance (p : Program) : Decidable (W4Side p) := by unfold W4Side; infer_instance

mutual
theorem assignsMd_w2 {p : Program} : ∀ (E : List (String × Bool)) (e : Expr), exprInW2 e = true →
    assignsMd p E e = []
  | E, .let_ _ x ann a b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [assignsMd, assignsMd_w2 E a h.1.2, assignsMd_w2 _ b h.2, List.append_nil]
  | E, .seq _ a b, h | E, .bin _ _ a b, h | E, .onAbort _ a b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [assignsMd, assignsMd_w2 E a h.1, assignsMd_w2 E b h.2, List.append_nil]
  | E, .if_ _ c t e, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [assignsMd, assignsMd_w2 E c h.1.1, assignsMd_w2 E t h.1.2, assignsMd_w2 E e h.2,
      List.append_nil]
  | E, .event _ e, h | E, .abort _ e, h => by
    simp only [exprInW2] at h; simp only [assignsMd, assignsMd_w2 E e h]
  | E, .call _ _ _ _ args, h => by
    simp only [exprInW2, Bool.and_eq_true] at h; simp only [assignsMd, assignsMdL_w2 E args h.2]
  | E, .perform _ _ _ args, h | E, .variant _ _ _ args, h => by
    simp only [exprInW2] at h; simp only [assignsMd, assignsMdL_w2 E args h]
  | E, .with_ _ _ _ _ args body, h => by
    simp only [exprInW2, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, hb⟩ := h
    simp only [assignsMd, assignsMdL, assignsMd_w2 _ body hb, List.append_nil]
  | E, .match_ _ none x pats bodies, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [assignsMd, assignsMd_w2 E x h.1.2, assignsArms_w2 E _ pats bodies h.2,
      List.append_nil]
  | _, .match_ _ (some _) .., h | _, .resume .., h | _, .cancel .., h | _, .assign .., h
  | _, .borrow .., h | _, .fieldLit .., h
  | _, .destroyCaps .., h | _, .queue _, h | _, .push .., h | _, .pop .., h | _, .dropEmpty .., h => by
    simp [exprInW2] at h
  | _, .unit _, _ | _, .int .., _ | _, .bool .., _ | _, .str .., _ | _, .coin _, _ | _, .read .., _
  | _, .structLit .., _ | _, .destroy .., _ | _, .discard .., _ | _, .forget .., _ => by
    simp [assignsMd]
theorem assignsMdL_w2 {p : Program} : ∀ (E : List (String × Bool)) (es : List Expr),
    exprsInW2 es = true → assignsMdL p E es = []
  | _, [], _ => rfl
  | E, e :: es, h => by
    simp only [exprsInW2, Bool.and_eq_true] at h
    simp only [assignsMdL, assignsMd_w2 E e h.1, assignsMdL_w2 E es h.2, List.append_nil]
theorem assignsArms_w2 {p : Program} : ∀ (E : List (String × Bool)) (bv : Bool) (pats : List Pat)
    (bodies : List Expr), exprsInW2 bodies = true → assignsArms p E bv pats bodies = []
  | E, bv, pat :: pats, body :: bodies, h => by
    simp only [exprsInW2, Bool.and_eq_true] at h
    simp only [assignsArms, assignsMd_w2 _ body h.1, assignsArms_w2 E bv pats bodies h.2,
      List.append_nil]
  | _, _, [], _, _ | _, _, _ :: _, [], _ => by simp [assignsArms]
end


mutual
theorem assignsMd_T {p : Program} : ∀ (E : List (String × Bool)) (e : Expr), W3.exprT e = true →
    assignsMd p E e = []
  | E, .resume _ _ v, h => by
    simp only [W3.exprT] at h; simp only [assignsMd, assignsMd_w2 E v h]
  | _, .cancel .., _ => by simp [assignsMd]
  | E, .let_ _ x ann a b, h => by
    simp only [W3.exprT, Bool.and_eq_true] at h
    simp only [assignsMd, assignsMd_w2 E a h.1.2, assignsMd_T _ b h.2, List.append_nil]
  | E, .seq _ a b, h => by
    simp only [W3.exprT, Bool.and_eq_true] at h
    simp only [assignsMd, assignsMd_w2 E a h.1, assignsMd_T E b h.2, List.append_nil]
  | E, .if_ _ c t e, h => by
    simp only [W3.exprT, Bool.and_eq_true] at h
    simp only [assignsMd, assignsMd_w2 E c h.1.1, assignsMd_T E t h.1.2, assignsMd_T E e h.2,
      List.append_nil]
  | E, .match_ _ none x pats bodies, h => by
    simp only [W3.exprT, Bool.and_eq_true] at h
    simp only [assignsMd, assignsMd_w2 E x h.1.2, assignsArms_T E _ pats bodies h.2,
      List.append_nil]
  | E, .match_ _ (some b) x pats bodies, h => by simp [W3.exprT, exprInW2] at h
  | E, .unit l, h | E, .int l n, h | E, .bool l n, h | E, .str l n, h | E, .read l q, h
  | E, .bin l o a b, h | E, .structLit l n, h | E, .fieldLit l n fs as, h | E, .destroy l x, h
  | E, .destroyCaps l cs x, h | E, .discard l x, h | E, .forget l x, h | E, .borrow l q, h
  | E, .assign l q a, h | E, .call l f _ cs as, h | E, .perform l c o as, h
  | E, .with_ l c hn cs as b, h | E, .variant l v bb as, h | E, .onAbort l a b, h
  | E, .abort l a, h | E, .coin l, h | E, .event l a, h | E, .queue l, h | E, .push l q k, h
  | E, .pop l q, h | E, .dropEmpty l q, h =>
    assignsMd_w2 E _ (by simpa only [W3.exprT] using h)
theorem assignsArms_T {p : Program} : ∀ (E : List (String × Bool)) (bv : Bool) (pats : List Pat)
    (bodies : List Expr), W3.exprsT bodies = true → assignsArms p E bv pats bodies = []
  | E, bv, pat :: pats, body :: bodies, h => by
    simp only [W3.exprsT, Bool.and_eq_true] at h
    simp only [assignsArms, assignsMd_T _ body h.1, assignsArms_T E bv pats bodies h.2,
      List.append_nil]
  | _, _, [], _, _ | _, _, _ :: _, [], _ => by simp [assignsArms]
end

theorem reinitFree_of_T {p : Program} {ps : List Param} {b : Expr} (h : W3.exprT b = true) :
    reinitFree p ps b = true := by
  simp [reinitFree, assignsMd_T _ b h]

/-- On W₃ (hence W₂) no unit assigns a local. -/
theorem noReinit_of_inW3 {p : Program} (h : W3.inW3 p = true) : NoReinit p := by
  simp only [W3.inW3, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hf, hs⟩, hh⟩, -⟩, -⟩ := h
  refine ⟨fun fd hfd => reinitFree_of_T (W3.exprT_of_w2 _ (hf fd hfd).1.1),
    fun s hs' b hb => ?_, fun hd hhd => ⟨fun cl hcl => ?_, fun b hb => ?_⟩⟩
  · have := (hs s hs').2; rw [hb] at this
    exact reinitFree_of_T (W3.exprT_of_w2 _ (by simpa using this))
  · have := hh hd hhd
    simp only [W3.handlerInW3, Bool.and_eq_true, List.all_eq_true] at this
    have hc := this.1.2 cl hcl
    revert hc; cases cl.cont with
    | some k =>
      simp only [Bool.and_eq_true]
      exact fun hc => reinitFree_of_T (W3.exprT_of_tail k _ hc.2.2)
    | none =>
      simp only [Bool.and_eq_true]
      exact fun hc => reinitFree_of_T (W3.exprT_of_w2 _ hc.2.2)
  · have := hh hd hhd
    simp only [W3.handlerInW3, Bool.and_eq_true] at this
    have hfb := this.2; rw [hb] at hfb
    exact reinitFree_of_T (W3.exprT_of_w2 _ (by simpa using hfb))

/-- On W₃ no handler has fields. -/
theorem ownWrites_of_inW3 {p : Program} (h : W3.inW3 p = true) : OwnWrites p := by
  simp only [W3.inW3, Bool.and_eq_true, List.all_eq_true] at h
  intro hd hhd _ _ hf
  have := h.1.1.2 hd hhd
  simp only [W3.handlerInW3, Bool.and_eq_true, List.isEmpty_iff] at this
  exact absurd this.1.1.2 hf

mutual
theorem contUse_of_w3 (k : String) : ∀ e : Expr, W3.contUse k e = true → contUse k e = true
  | .let_ _ _ _ a b, h => by
    simp only [W3.contUse, Bool.and_eq_true] at h; simp only [contUse, h.1, contUse_of_w3 k b h.2, Bool.and_self]
  | .seq _ a b, h => by
    simp only [W3.contUse, Bool.and_eq_true] at h; simp only [contUse, h.1, contUse_of_w3 k b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [W3.contUse, Bool.and_eq_true] at h
    simp only [contUse, h.1.1, contUse_of_w3 k t h.1.2, contUse_of_w3 k e h.2, Bool.and_self]
  | .match_ _ none x _ bodies, h => by
    simp only [W3.contUse, Bool.and_eq_true] at h
    simp only [contUse, h.1, contUses_of_w3 k bodies h.2, Bool.and_self]
  | .match_ _ (some _) .., h => by
    simp only [W3.contUse] at h; simp only [contUse, h, Bool.true_or]
  | .resume .., h | .cancel .., h | .unit _, h | .int .., h | .bool .., h | .str .., h
  | .read .., h | .bin .., h | .structLit .., h | .fieldLit .., h | .destroy .., h
  | .destroyCaps .., h | .discard .., h | .forget .., h | .borrow .., h | .assign .., h
  | .call .., h | .perform .., h | .with_ .., h | .variant .., h | .onAbort .., h | .abort .., h
  | .coin _, h | .event .., h | .queue _, h | .push .., h | .pop .., h | .dropEmpty .., h
  | .project .., h | .borrowMut .., h | .new .., h | .arena .., h | .activate .., h
  | .allocRef .., h | .tracked .., h | .pool .., h | .genNew .., h | .genGet .., h | .genSet .., h
  | .genFree .., h | .genLive .., h => by
    simp only [W3.contUse] at h; simp only [contUse, h]
theorem contUses_of_w3 (k : String) : ∀ es : List Expr, W3.contUses k es = true →
    contUses k es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [W3.contUses, Bool.and_eq_true] at h
    simp only [contUses, contUse_of_w3 k e h.1, contUses_of_w3 k es h.2, Bool.and_self]
end

theorem contSyn_of_w3 {p : Program} (h : W3.ContSyn p) : ContSyn p :=
  fun hd hhd cl hcl k hk hs => contUse_of_w3 k _ (h hd hhd cl hcl k hk hs)

theorem w4Side_of_inW3 {p : Program} (h : W3.inW3 p = true) (hs : W3.W3Side p) : W4Side p :=
  ⟨contSyn_of_w3 hs.1, hs.2, noReinit_of_inW3 h, ownWrites_of_inW3 h⟩

/-- On W₂ every side condition is vacuous. -/
theorem w4Side_of_inW2 {p : Program} (h : inW2 p = true) : W4Side p := by
  have hw := h
  simp only [inW2, Bool.and_eq_true, List.all_eq_true] at hw
  obtain ⟨⟨⟨⟨hf, hs⟩, hh⟩, -⟩, -⟩ := hw
  have h2 := W3.w3Side_of_inW2 h
  refine ⟨contSyn_of_w3 h2.1, h2.2, ⟨fun fd hfd => reinitFree_of_T (W3.exprT_of_w2 _ (hf fd hfd).1.1),
    fun s hs' b hb => ?_, fun hd hhd => ⟨fun cl hcl => ?_, fun b hb => ?_⟩⟩, ?_⟩
  · have := (hs s hs').2; rw [hb] at this
    exact reinitFree_of_T (W3.exprT_of_w2 _ (by simpa using this))
  · have := hh hd hhd
    simp only [handlerInW2, Bool.and_eq_true, List.all_eq_true] at this
    exact reinitFree_of_T (W3.exprT_of_w2 _ (this.1.2 cl hcl).2)
  · have := hh hd hhd
    simp only [handlerInW2, Bool.and_eq_true] at this
    have hfb := this.2; rw [hb] at hfb
    exact reinitFree_of_T (W3.exprT_of_w2 _ (by simpa using hfb))
  · intro hd hhd _ _ hf
    have := hh hd hhd
    simp only [handlerInW2, Bool.and_eq_true, List.isEmpty_iff] at this
    exact absurd this.1.1.2 hf

end KW.W4
