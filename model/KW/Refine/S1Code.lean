/-
The code the W₄ refinement covers (step 9, stage 1, code part; research/w4-kernel.md §7): unit
bodies of W₂ code widened by slice S1a (decision 3400): reads `*…*x` through borrow locals, `let`
annotations of W₄ types and assignments `x = e` to a local; by S1b (decision 3402) borrows `&x` of a
local; by S2 (decision 3510) `match &x` of a local. A guard and the code it guards stay W₂ (no guard
over such code, slice G's work), and suspending clauses' tails stay W₃'s.
-/
module

public import KW.W3
public import KW.W4
public import KW.Refine.ChkSelf

@[expose] public section

namespace KW.Refine
open KW.W2

/-- `*…*x`: a place read through borrow locals, rooted at a local other than `self`. -/
def derefVar : Place → Bool
  | .var x => x != "self"
  | .deref q => derefVar q
  | _ => false

mutual
/-- The locals `e` assigns whole (`x = v`), by name: an inner binding of the same name counts. -/
def asgs : Expr → List String
  | .assign _ (.var x) e => x :: asgs e
  | .assign _ _ e | .event _ e | .abort _ e | .resume _ _ e => asgs e
  | .let_ _ _ _ a b | .seq _ a b | .bin _ _ a b | .onAbort _ a b => asgs a ++ asgs b
  | .if_ _ c t e => asgs c ++ asgs t ++ asgs e
  | .call _ _ _ _ args | .perform _ _ _ args | .variant _ _ _ args | .fieldLit _ _ _ args =>
    asgsL args
  | .with_ _ _ _ _ args body => asgsL args ++ asgs body
  | .match_ _ _ x _ bodies => asgs x ++ asgsL bodies
  | .project _ x _ | .new _ _ x => asgs x
  | _ => []
def asgsL : List Expr → List String
  | [] => []
  | e :: es => asgs e ++ asgsL es
end

mutual
/-- The locals `e` borrows, by name (`&x`, S1b; the scrutinee of `match &x`, S2). -/
def borrowsOf : Expr → List String
  | .borrow _ (.var x) => [x]
  | .match_ _ (some _) (.read _ (.var x)) _ bodies => x :: borrowsOfL bodies
  | .assign _ _ e | .event _ e | .abort _ e | .resume _ _ e => borrowsOf e
  | .let_ _ _ _ a b | .seq _ a b | .bin _ _ a b | .onAbort _ a b => borrowsOf a ++ borrowsOf b
  | .if_ _ c t e => borrowsOf c ++ borrowsOf t ++ borrowsOf e
  | .call _ _ _ _ args | .perform _ _ _ args | .variant _ _ _ args | .fieldLit _ _ _ args =>
    borrowsOfL args
  | .with_ _ _ _ _ args body => borrowsOfL args ++ borrowsOf body
  | .match_ _ _ x _ bodies => borrowsOf x ++ borrowsOfL bodies
  | .project _ x _ | .new _ _ x => borrowsOf x
  | _ => []
def borrowsOfL : List Expr → List String
  | [] => []
  | e :: es => borrowsOf e ++ borrowsOfL es
end

mutual
/-- Every assignment `x = e` in the expression to a local `x` declared outside it (not in `B`, the
locals the expression's enclosing part of it declares: a `let`'s for its body, an arm's pattern
binders for the arm) assigns a value naming no local of `B` (slice G, S1b restriction 3 narrowed):
so a holder of a local a `with` body declares never outlives its `with`. -/
def outerAsg (B : List String) : Expr → Bool
  | .assign _ (.var x) e => (B.contains x || (W2.fv e).all (!B.contains ·)) && outerAsg B e
  | .assign _ _ e | .event _ e | .abort _ e | .resume _ _ e => outerAsg B e
  | .let_ _ x _ a b => outerAsg B a && outerAsg (x :: B) b
  | .seq _ a b | .bin _ _ a b | .onAbort _ a b => outerAsg B a && outerAsg B b
  | .if_ _ c t e => outerAsg B c && outerAsg B t && outerAsg B e
  | .call _ _ _ _ args | .perform _ _ _ args | .variant _ _ _ args | .fieldLit _ _ _ args =>
    outerAsgL B args
  | .with_ _ _ _ _ args body => outerAsgL B args && outerAsg B body
  | .match_ _ _ x pats bodies => outerAsg B x && outerAsgArms B pats bodies
  | .project _ x _ | .new _ _ x => outerAsg B x
  | _ => true
def outerAsgL (B : List String) : List Expr → Bool
  | [] => true
  | e :: es => outerAsg B e && outerAsgL B es
def outerAsgArms (B : List String) : List Pat → List Expr → Bool
  | pat :: pats, body :: bodies =>
    outerAsg ((pat.binders.map (·.1)).filter (· != "_") ++ B) body && outerAsgArms B pats bodies
  | _, _ => true
end

/-- No name of `A` is in `B`. -/
def disj (A B : List String) : Bool := A.all fun x => !B.contains x

theorem disj_nil (B : List String) : disj [] B = true := rfl

/-- The side conditions of `x on_abort { g }` (slice G, G2): the block assigns only names free in
it, none of them one the guarded code consumes or borrows (G2 (b)), the guarded code takes no
payload borrow, and it gives a local declared outside it no value naming one declared inside it
(`outerAsg`, G2 (a)): so the install's part of every abort record names only install levels and
check₂'s prune at the guard's run kills nothing, and the block's writes meet no moved or held
entry there (`AsgOK`, by `chk_noMvO`/`chk_noBrO` on `x`). Slice B: the block names no `self`
unless it is W₂ code (no `self.f`): check₂'s `guardSelfOk` rejects a guard naming `self` where
`finally` owns fields, weir accepts, so B keeps `self.f` guards out (`codeS1_of_w2` stands). -/
def guardSide (x g : Expr) : Bool :=
  (asgs g).all (W2.fv g).contains && disj (asgs g) (W4.consumes x ++ borrowsOf x) &&
    !Check.takesPayload x && outerAsg [] x && (!(W2.fv g).contains "self" || exprInW2 g)

mutual
/-- S1 code: W₂ code (`exprInW2`), reads `*…*x` (`derefVar`), `let` annotations of W₄ types,
assignments `x = e` to a local (S1a), borrows `&x` of a local (S1b) and `match &x` of a local (S2);
`match &mut x` of a local whose arms use its binders only as `*b` (`Check.muWhole` false, so
`Check.usesMut` stays false, decision 3522). A write `*b = e` through a binder is outside it
(decision 6535): `check₂` kills there every shared borrow reaching the scrutinee
(`Ctx.writtenThrough`), which weir ends only through loans its origins may reach indirectly, a
correspondence the relation does not carry;
`x on_abort { g }` of S1 `x` and `g`, `x` taking no payload borrow (slice G). A name a later part
of an expression assigns is consumed (`W4.consumes`, by name) by no earlier part, nor by the
assigned value, and operands assign nothing:
check₂ re-initialises only a moved local that need not be destroyed (step 8.6), weir any. Nor is it
borrowed (`borrowsOf`, by name) by an earlier part or the assigned value (S1b), nor assigned in the
arms of a `match &x` of it (S2): a write of a local no borrow holds makes weir's fresh generation
(`asgGen`) cut no borrow's origin. A `with` body assigns a local declared outside it only a value
naming no local declared inside it (`outerAsg`, slice G): an assignment there could make a borrow
outer to a block local hold it, and the abort records `check₂` keeps unpruned would then name a
level that ended (S1b). Slice B: reads `self.f` of a handler field (a move of a non-copy one in
`finally`), and `with` arguments (the handler's fields) of S1 code that assign nothing, the body
assigning no name they consume or borrow. -/
def codeS1 : Expr → Bool
  | .unit _ | .int .. | .bool .. | .str .. | .coin _ | .read _ (.var _) | .structLit .. => true
  | .read _ (.selfField _) => true
  | .read _ (.deref q) => derefVar q
  | .borrow _ (.var x) => x != "self"
  | .destroy .. | .discard .. | .forget .. => true
  | .assign _ (.var x) e =>
    x != "self" && codeS1 e && !(W4.consumes e).contains x && !(borrowsOf e).contains x
  | .let_ _ _ ann a b =>
    ann.all W4.tyW4 && codeS1 a && codeS1 b && disj (asgs b) (W4.consumes a ++ borrowsOf a)
  | .seq _ a b | .bin _ _ a b =>
    codeS1 a && codeS1 b && disj (asgs b) (W4.consumes a ++ borrowsOf a)
  | .onAbort _ a b => codeS1 a && codeS1 b && guardSide a b
  | .if_ _ c t e =>
    codeS1 c && codeS1 t && codeS1 e && disj (asgs t ++ asgs e) (W4.consumes c ++ borrowsOf c)
  | .event _ e | .abort _ e => codeS1 e
  | .call _ _ ts _ args => ts.isEmpty && codesS1 args && (asgsL args).isEmpty
  | .perform _ _ _ args => codesS1 args && (asgsL args).isEmpty
  | .with_ _ _ _ _ args body =>
    codesS1 args && (asgsL args).isEmpty && disj (asgs body) (W4.consumesL args ++ borrowsOfL args) &&
      codeS1 body && disj (asgs body) (borrowsOf body)
  | .variant _ _ _ args => codesS1 args && (asgsL args).isEmpty
  | .match_ _ none x pats bodies =>
    (pats.length == bodies.length) && codeS1 x && codesS1 bodies &&
      disj (asgsL bodies) (W4.consumes x ++ borrowsOf x)
  | .match_ _ (some m) (.read _ (.var x)) pats bodies =>
    x != "self" && (pats.length == bodies.length) && codesS1 bodies && disj (asgsL bodies) [x] &&
      (!m || !Check.muWhole pats bodies)
  | _ => false
def codesS1 : List Expr → Bool
  | [] => true
  | e :: es => codeS1 e && codesS1 es
end

mutual
/-- S1a code, or a W₃ tail of some `cont` binder (`W3.exprT` over `codeS1`), or (S3, decision
3521) a `match &*o` through a borrow local whose arms are such code: what the frame statements
cover. -/
def codeT : Expr → Bool
  | .resume _ _ v => exprInW2 v
  | .cancel .. => true
  | .let_ _ _ ann a b => ann.all W4.tyW4 && codeS1 a && codeT b
  | .seq _ a b => codeS1 a && codeT b
  | .if_ _ c t e => codeS1 c && codeT t && codeT e
  | .match_ _ none x pats bodies => (pats.length == bodies.length) && codeS1 x && codesT bodies
  | .match_ _ (some false) (.read _ (.deref (.var o))) pats bodies =>
    o != "self" && (pats.length == bodies.length) && codesT bodies
  | e => codeS1 e
def codesT : List Expr → Bool
  | [] => true
  | e :: es => codeT e && codesT es
end

theorem tyW4_ann {ann : Option Ty} (h : ann.all tyW2 = true) : ann.all W4.tyW4 = true :=
  W4.annW4 h

mutual
/-- W₂ code assigns nothing. -/
theorem asgs_w2 : ∀ e : Expr, exprInW2 e = true → asgs e = []
  | .let_ _ _ _ a b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [asgs, asgs_w2 a h.1.2, asgs_w2 b h.2, List.append_nil]
  | .seq _ a b, h | .bin _ _ a b, h | .onAbort _ a b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [asgs, asgs_w2 a h.1, asgs_w2 b h.2, List.append_nil]
  | .if_ _ c t e, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [asgs, asgs_w2 c h.1.1, asgs_w2 t h.1.2, asgs_w2 e h.2, List.append_nil]
  | .event _ e, h | .abort _ e, h => by
    simp only [exprInW2] at h; simp only [asgs, asgs_w2 e h]
  | .call _ _ _ _ args, h => by
    simp only [exprInW2, Bool.and_eq_true] at h; simp only [asgs, asgsL_w2 args h.2]
  | .perform _ _ _ args, h | .variant _ _ _ args, h => by
    simp only [exprInW2] at h; simp only [asgs, asgsL_w2 args h]
  | .with_ _ _ _ _ args body, h => by
    simp only [exprInW2, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, hb⟩ := h
    simp only [asgs, asgsL, asgs_w2 body hb, List.append_nil]
  | .match_ _ none x pats bodies, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [asgs, asgs_w2 x h.1.2, asgsL_w2 bodies h.2, List.append_nil]
  | .match_ _ (some _) .., h | .resume .., h | .cancel .., h | .assign .., h | .borrow .., h
  | .borrowMut .., h | .project .., h | .fieldLit .., h | .destroyCaps .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h | .new .., h => by simp [exprInW2] at h
  | .read .., _ | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .coin _, _
  | .structLit .., _ | .destroy .., _ | .discard .., _ | .forget .., _ => by simp [asgs]
theorem asgsL_w2 : ∀ es : List Expr, exprsInW2 es = true → asgsL es = []
  | [], _ => by simp [asgsL]
  | e :: es, h => by
    simp only [exprsInW2, Bool.and_eq_true] at h
    simp only [asgsL, asgs_w2 e h.1, asgsL_w2 es h.2, List.append_nil]
end

mutual
/-- A W₃ tail assigns nothing. -/
theorem asgs_T : ∀ e : Expr, W3.exprT e = true → asgs e = []
  | .let_ _ _ _ a b, h => by
    simp only [W3.exprT, Bool.and_eq_true] at h
    simp only [asgs, asgs_w2 a h.1.2, asgs_T b h.2, List.append_nil]
  | .seq _ a b, h => by
    simp only [W3.exprT, Bool.and_eq_true] at h
    simp only [asgs, asgs_w2 a h.1, asgs_T b h.2, List.append_nil]
  | .if_ _ c t e, h => by
    simp only [W3.exprT, Bool.and_eq_true] at h
    simp only [asgs, asgs_w2 c h.1.1, asgs_T t h.1.2, asgs_T e h.2, List.append_nil]
  | .match_ _ none x pats bodies, h => by
    simp only [W3.exprT, Bool.and_eq_true] at h
    simp only [asgs, asgs_w2 x h.1.2, asgsL_T bodies h.2, List.append_nil]
  | .resume _ _ v, h => by
    simp only [W3.exprT] at h; simp only [asgs, asgs_w2 v h]
  | .cancel .., _ => by simp [asgs]
  | .match_ _ (some _) .., h => by simp [W3.exprT, exprInW2] at h
  | .unit _, h | .int .., h | .bool .., h | .str .., h | .read .., h | .bin .., h
  | .structLit .., h | .destroy .., h | .destroyCaps .., h | .discard .., h | .forget .., h
  | .borrow .., h | .borrowMut .., h | .assign .., h | .call .., h | .perform .., h | .with_ .., h
  | .variant .., h | .onAbort .., h | .abort .., h | .coin _, h | .event .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h | .project .., h | .fieldLit .., h
  | .new .., h => by
    simp only [W3.exprT] at h; exact asgs_w2 _ h
theorem asgsL_T : ∀ es : List Expr, W3.exprsT es = true → asgsL es = []
  | [], _ => by simp [asgsL]
  | e :: es, h => by
    simp only [W3.exprsT, Bool.and_eq_true] at h
    simp only [asgsL, asgs_T e h.1, asgsL_T es h.2, List.append_nil]
end

mutual
/-- W₂ code takes no payload borrow. -/
theorem takes_w2 : ∀ e : Expr, exprInW2 e = true → Check.takesPayload.go e = false
  | .let_ _ _ _ a b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [Check.takesPayload.go, takes_w2 a h.1.2, takes_w2 b h.2, Bool.or_false]
  | .seq _ a b, h | .bin _ _ a b, h | .onAbort _ a b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [Check.takesPayload.go, takes_w2 a h.1, takes_w2 b h.2, Bool.or_false]
  | .if_ _ c t e, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [Check.takesPayload.go, takes_w2 c h.1.1, takes_w2 t h.1.2, takes_w2 e h.2,
      Bool.or_false]
  | .event _ e, h | .abort _ e, h => by
    simp only [exprInW2] at h; simp only [Check.takesPayload.go, takes_w2 e h]
  | .call _ _ _ _ args, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [Check.takesPayload.go, takesL_w2 args h.2]
  | .perform _ _ _ args, h | .variant _ _ _ args, h => by
    simp only [exprInW2] at h; simp only [Check.takesPayload.go, takesL_w2 args h]
  | .with_ _ _ _ _ args body, h => by
    simp only [exprInW2, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, hb⟩ := h
    simp only [Check.takesPayload.go, Check.takesPayload.goList, takes_w2 body hb, Bool.or_false]
  | .match_ _ none x pats bodies, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [Check.takesPayload.go, Option.isSome_none, takes_w2 x h.1.2, takesL_w2 bodies h.2,
      Bool.or_false]
  | .match_ _ (some _) .., h | .resume .., h | .cancel .., h | .assign .., h
  | .borrowMut .., h | .project .., h | .fieldLit .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h | .new .., h => by simp [exprInW2] at h
  | .read .., _ | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .coin _, _ | .borrow .., _
  | .structLit .., _ | .destroy .., _ | .discard .., _ | .forget .., _ | .destroyCaps .., _ => by
    simp [Check.takesPayload.go]
theorem takesL_w2 : ∀ es : List Expr, exprsInW2 es = true → Check.takesPayload.goList es = false
  | [], _ => rfl
  | e :: es, h => by
    simp only [exprsInW2, Bool.and_eq_true] at h
    simp only [Check.takesPayload.goList, takes_w2 e h.1, takesL_w2 es h.2, Bool.or_false]
end

mutual
/-- W₂ code assigns nothing, so `outerAsg` holds of it under any binders. -/
theorem outerAsg_w2 : ∀ (B : List String) (e : Expr), exprInW2 e = true → outerAsg B e = true
  | B, .let_ _ _ _ a b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [outerAsg, outerAsg_w2 _ a h.1.2, outerAsg_w2 _ b h.2, Bool.and_self]
  | B, .seq _ a b, h | B, .bin _ _ a b, h | B, .onAbort _ a b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [outerAsg, outerAsg_w2 B a h.1, outerAsg_w2 B b h.2, Bool.and_self]
  | B, .if_ _ c t e, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [outerAsg, outerAsg_w2 B c h.1.1, outerAsg_w2 B t h.1.2, outerAsg_w2 B e h.2,
      Bool.and_self]
  | B, .event _ e, h | B, .abort _ e, h => by
    simp only [exprInW2] at h; simp only [outerAsg, outerAsg_w2 B e h]
  | B, .call _ _ _ _ args, h => by
    simp only [exprInW2, Bool.and_eq_true] at h; simp only [outerAsg, outerAsgL_w2 B args h.2]
  | B, .perform _ _ _ args, h | B, .variant _ _ _ args, h => by
    simp only [exprInW2] at h; simp only [outerAsg, outerAsgL_w2 B args h]
  | B, .with_ _ _ _ _ args body, h => by
    simp only [exprInW2, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, hb⟩ := h
    simp only [outerAsg, outerAsgL, outerAsg_w2 B body hb, Bool.and_self]
  | B, .match_ _ none x pats bodies, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [outerAsg, outerAsg_w2 B x h.1.2, outerAsgArms_w2 B pats bodies h.2, Bool.and_self]
  | _, .match_ _ (some _) .., h | _, .resume .., h | _, .cancel .., h | _, .assign .., h
  | _, .borrowMut .., h | _, .project .., h | _, .fieldLit .., h | _, .queue _, h
  | _, .push .., h | _, .pop .., h | _, .dropEmpty .., h | _, .new .., h => by
    simp [exprInW2] at h
  | _, .read .., _ | _, .unit _, _ | _, .int .., _ | _, .bool .., _ | _, .str .., _ | _, .coin _, _
  | _, .borrow .., _ | _, .structLit .., _ | _, .destroy .., _ | _, .discard .., _
  | _, .forget .., _ | _, .destroyCaps .., _ => by simp [outerAsg]
theorem outerAsgL_w2 : ∀ (B : List String) (es : List Expr), exprsInW2 es = true →
    outerAsgL B es = true
  | _, [], _ => rfl
  | B, e :: es, h => by
    simp only [exprsInW2, Bool.and_eq_true] at h
    simp only [outerAsgL, outerAsg_w2 B e h.1, outerAsgL_w2 B es h.2, Bool.and_self]
theorem outerAsgArms_w2 : ∀ (B : List String) (pats : List Pat) (bodies : List Expr),
    exprsInW2 bodies = true → outerAsgArms B pats bodies = true
  | B, _ :: pats, body :: bodies, h => by
    simp only [exprsInW2, Bool.and_eq_true] at h
    simp only [outerAsgArms, outerAsg_w2 _ body h.1, outerAsgArms_w2 B pats bodies h.2,
      Bool.and_self]
  | _, [], _, _ => by simp [outerAsgArms]
  | _, _ :: _, [], _ => by simp [outerAsgArms]
end

mutual
theorem codeS1_of_w2 : ∀ e : Expr, exprInW2 e = true → codeS1 e = true
  | .let_ _ _ _ a b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [codeS1, tyW4_ann h.1.1, codeS1_of_w2 a h.1.2, codeS1_of_w2 b h.2, asgs_w2 b h.2,
      disj_nil, Bool.and_self]
  | .seq _ a b, h | .bin _ _ a b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [codeS1, codeS1_of_w2 a h.1, codeS1_of_w2 b h.2, asgs_w2 b h.2, disj_nil,
      Bool.and_self]
  | .onAbort _ a b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [codeS1, guardSide, codeS1_of_w2 a h.1, codeS1_of_w2 b h.2, asgs_w2 b h.2,
      List.all_nil, disj_nil, Check.takesPayload, takes_w2 a h.1, outerAsg_w2 [] a h.1,
      Bool.not_false, Bool.and_self, h.2, Bool.or_true]
  | .if_ _ c t e, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [codeS1, codeS1_of_w2 c h.1.1, codeS1_of_w2 t h.1.2, codeS1_of_w2 e h.2,
      asgs_w2 t h.1.2, asgs_w2 e h.2, List.append_nil, disj_nil, Bool.and_self]
  | .event _ e, h | .abort _ e, h => by
    simp only [exprInW2] at h; simp only [codeS1, codeS1_of_w2 e h]
  | .call _ _ ts _ args, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [codeS1, h.1, codesS1_of_w2 args h.2, asgsL_w2 args h.2, List.isEmpty_nil,
      Bool.and_self]
  | .perform _ _ _ args, h | .variant _ _ _ args, h => by
    simp only [exprInW2] at h
    simp only [codeS1, codesS1_of_w2 args h, asgsL_w2 args h, List.isEmpty_nil, Bool.and_self]
  | .with_ _ _ _ _ args body, h => by
    simp only [exprInW2, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, hb⟩ := h
    simp only [codeS1, codesS1, asgsL, W4.consumesL, borrowsOfL, codeS1_of_w2 body hb,
      asgs_w2 body hb, disj_nil, List.isEmpty_nil, Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [codeS1, h.1.1, codeS1_of_w2 x h.1.2, codesS1_of_w2 bodies h.2, asgsL_w2 bodies h.2,
      disj_nil, Bool.and_self]
  | .read _ q, h => by
    cases q <;> simp_all [exprInW2, codeS1]
  | .match_ _ (some _) .., h | .resume .., h | .cancel .., h | .assign .., h | .borrow .., h
  | .borrowMut .., h | .project .., h | .fieldLit .., h | .destroyCaps .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h | .new .., h => by simp [exprInW2] at h
  | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .coin _, _ | .structLit .., _
  | .destroy .., _ | .discard .., _ | .forget .., _ => rfl
theorem codesS1_of_w2 : ∀ es : List Expr, exprsInW2 es = true → codesS1 es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [exprsInW2, Bool.and_eq_true] at h
    simp only [codesS1, codeS1_of_w2 e h.1, codesS1_of_w2 es h.2, Bool.and_self]
end

mutual
theorem codeT_of_code : ∀ e : Expr, codeS1 e = true → codeT e = true
  | .let_ _ _ _ a b, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    simp only [codeT, h.1.1, codeT_of_code b h.1.2, Bool.and_self]
  | .seq _ a b, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    simp only [codeT, h.1.1, codeT_of_code b h.1.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    simp only [codeT, h.1.1.1, codeT_of_code t h.1.1.2, codeT_of_code e h.1.2, Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    simp only [codeT, h.1.1, codesT_of_codes bodies h.1.2, Bool.and_self]
  | .resume .., h | .cancel .., h => by simp [codeS1] at h
  | .match_ _ (some b) x pats bodies, h => by
    cases b with
    | true => simpa [codeT] using h
    | false =>
      cases x with
      | read lx q =>
        cases q with
        | var y => simpa [codeT] using h
        | _ => simp [codeS1] at h
      | _ => simp [codeS1] at h
  | .unit _, h | .int .., h | .bool .., h | .str .., h | .read .., h | .bin .., h
  | .structLit .., h | .destroy .., h | .destroyCaps .., h | .discard .., h | .forget .., h
  | .borrow .., h | .borrowMut .., h | .assign .., h | .call .., h | .perform .., h | .with_ .., h
  | .variant .., h | .onAbort .., h | .abort .., h | .coin _, h | .event .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h | .project .., h | .fieldLit .., h
  | .new .., h => by simpa [codeT] using h
theorem codesT_of_codes : ∀ es : List Expr, codesS1 es = true → codesT es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [codesS1, Bool.and_eq_true] at h
    simp only [codesT, codeT_of_code e h.1, codesT_of_codes es h.2, Bool.and_self]
end

mutual
theorem codeT_of_T : ∀ e : Expr, W3.exprT e = true → codeT e = true
  | .let_ _ _ _ a b, h => by
    simp only [W3.exprT, Bool.and_eq_true] at h
    simp only [codeT, tyW4_ann h.1.1, codeS1_of_w2 a h.1.2, codeT_of_T b h.2, Bool.and_self]
  | .seq _ a b, h => by
    simp only [W3.exprT, Bool.and_eq_true] at h
    simp only [codeT, codeS1_of_w2 a h.1, codeT_of_T b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [W3.exprT, Bool.and_eq_true] at h
    simp only [codeT, codeS1_of_w2 c h.1.1, codeT_of_T t h.1.2, codeT_of_T e h.2, Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [W3.exprT, Bool.and_eq_true] at h
    simp only [codeT, h.1.1, codeS1_of_w2 x h.1.2, codesT_of_T bodies h.2, Bool.and_self]
  | .resume .., h => by simpa [W3.exprT, codeT] using h
  | .cancel .., _ => rfl
  | .match_ _ (some _) .., h => by simp [W3.exprT, exprInW2] at h
  | .unit _, h | .int .., h | .bool .., h | .str .., h | .read .., h | .bin .., h
  | .structLit .., h | .destroy .., h | .destroyCaps .., h | .discard .., h | .forget .., h
  | .borrow .., h | .borrowMut .., h | .assign .., h | .call .., h | .perform .., h | .with_ .., h
  | .variant .., h | .onAbort .., h | .abort .., h | .coin _, h | .event .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h | .project .., h | .fieldLit .., h
  | .new .., h => by
    simp only [W3.exprT, codeT] at h ⊢; exact codeS1_of_w2 _ h
theorem codesT_of_T : ∀ es : List Expr, W3.exprsT es = true → codesT es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [W3.exprsT, Bool.and_eq_true] at h
    simp only [codesT, codeT_of_T e h.1, codesT_of_T es h.2, Bool.and_self]
end

/-- A W₂ expression is code the frame statements cover. -/
theorem codeT_of_w2 {e : Expr} (h : exprInW2 e = true) : codeT e = true :=
  codeT_of_code e (codeS1_of_w2 e h)

theorem codesS1_mem : ∀ {es : List Expr}, codesS1 es = true → ∀ e ∈ es, codeS1 e = true
  | [], _, _, h => nomatch h
  | e :: es, h, e', he => by
    simp only [codesS1, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact codesS1_mem h.2 e' he

theorem codesT_mem : ∀ {es : List Expr}, codesT es = true → ∀ e ∈ es, codeT e = true
  | [], _, _, h => nomatch h
  | e :: es, h, e', he => by
    simp only [codesT, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact codesT_mem h.2 e' he

/-- A `with` of S1 code (slice B): S1 arguments assigning nothing, the body assigning no name they
consume or borrow, and an S1 body assigning no name it borrows. -/
theorem codeS1_with {l : Nat} {c hn : String} {cs : List String} {args : List Expr} {body : Expr} :
    codeS1 (.with_ l c hn cs args body) = true ↔
      codesS1 args = true ∧ asgsL args = [] ∧
        disj (asgs body) (W4.consumesL args ++ borrowsOfL args) = true ∧ codeS1 body = true ∧
        disj (asgs body) (borrowsOf body) = true := by
  simp only [codeS1, Bool.and_eq_true, List.isEmpty_iff, and_assoc]

/-- A `with` of S1 code without arguments (what the `with` lemmas before slice B cover). -/
theorem codeS1_with_nil {l : Nat} {c hn : String} {cs : List String} {body : Expr} :
    codeS1 (.with_ l c hn cs [] body) = true ↔
      codeS1 body = true ∧ disj (asgs body) (borrowsOf body) = true := by
  simp [codeS1_with, codesS1, asgsL, W4.consumesL, borrowsOfL, disj]

/-- A by-borrow `match` of S1 code is S2's `match &x` or S2b's `match &mut x` of a local other than
`self`, the latter's binders used only through `*` (decisions 3510, 3522). -/
theorem codeS1_matchSome {l : Nat} {b : Bool} {x : Expr} {pats : List Pat} {bodies : List Expr}
    (h : codeS1 (.match_ l (some b) x pats bodies) = true) :
    (b = true → Check.muWhole pats bodies = false) ∧ ∃ lx y, x = .read lx (.var y) ∧ y ≠ "self" ∧
      pats.length = bodies.length ∧ codesS1 bodies = true ∧ disj (asgsL bodies) [y] = true := by
  cases x with
  | read lx q =>
    cases q with
    | var y =>
      simp only [codeS1, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.or_eq_true,
        Bool.not_eq_true'] at h
      refine ⟨fun hb => ?_, lx, y, rfl, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
      rcases h.2 with h2 | h2
      · rw [hb] at h2; cases h2
      · exact h2
    | _ => simp [codeS1] at h
  | _ => simp [codeS1] at h

/-- `*b = e` is no S1 code (decision 6535): the S2b write lemmas read its shape from here, so they
stay checked, unreached, for the day the relation carries `Ctx.writtenThrough`'s kill. -/
theorem codeS1_asgDeref {l : Nat} {q : Place} {e : Expr}
    (h : codeS1 (.assign l (.deref q) e) = true) :
    ∃ b, q = .var b ∧ b ≠ "self" ∧ codeS1 e = true := by
  simp [codeS1] at h

mutual
/-- No borrow expression: the code S1a covered. Drop-glue and `finally` bodies stay so, so do
clause bodies `clauseB` restricts (decision 3520), and so does any body with an `on_abort` (a
guard's view of a borrow of a local it does not name is dead in `check₂`). -/
def bfree : Expr → Bool
  | .borrow .. | .borrowMut .. | .match_ _ (some _) .. => false
  -- S6 R5's activation and `alloc_ref`, S6 R6's tracked arenas and pools: outside the fragment
  | .activate .. | .allocRef .. | .tracked .. | .pool .. | .genNew .. | .genGet .. | .genSet ..
  | .genFree .. | .genLive .. => false
  | .assign _ _ e | .event _ e | .abort _ e | .resume _ _ e | .project _ e _ | .new _ _ e => bfree e
  | .let_ _ _ _ a b | .seq _ a b | .bin _ _ a b | .onAbort _ a b => bfree a && bfree b
  | .if_ _ c t e => bfree c && bfree t && bfree e
  | .call _ _ _ _ args | .perform _ _ _ args | .variant _ _ _ args | .fieldLit _ _ _ args =>
    bfreeL args
  | .with_ _ _ _ _ args body => bfreeL args && bfree body
  | .match_ _ none x _ bodies => bfree x && bfreeL bodies
  | _ => true
def bfreeL : List Expr → Bool
  | [] => true
  | e :: es => bfree e && bfreeL es
end

mutual
/-- Some `x on_abort { g }` in the expression (S1b: such code borrows nothing). -/
def hasGuard : Expr → Bool
  | .onAbort .. => true
  | .assign _ _ e | .event _ e | .abort _ e | .resume _ _ e | .project _ e _ | .new _ _ e => hasGuard e
  | .let_ _ _ _ a b | .seq _ a b | .bin _ _ a b => hasGuard a || hasGuard b
  | .if_ _ c t e => hasGuard c || hasGuard t || hasGuard e
  | .call _ _ _ _ args | .perform _ _ _ args | .variant _ _ _ args | .fieldLit _ _ _ args =>
    hasGuardL args
  | .with_ _ _ _ _ args body => hasGuardL args || hasGuard body
  | .match_ _ _ x _ bodies => hasGuard x || hasGuardL bodies
  | _ => false
def hasGuardL : List Expr → Bool
  | [] => false
  | e :: es => hasGuard e || hasGuardL es
end

mutual
/-- Some `abort(v)` in the expression. -/
def hasAbort : Expr → Bool
  | .abort .. => true
  | .assign _ _ e | .event _ e | .resume _ _ e | .project _ e _ | .new _ _ e => hasAbort e
  | .let_ _ _ _ a b | .seq _ a b | .bin _ _ a b | .onAbort _ a b => hasAbort a || hasAbort b
  | .if_ _ c t e => hasAbort c || hasAbort t || hasAbort e
  | .call _ _ _ _ args | .perform _ _ _ args | .variant _ _ _ args | .fieldLit _ _ _ args =>
    hasAbortL args
  | .with_ _ _ _ _ args body => hasAbortL args || hasAbort body
  | .match_ _ _ x _ bodies => hasAbort x || hasAbortL bodies
  | _ => false
def hasAbortL : List Expr → Bool
  | [] => false
  | e :: es => hasAbort e || hasAbortL es
end

theorem hasAbortL_mem : ∀ {es : List Expr} {e : Expr}, e ∈ es → hasAbort e = true →
    hasAbortL es = true
  | [], _, h, _ => nomatch h
  | b :: bs, e, h, hg => by
    simp only [hasAbortL, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl hg
    · exact .inr (hasAbortL_mem h hg)

/-- A non-suspending clause's body may borrow (`&x`, `match &x`; decision 3520) unless it holds an
`on_abort` (slice G) or is a `raise` clause's (its borrow parameters start masked `.stale`, and its
value reaches the `with`: in the muted probe of `clauseWithTy` a value that borrows a local of the
error type is `.ref .err`, which weir's `concrete` filter, top-level only, lets through as the
answer). A `fallible` clause's `abort` operand may borrow: weir's `abort_ty` skips a type
mentioning the error type (decision 3750), and `handedValue` reports a local it reaches whatever
its ownership (hole 3650). -/
def clauseB (cl : Clause) : Bool :=
  bfree cl.body || !(hasGuard cl.body || cl.kind == .raise)

/-- A clause `clauseB` restricts borrows nothing. -/
theorem clauseB_bfree {cl : Clause} (h : clauseB cl = true)
    (hr : hasGuard cl.body = true ∨ cl.kind = .raise) :
    bfree cl.body = true := by
  unfold clauseB at h
  cases hb : bfree cl.body
  · rw [hb] at h
    rcases hr with hr | hr
    · rw [hr] at h; simp at h
    · rw [hr] at h
      generalize hasGuard cl.body = g at h
      cases g <;> exact absurd h (by decide)
  · rfl

mutual
theorem takesPayload_go_of_bfree : ∀ e : Expr, bfree e = true → Check.takesPayload.go e = false
  | .let_ _ _ _ a b, h | .seq _ a b, h | .bin _ _ a b, h | .onAbort _ a b, h => by
    simp only [bfree, Bool.and_eq_true] at h
    simp only [Check.takesPayload.go, takesPayload_go_of_bfree a h.1, takesPayload_go_of_bfree b h.2,
      Bool.or_self]
  | .if_ _ c t e, h => by
    simp only [bfree, Bool.and_eq_true] at h
    simp only [Check.takesPayload.go, takesPayload_go_of_bfree c h.1.1,
      takesPayload_go_of_bfree t h.1.2, takesPayload_go_of_bfree e h.2, Bool.or_self]
  | .assign _ _ e, h | .abort _ e, h | .event _ e, h | .resume _ _ e, h | .project _ e _, h
  | .new _ _ e, h => by
    simp only [bfree] at h; simp only [Check.takesPayload.go, takesPayload_go_of_bfree e h]
  | .call _ _ _ _ as, h | .perform _ _ _ as, h | .variant _ _ _ as, h | .fieldLit _ _ _ as, h => by
    simp only [bfree] at h; simp only [Check.takesPayload.go, takesPayload_goList_of_bfreeL as h]
  | .with_ _ _ _ _ as b, h => by
    simp only [bfree, Bool.and_eq_true] at h
    simp only [Check.takesPayload.go, takesPayload_goList_of_bfreeL as h.1,
      takesPayload_go_of_bfree b h.2, Bool.or_self]
  | .match_ _ none x _ bs, h => by
    simp only [bfree, Bool.and_eq_true] at h
    simp only [Check.takesPayload.go, Option.isSome_none, takesPayload_go_of_bfree x h.1,
      takesPayload_goList_of_bfreeL bs h.2, Bool.or_self]
  | .match_ _ (some _) .., h | .activate .., h | .allocRef .., h | .borrow .., h
  | .borrowMut .., h | .tracked .., h | .pool .., h | .genNew .., h | .genGet .., h | .genSet .., h
  | .genFree .., h | .genLive .., h => by simp [bfree] at h
  | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .read .., _ | .structLit .., _
  | .destroy .., _ | .destroyCaps .., _ | .discard .., _ | .forget .., _ | .cancel .., _
  | .coin _, _ | .queue _, _ | .push .., _ | .pop .., _ | .dropEmpty .., _ | .arena .., _ => by
    simp [Check.takesPayload.go]
theorem takesPayload_goList_of_bfreeL : ∀ es : List Expr, bfreeL es = true →
    Check.takesPayload.goList es = false
  | [], _ => rfl
  | e :: es, h => by
    simp only [bfreeL, Bool.and_eq_true] at h
    simp only [Check.takesPayload.goList, takesPayload_go_of_bfree e h.1,
      takesPayload_goList_of_bfreeL es h.2, Bool.or_self]
end

/-- Code that borrows nothing takes no payload borrow (G2 (a)). -/
theorem takesPayload_of_bfree : ∀ {e : Expr}, bfree e = true → Check.takesPayload e = false :=
  fun h => takesPayload_go_of_bfree _ h

/-- An operand list takes a payload borrow where one operand does. -/
theorem takesPayload_goList : ∀ es : List Expr,
    Check.takesPayload.goList es = es.any Check.takesPayload
  | [] => rfl
  | e :: es => by
    simp only [Check.takesPayload.goList, List.any_cons, takesPayload_goList es, Check.takesPayload]

mutual
/-- W₂ code borrows nothing. -/
theorem bfree_w2 : ∀ e : Expr, exprInW2 e = true → bfree e = true
  | .let_ _ _ _ a b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [bfree, bfree_w2 a h.1.2, bfree_w2 b h.2, Bool.and_self]
  | .seq _ a b, h | .bin _ _ a b, h | .onAbort _ a b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [bfree, bfree_w2 a h.1, bfree_w2 b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [bfree, bfree_w2 c h.1.1, bfree_w2 t h.1.2, bfree_w2 e h.2, Bool.and_self]
  | .event _ e, h | .abort _ e, h => by
    simp only [exprInW2] at h; simp only [bfree, bfree_w2 e h]
  | .call _ _ _ _ args, h => by
    simp only [exprInW2, Bool.and_eq_true] at h; simp only [bfree, bfreeL_w2 args h.2]
  | .perform _ _ _ args, h | .variant _ _ _ args, h => by
    simp only [exprInW2] at h; simp only [bfree, bfreeL_w2 args h]
  | .with_ _ _ _ _ args body, h => by
    simp only [exprInW2, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, hb⟩ := h
    simp only [bfree, bfreeL, bfree_w2 body hb, Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [bfree, bfree_w2 x h.1.2, bfreeL_w2 bodies h.2, Bool.and_self]
  | .match_ _ (some _) .., h | .resume .., h | .cancel .., h | .assign .., h | .borrow .., h
  | .borrowMut .., h | .project .., h | .fieldLit .., h | .destroyCaps .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h | .new .., h => by simp [exprInW2] at h
  | .read .., _ | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .coin _, _
  | .structLit .., _ | .destroy .., _ | .discard .., _ | .forget .., _ => by simp [bfree]
theorem bfreeL_w2 : ∀ es : List Expr, exprsInW2 es = true → bfreeL es = true
  | [], _ => by simp [bfreeL]
  | e :: es, h => by
    simp only [exprsInW2, Bool.and_eq_true] at h
    simp only [bfreeL, bfree_w2 e h.1, bfreeL_w2 es h.2, Bool.and_self]
end

mutual
/-- A W₃ tail borrows nothing. -/
theorem bfree_T : ∀ e : Expr, W3.exprT e = true → bfree e = true
  | .let_ _ _ _ a b, h => by
    simp only [W3.exprT, Bool.and_eq_true] at h
    simp only [bfree, bfree_w2 a h.1.2, bfree_T b h.2, Bool.and_self]
  | .seq _ a b, h => by
    simp only [W3.exprT, Bool.and_eq_true] at h
    simp only [bfree, bfree_w2 a h.1, bfree_T b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [W3.exprT, Bool.and_eq_true] at h
    simp only [bfree, bfree_w2 c h.1.1, bfree_T t h.1.2, bfree_T e h.2, Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [W3.exprT, Bool.and_eq_true] at h
    simp only [bfree, bfree_w2 x h.1.2, bfreeL_T bodies h.2, Bool.and_self]
  | .resume _ _ v, h => by
    simp only [W3.exprT] at h; simp only [bfree, bfree_w2 v h]
  | .cancel .., _ => by simp [bfree]
  | .match_ _ (some _) .., h => by simp [W3.exprT, exprInW2] at h
  | .unit _, h | .int .., h | .bool .., h | .str .., h | .read .., h | .bin .., h
  | .structLit .., h | .destroy .., h | .destroyCaps .., h | .discard .., h | .forget .., h
  | .borrow .., h | .borrowMut .., h | .assign .., h | .call .., h | .perform .., h | .with_ .., h
  | .variant .., h | .onAbort .., h | .abort .., h | .coin _, h | .event .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h | .project .., h | .fieldLit .., h
  | .new .., h => by
    simp only [W3.exprT] at h; exact bfree_w2 _ h
theorem bfreeL_T : ∀ es : List Expr, W3.exprsT es = true → bfreeL es = true
  | [], _ => by simp [bfreeL]
  | e :: es, h => by
    simp only [W3.exprsT, Bool.and_eq_true] at h
    simp only [bfreeL, bfree_T e h.1, bfreeL_T es h.2, Bool.and_self]
end

/-- What `check₂`'s read `*…*q` gives (decision 3400): the context unchanged, no abort point, the
type stored behind the borrows and what that value borrows. -/
theorem chk_deref {p : Program} {C : Cert} {Γ : Ctx} {l : Nat} {q : Place} {o : Out}
    (h : chk p C Γ (.read l (.deref q)) = some o) :
    ∃ u os, derefPlace p Γ q = some (.ref u, os) ∧ (copyTy p u || isRefTy u) = true ∧
      o = ⟨u, Γ, [], tyOs u (Γ.reach os)⟩ := by
  simp only [chk] at h
  split at h
  · rename_i u os hd
    split at h
    · cases h; exact ⟨u, os, hd, by assumption, rfl⟩
    · contradiction
  · contradiction

/-! ## S3: a suspending clause's tail (decision 3521)

A `linear`/`once` clause's body is `tailS` of its `cont` binder: `W3.tailInW3` whose non-tail parts
may also be deref reads `*…*x` (`let y = *x; resume k(y)`), and whose `match &*o` through a borrow
local has arms `armS`: deref reads ending in `resume k(v)` (`v` a literal or a read of a name the
arm's pattern does not bind: no payload borrow is handed out) or `cancel k`. -/

/-- A deref read `*…*x` alone. -/
def derefRead : Expr → Bool
  | .read _ (.deref q) => derefVar q
  | _ => false

/-- A non-tail part of an S3 tail: W₂ code or a deref read. -/
def tailNT (e : Expr) : Bool := exprInW2 e || derefRead e

/-- A `resume` value in an arm of `match &*o` binding `bs`: a literal, or a read of a name not in
`bs`. -/
def valS (bs : List String) : Expr → Bool
  | .read _ (.var y) => !bs.contains y
  | .unit _ | .int .. | .bool .. => true
  | _ => false

/-- A dropped part of an arm of `match &*o`: a deref read, or `()` (the statement separator weir's
export inserts before a `resume`). -/
def armNT : Expr → Bool
  | .unit _ => true
  | e => derefRead e

/-- An arm of `match &*o` in tail position whose pattern binds `bs`: deref reads (bound by `let` or
dropped) ending in `resume k(v)` or `cancel k`. -/
def armS (k : String) (bs : List String) : Expr → Bool
  | .resume _ k' v => k' == k && valS bs v
  | .cancel _ k' => k' == k
  | .let_ _ x ann a b => x != k && ann.all tyW2 && derefRead a && armS k bs b
  | .seq _ a b => armNT a && armS k bs b
  | _ => false

/-- The arms of a `match &*o` in tail position, each `armS` of its pattern's binders. -/
def armsS (k : String) : List Pat → List Expr → Bool
  | pat :: pats, b :: bodies => armS k (pat.binders.map (·.1)) b && armsS k pats bodies
  | _, _ => true

mutual
/-- A suspending clause's body, a tail of its `cont` binder `k` (S3). -/
def tailS (k : String) : Expr → Bool
  | .resume _ k' v => k' == k && exprInW2 v
  | .cancel _ k' => k' == k
  | .let_ _ x ann a b => x != k && ann.all tyW2 && tailNT a && tailS k b
  | .seq _ a b => tailNT a && tailS k b
  | .if_ _ c t e => exprInW2 c && tailS k t && tailS k e
  | .match_ _ none x pats bodies =>
    pats.length == bodies.length && exprInW2 x &&
      pats.all (fun pat => !pat.binders.any (·.1 == k)) && tailsS k bodies
  | .match_ _ (some false) (.read _ (.deref (.var o))) pats bodies =>
    o != "self" && pats.length == bodies.length &&
      pats.all (fun pat => !pat.binders.any (·.1 == k)) && armsS k pats bodies
  | e => tailNT e
def tailsS (k : String) : List Expr → Bool
  | [] => true
  | e :: es => tailS k e && tailsS k es
end

mutual
/-- `W3.contUse` through `match &*o` arms too (S3): `k` occurs free in a tail only as what
`resume`/`cancel` take. -/
def contUseS (k : String) : Expr → Bool
  | .resume _ _ v => !(fv v).contains k
  | .cancel .. => true
  | .let_ _ _ _ a b => !(fv a).contains k && contUseS k b
  | .seq _ a b => !(fv a).contains k && contUseS k b
  | .if_ _ c t e => !(fv c).contains k && contUseS k t && contUseS k e
  | .match_ _ _ x _ bodies => !(fv x).contains k && contUsesS k bodies
  | e => !(fv e).contains k
def contUsesS (k : String) : List Expr → Bool
  | [] => true
  | e :: es => contUseS k e && contUsesS k es
end

/-- `W3.ContSyn` over `contUseS` (S3): the side condition the W₄ refinement reads. -/
def ContSynS (p : Program) : Prop :=
  ∀ h ∈ p.handlers, ∀ cl ∈ h.clauses, ∀ k, cl.cont = some k → kindS cl.kind = true →
    contUseS k cl.body = true

theorem derefRead_inv {e : Expr} (h : derefRead e = true) :
    ∃ l q, e = .read l (.deref q) ∧ derefVar q = true := by
  cases e with
  | read l q => cases q with
    | deref q => exact ⟨l, q, rfl, h⟩
    | _ => simp [derefRead] at h
  | _ => simp [derefRead] at h

theorem tailNT_codeS1 {e : Expr} (h : tailNT e = true) : codeS1 e = true := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact codeS1_of_w2 e h
  · obtain ⟨l, q, rfl, hq⟩ := derefRead_inv h; exact hq

theorem tailNT_asgs {e : Expr} (h : tailNT e = true) : asgs e = [] := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact asgs_w2 e h
  · obtain ⟨l, q, rfl, -⟩ := derefRead_inv h; rfl

theorem tailNT_bfree {e : Expr} (h : tailNT e = true) : bfree e = true := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact bfree_w2 e h
  · obtain ⟨l, q, rfl, -⟩ := derefRead_inv h; rfl

theorem tailNT_cancels {e : Expr} (h : tailNT e = true) : cancels e = false := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact cancels_of_inW2 e h
  · obtain ⟨l, q, rfl, -⟩ := derefRead_inv h; rfl

theorem tailNT_of_w2 {e : Expr} (h : exprInW2 e = true) : tailNT e = true := by
  simp [tailNT, h]

theorem armNT_tailNT {e : Expr} (h : armNT e = true) : tailNT e = true := by
  cases e with
  | unit _ => simp [tailNT, exprInW2]
  | _ => simp_all [armNT, tailNT]

theorem armS_codeT (k : String) (bs : List String) : ∀ e : Expr, armS k bs e = true → codeT e = true
  | .resume _ _ v, h => by
    simp only [armS, Bool.and_eq_true] at h
    have hv := h.2
    simp only [codeT]
    cases v with
    | read l q => cases q <;> simp_all [valS, exprInW2]
    | _ => simp_all [valS, exprInW2]
  | .cancel .., _ => rfl
  | .let_ _ _ ann a b, h => by
    simp only [armS, Bool.and_eq_true] at h
    simp only [codeT, tyW4_ann h.1.1.2, tailNT_codeS1 (e := a) (by simp [tailNT, h.1.2]),
      armS_codeT k bs b h.2, Bool.and_self]
  | .seq _ a b, h => by
    simp only [armS, Bool.and_eq_true] at h
    simp only [codeT, tailNT_codeS1 (armNT_tailNT h.1), armS_codeT k bs b h.2, Bool.and_self]
  | .unit _, h | .int .., h | .bool .., h | .str .., h | .read .., h | .bin .., h
  | .structLit .., h | .destroy .., h | .destroyCaps .., h | .discard .., h | .forget .., h
  | .borrow .., h | .borrowMut .., h | .assign .., h | .call .., h | .perform .., h | .with_ .., h
  | .variant .., h | .onAbort .., h | .abort .., h | .coin _, h | .event .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h | .project .., h | .fieldLit .., h
  | .new .., h | .if_ .., h | .match_ .., h => by simp [armS] at h

theorem armsS_codesT (k : String) : ∀ (pats : List Pat) (bodies : List Expr),
    pats.length = bodies.length → armsS k pats bodies = true → codesT bodies = true
  | [], [], _, _ => rfl
  | pat :: pats, b :: bodies, hl, h => by
    simp only [armsS, Bool.and_eq_true] at h
    simp only [codesT, armS_codeT k _ b h.1,
      armsS_codesT k pats bodies (by simpa using hl) h.2, Bool.and_self]
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

mutual
theorem codeT_of_tailS (k : String) : ∀ e : Expr, tailS k e = true → codeT e = true
  | .resume _ _ v, h => by
    simp only [tailS, Bool.and_eq_true] at h; simp only [codeT, h.2]
  | .cancel .., _ => rfl
  | .let_ _ _ _ a b, h => by
    simp only [tailS, Bool.and_eq_true] at h
    simp only [codeT, tyW4_ann h.1.1.2, tailNT_codeS1 h.1.2, codeT_of_tailS k b h.2, Bool.and_self]
  | .seq _ a b, h => by
    simp only [tailS, Bool.and_eq_true] at h
    simp only [codeT, tailNT_codeS1 h.1, codeT_of_tailS k b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [tailS, Bool.and_eq_true] at h
    simp only [codeT, codeS1_of_w2 c h.1.1, codeT_of_tailS k t h.1.2, codeT_of_tailS k e h.2,
      Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [tailS, Bool.and_eq_true] at h
    simp only [codeT, h.1.1.1, codeS1_of_w2 x h.1.1.2, codesT_of_tailsS k bodies h.2, Bool.and_self]
  | .match_ l (some b) x pats bodies, h => by
    cases b with
    | true => simp [tailS, tailNT, exprInW2, derefRead] at h
    | false =>
      cases x with
      | read lx q =>
        cases q with
        | deref q =>
          cases q with
          | var o =>
            simp only [tailS, Bool.and_eq_true, beq_iff_eq] at h
            simp only [codeT, h.1.1.1, h.1.1.2, armsS_codesT k pats bodies h.1.1.2 h.2,
              Bool.and_self, beq_self_eq_true]
          | _ => simp [tailS, tailNT, exprInW2, derefRead] at h
        | _ => simp [tailS, tailNT, exprInW2, derefRead] at h
      | _ => simp [tailS, tailNT, exprInW2, derefRead] at h
  | .unit _, h | .int .., h | .bool .., h | .str .., h | .read .., h | .bin .., h
  | .structLit .., h | .destroy .., h | .destroyCaps .., h | .discard .., h | .forget .., h
  | .borrow .., h | .borrowMut .., h | .assign .., h | .call .., h | .perform .., h | .with_ .., h
  | .variant .., h | .onAbort .., h | .abort .., h | .coin _, h | .event .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h | .project .., h | .fieldLit .., h
  | .new .., h => by
    simp only [tailS] at h; simpa [codeT] using tailNT_codeS1 h
theorem codesT_of_tailsS (k : String) : ∀ es : List Expr, tailsS k es = true → codesT es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [tailsS, Bool.and_eq_true] at h
    simp only [codesT, codeT_of_tailS k e h.1, codesT_of_tailsS k es h.2, Bool.and_self]
end

mutual
/-- A W₃ tail is an S3 tail. -/
theorem tailS_of_tail3 (k : String) : ∀ e : Expr, W3.tailInW3 k e = true → tailS k e = true
  | .resume .., h | .cancel .., h => by simpa [W3.tailInW3, tailS] using h
  | .let_ _ _ _ a b, h => by
    simp only [W3.tailInW3, Bool.and_eq_true] at h
    simp only [tailS, h.1.1.1, h.1.1.2, tailNT_of_w2 h.1.2, tailS_of_tail3 k b h.2, Bool.and_self]
  | .seq _ a b, h => by
    simp only [W3.tailInW3, Bool.and_eq_true] at h
    simp only [tailS, tailNT_of_w2 h.1, tailS_of_tail3 k b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [W3.tailInW3, Bool.and_eq_true] at h
    simp only [tailS, h.1.1, tailS_of_tail3 k t h.1.2, tailS_of_tail3 k e h.2, Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [W3.tailInW3, Bool.and_eq_true] at h
    simp only [tailS, h.1.1.1, h.1.1.2, h.1.2, tailsS_of_tail3 k bodies h.2, Bool.and_self]
  | .match_ _ (some _) .., h => by simp [W3.tailInW3, exprInW2] at h
  | .unit _, h | .int .., h | .bool .., h | .str .., h | .read .., h | .bin .., h
  | .structLit .., h | .destroy .., h | .destroyCaps .., h | .discard .., h | .forget .., h
  | .borrow .., h | .borrowMut .., h | .assign .., h | .call .., h | .perform .., h | .with_ .., h
  | .variant .., h | .onAbort .., h | .abort .., h | .coin _, h | .event .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h | .project .., h | .fieldLit .., h
  | .new .., h => by
    simp only [W3.tailInW3] at h; simp only [tailS]; exact tailNT_of_w2 h
theorem tailsS_of_tail3 (k : String) : ∀ es : List Expr, W3.tailsInW3 k es = true →
    tailsS k es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [W3.tailsInW3, Bool.and_eq_true] at h
    simp only [tailsS, tailS_of_tail3 k e h.1, tailsS_of_tail3 k es h.2, Bool.and_self]
end

mutual
/-- On a W₃ tail, `contUseS` is `W3.contUse`. -/
theorem contUseS_of_w3 (k : String) : ∀ e : Expr, W3.tailInW3 k e = true → W3.contUse k e = true →
    contUseS k e = true
  | .resume .., _, h => by simpa [W3.contUse, contUseS] using h
  | .cancel .., _, _ => rfl
  | .let_ _ _ _ a b, ht, h => by
    simp only [W3.tailInW3, Bool.and_eq_true] at ht
    simp only [W3.contUse, Bool.and_eq_true] at h
    simp only [contUseS, h.1, contUseS_of_w3 k b ht.2 h.2, Bool.and_self]
  | .seq _ a b, ht, h => by
    simp only [W3.tailInW3, Bool.and_eq_true] at ht
    simp only [W3.contUse, Bool.and_eq_true] at h
    simp only [contUseS, h.1, contUseS_of_w3 k b ht.2 h.2, Bool.and_self]
  | .if_ _ c t e, ht, h => by
    simp only [W3.tailInW3, Bool.and_eq_true] at ht
    simp only [W3.contUse, Bool.and_eq_true] at h
    simp only [contUseS, h.1.1, contUseS_of_w3 k t ht.1.2 h.1.2, contUseS_of_w3 k e ht.2 h.2,
      Bool.and_self]
  | .match_ _ none x pats bodies, ht, h => by
    simp only [W3.tailInW3, Bool.and_eq_true] at ht
    simp only [W3.contUse, Bool.and_eq_true] at h
    simp only [contUseS, h.1, contUsesS_of_w3 k bodies ht.2 h.2, Bool.and_self]
  | .match_ _ (some _) .., ht, _ => by simp [W3.tailInW3, exprInW2] at ht
  | .unit _, _, h | .int .., _, h | .bool .., _, h | .str .., _, h | .read .., _, h | .bin .., _, h
  | .structLit .., _, h | .destroy .., _, h | .destroyCaps .., _, h | .discard .., _, h
  | .forget .., _, h | .borrow .., _, h | .borrowMut .., _, h | .assign .., _, h | .call .., _, h
  | .perform .., _, h | .with_ .., _, h | .variant .., _, h | .onAbort .., _, h | .abort .., _, h
  | .coin _, _, h | .event .., _, h | .queue _, _, h | .push .., _, h | .pop .., _, h
  | .dropEmpty .., _, h | .project .., _, h | .fieldLit .., _, h | .new .., _, h => by
    simpa [W3.contUse, contUseS] using h
theorem contUsesS_of_w3 (k : String) : ∀ es : List Expr, W3.tailsInW3 k es = true →
    W3.contUses k es = true → contUsesS k es = true
  | [], _, _ => rfl
  | e :: es, ht, h => by
    simp only [W3.tailsInW3, Bool.and_eq_true] at ht
    simp only [W3.contUses, Bool.and_eq_true] at h
    simp only [contUsesS, contUseS_of_w3 k e ht.1 h.1, contUsesS_of_w3 k es ht.2 h.2, Bool.and_self]
end

/-- A by-borrow `match` of frame code is S2's `match &x` (S1 code) or S3's `match &*o`. -/
theorem codeT_matchSome {l : Nat} {b : Bool} {x : Expr} {pats : List Pat} {bodies : List Expr}
    (h : codeT (.match_ l (some b) x pats bodies) = true) :
    codeS1 (.match_ l (some b) x pats bodies) = true ∨
      (b = false ∧ ∃ lx o, x = .read lx (.deref (.var o)) ∧ o ≠ "self" ∧
        pats.length = bodies.length ∧ codesT bodies = true) := by
  cases b with
  | true => exact .inl (by simpa [codeT] using h)
  | false =>
    cases x with
    | read lx q =>
      cases q with
      | deref q =>
        cases q with
        | var o =>
          simp only [codeT, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
          exact .inr ⟨rfl, lx, o, rfl, h.1.1, h.1.2, h.2⟩
        | _ => exact .inl (by simpa [codeT] using h)
      | _ => exact .inl (by simpa [codeT] using h)
    | _ => exact .inl (by simpa [codeT] using h)

/-! ### `W4.ContSyn` on S3 tails: a `match &*o` binds no name `k` (`tailS`), so `W4.contUse`'s
free-variable disjunct gives `contUseS` -/

theorem contUseS_of_armS_fv (k : String) (bs : List String) : ∀ e : Expr, armS k bs e = true →
    (fv e).contains k = false → contUseS k e = true
  | .resume _ _ v, _, h => by simp_all [fv, contUseS]
  | .cancel .., _, _ => rfl
  | .let_ _ x _ a b, ht, h => by
    simp only [armS, Bool.and_eq_true, bne_iff_ne, ne_eq] at ht
    have h' : k ∉ fv a ∧ (k ∈ fv b → k = x) := by simpa [fv] using h
    have hb : (fv b).contains k = false := by
      simpa using fun hk => ht.1.1.1 (h'.2 hk).symm
    simp only [contUseS, contUseS_of_armS_fv k bs b ht.2 hb, Bool.and_true]
    simpa using h'.1
  | .seq _ a b, ht, h => by
    simp only [armS, Bool.and_eq_true] at ht
    have h' : k ∉ fv a ∧ k ∉ fv b := by simpa [fv] using h
    simp only [contUseS, contUseS_of_armS_fv k bs b ht.2 (by simpa using h'.2), Bool.and_true]
    simpa using h'.1
  | .unit _, ht, _ | .int .., ht, _ | .bool .., ht, _ | .str .., ht, _ | .read .., ht, _
  | .bin .., ht, _ | .structLit .., ht, _ | .destroy .., ht, _ | .destroyCaps .., ht, _
  | .discard .., ht, _ | .forget .., ht, _ | .borrow .., ht, _ | .borrowMut .., ht, _
  | .assign .., ht, _ | .call .., ht, _ | .perform .., ht, _ | .with_ .., ht, _
  | .variant .., ht, _ | .onAbort .., ht, _ | .abort .., ht, _ | .coin _, ht, _ | .event .., ht, _
  | .queue _, ht, _ | .push .., ht, _ | .pop .., ht, _ | .dropEmpty .., ht, _ | .project .., ht, _
  | .fieldLit .., ht, _ | .new .., ht, _ | .if_ .., ht, _ | .match_ .., ht, _ => by simp [armS] at ht

theorem contUsesS_of_armsS_fv (k : String) : ∀ (pats : List Pat) (bodies : List Expr),
    pats.length = bodies.length → armsS k pats bodies = true →
    pats.all (fun pat => !pat.binders.any (·.1 == k)) = true →
    (armsFv pats bodies).contains k = false → contUsesS k bodies = true
  | [], [], _, _, _, _ => rfl
  | pat :: pats, b :: bodies, hl, ha, hp, hf => by
    simp only [armsS, Bool.and_eq_true] at ha
    simp only [List.all_cons, Bool.and_eq_true] at hp
    simp only [armsFv, List.contains_append, Bool.or_eq_false_iff] at hf
    have hb : (fv b).contains k = false := by
      have h1 := hf.1
      have h2 := hp.1
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, beq_iff_eq] at h2
      simp at h1 h2 ⊢
      intro hk
      obtain ⟨-, x, hx⟩ := h1 hk
      exact h2 _ _ hx rfl
    simp only [contUsesS, contUseS_of_armS_fv k _ b ha.1 hb,
      contUsesS_of_armsS_fv k pats bodies (by simpa using hl) ha.2 hp.2 hf.2, Bool.and_self]
  | [], _ :: _, hl, _, _, _ | _ :: _, [], hl, _, _, _ => by simp at hl

theorem contUseS_of_armS_w4 (k : String) (bs : List String) : ∀ e : Expr, armS k bs e = true →
    W4.contUse k e = true → contUseS k e = true
  | .resume .., _, h => by simpa [W4.contUse, contUseS] using h
  | .cancel .., _, _ => rfl
  | .let_ _ _ _ a b, ht, h => by
    simp only [armS, Bool.and_eq_true] at ht
    simp only [W4.contUse, Bool.and_eq_true] at h
    simp only [contUseS, h.1, contUseS_of_armS_w4 k bs b ht.2 h.2, Bool.and_self]
  | .seq _ a b, ht, h => by
    simp only [armS, Bool.and_eq_true] at ht
    simp only [W4.contUse, Bool.and_eq_true] at h
    simp only [contUseS, h.1, contUseS_of_armS_w4 k bs b ht.2 h.2, Bool.and_self]
  | .unit _, ht, _ | .int .., ht, _ | .bool .., ht, _ | .str .., ht, _ | .read .., ht, _
  | .bin .., ht, _ | .structLit .., ht, _ | .destroy .., ht, _ | .destroyCaps .., ht, _
  | .discard .., ht, _ | .forget .., ht, _ | .borrow .., ht, _ | .borrowMut .., ht, _
  | .assign .., ht, _ | .call .., ht, _ | .perform .., ht, _ | .with_ .., ht, _
  | .variant .., ht, _ | .onAbort .., ht, _ | .abort .., ht, _ | .coin _, ht, _ | .event .., ht, _
  | .queue _, ht, _ | .push .., ht, _ | .pop .., ht, _ | .dropEmpty .., ht, _ | .project .., ht, _
  | .fieldLit .., ht, _ | .new .., ht, _ | .if_ .., ht, _ | .match_ .., ht, _ => by simp [armS] at ht

theorem contUsesS_of_armsS_w4 (k : String) : ∀ (pats : List Pat) (bodies : List Expr),
    pats.length = bodies.length → armsS k pats bodies = true → W4.contUses k bodies = true →
    contUsesS k bodies = true
  | [], [], _, _, _ => rfl
  | pat :: pats, b :: bodies, hl, ha, h => by
    simp only [armsS, Bool.and_eq_true] at ha
    simp only [W4.contUses, Bool.and_eq_true] at h
    simp only [contUsesS, contUseS_of_armS_w4 k _ b ha.1 h.1,
      contUsesS_of_armsS_w4 k pats bodies (by simpa using hl) ha.2 h.2, Bool.and_self]
  | [], _ :: _, hl, _, _ | _ :: _, [], hl, _, _ => by simp at hl

mutual
/-- On an S3 tail, `contUseS` is `W4.contUse`: a `match &*o` binds no name `k`. -/
theorem contUseS_of_w4 (k : String) : ∀ e : Expr, tailS k e = true → W4.contUse k e = true →
    contUseS k e = true
  | .resume .., _, h => by simpa [W4.contUse, contUseS] using h
  | .cancel .., _, _ => rfl
  | .let_ _ _ _ a b, ht, h => by
    simp only [tailS, Bool.and_eq_true] at ht
    simp only [W4.contUse, Bool.and_eq_true] at h
    simp only [contUseS, h.1, contUseS_of_w4 k b ht.2 h.2, Bool.and_self]
  | .seq _ a b, ht, h => by
    simp only [tailS, Bool.and_eq_true] at ht
    simp only [W4.contUse, Bool.and_eq_true] at h
    simp only [contUseS, h.1, contUseS_of_w4 k b ht.2 h.2, Bool.and_self]
  | .if_ _ c t e, ht, h => by
    simp only [tailS, Bool.and_eq_true] at ht
    simp only [W4.contUse, Bool.and_eq_true] at h
    simp only [contUseS, h.1.1, contUseS_of_w4 k t ht.1.2 h.1.2, contUseS_of_w4 k e ht.2 h.2,
      Bool.and_self]
  | .match_ _ none x pats bodies, ht, h => by
    simp only [tailS, Bool.and_eq_true] at ht
    simp only [W4.contUse, Bool.and_eq_true] at h
    simp only [contUseS, h.1, contUsesS_of_w4 k bodies ht.2 h.2, Bool.and_self]
  | .match_ l (some b) x pats bodies, ht, h => by
    cases b with
    | true => simp [tailS, tailNT, exprInW2, derefRead] at ht
    | false =>
      cases x with
      | read lx q =>
        cases q with
        | deref q =>
          cases q with
          | var o =>
            simp only [tailS, Bool.and_eq_true, beq_iff_eq] at ht
            simp only [W4.contUse, Bool.or_eq_true, Bool.and_eq_true] at h
            rcases h with h | ⟨hx, hb⟩
            · have h' : (fv (.read lx (.deref (.var o)))).contains k = false ∧
                  (armsFv pats bodies).contains k = false := by
                simpa [fv] using h
              simp only [contUseS, h'.1, contUsesS_of_armsS_fv k pats bodies ht.1.1.2 ht.2 ht.1.2 h'.2,
                Bool.not_false, Bool.and_self]
            · simp only [contUseS, hx, contUsesS_of_armsS_w4 k pats bodies ht.1.1.2 ht.2 hb,
                Bool.and_self]
          | _ => simp [tailS, tailNT, exprInW2, derefRead] at ht
        | _ => simp [tailS, tailNT, exprInW2, derefRead] at ht
      | _ => simp [tailS, tailNT, exprInW2, derefRead] at ht
  | .unit _, _, h | .int .., _, h | .bool .., _, h | .str .., _, h | .read .., _, h | .bin .., _, h
  | .structLit .., _, h | .destroy .., _, h | .destroyCaps .., _, h | .discard .., _, h
  | .forget .., _, h | .borrow .., _, h | .borrowMut .., _, h | .assign .., _, h | .call .., _, h
  | .perform .., _, h | .with_ .., _, h | .variant .., _, h | .onAbort .., _, h | .abort .., _, h
  | .coin _, _, h | .event .., _, h | .queue _, _, h | .push .., _, h | .pop .., _, h
  | .dropEmpty .., _, h | .project .., _, h | .fieldLit .., _, h | .new .., _, h => by
    simpa [W4.contUse, contUseS] using h
theorem contUsesS_of_w4 (k : String) : ∀ es : List Expr, tailsS k es = true →
    W4.contUses k es = true → contUsesS k es = true
  | [], _, _ => rfl
  | e :: es, ht, h => by
    simp only [tailsS, Bool.and_eq_true] at ht
    simp only [W4.contUses, Bool.and_eq_true] at h
    simp only [contUsesS, contUseS_of_w4 k e ht.1 h.1, contUsesS_of_w4 k es ht.2 h.2, Bool.and_self]
end

end KW.Refine
