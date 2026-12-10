// corpus.md §5.K.196 R-mut-gate-clause-borrow-of-borrow-local ❌ R-Loan: R-mut-gate-borrow-of-borrow-local in a non-generic handler's clause: `&r`, `r = &mut __self.a` of type `&mut Int`, handed beside `&mut __self.b`, is compared by node, `r` reaching `*self`: only a local holding a type-parameter value lends what that value lends (decision 4062; a precision limit this case pins)
// (kills `src/check/loans.rs:861:44: replace && with || in Checker<'_>::content_place` and `src/check/loans.rs:862:47: replace || with && in Checker<'_>::content_place`, as of 84896eb4, under which `&r` lent `__self.a` apart from `__self.b` and the program was accepted)
//~ ERROR R-Loan @10
effect G<Self_> { tail op go(__self: &mut Self_) -> Int; }
struct P: destruct { a: Int, b: Int }
fn both(o: &&mut Int, f: &mut Int) -> Unit { () }
handler Hp for G<P> {
    tail go(__self: &mut P) {
        let r = &mut __self.a;
        both(&r, &mut __self.b);
        1
    }
}
canon G<P> = Hp;
fn main() -> Int {
    let p = P { a: 1, b: 2 };
    let n = with h = canon G<P> { h.go(&mut p) };
    destroy p;
    n
}
