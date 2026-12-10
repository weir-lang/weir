// corpus.md §5.K.196 R-mut-gate-borrow-of-borrow-local ❌ R-Loan: `&r`, `r = &mut p.a` a plain function's local, handed beside `&mut p.b` is compared by node, `r` reaching `p`: only in a generic handler's clause does a borrow of a whole local holding a type-parameter value lend what that value lends (decision 4062; a precision limit this case pins)
// (kills `src/check/loans.rs:862:21: replace || with && in Checker<'_>::content_place`, as of c44e5395, under which `&r` lent `p.a` apart from `p.b` and the program was accepted)
//~ ERROR R-Loan @9
struct P: destruct { a: Int, b: Int }
fn both(o: &&mut Int, f: &mut Int) -> Unit { () }
fn main() -> Int {
    let p = P { a: 1, b: 2 };
    let r = &mut p.a;
    both(&r, &mut p.b);
    destroy p;
    0
}
