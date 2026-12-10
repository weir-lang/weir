// corpus.md §5.K.196 R-mut-gate-generic-fn-field-borrows ❌ R-Loan, R-Spawn: outside a generic handler's clause, a value of a type naming a type parameter is compared by node, and a borrow reaches all of its referent's regions: `Some<&mut I>(&mut m.inner)` beside `&m.f` is R-Loan, `&mut m.inner` beside `&mut m.f` handed to a callee writing both parameters' storage is R-Spawn (decision 4062 confines the narrowing to clauses; a precision limit this case pins)
// (kills `src/check/loans.rs:828:44: replace && with || in Checker<'_>::handed_place` and `src/check/expr.rs:2819:43: replace && with || in Checker<'p>::reached_regions`, as of c44e5395, under which the narrowing applied in any function and the program was accepted)
//~ ERROR R-Loan @9
//~ ERROR R-Spawn @12
struct Map<I, F>: destruct { inner: I, f: F }
fn both<I, F>(o: Option<&mut I>, f: &F) -> Unit { () }
fn peek<I, F>(h: fn(&mut I, &mut F) -> Unit, a: &mut I, f: &mut F) -> Unit { h(a, f) }
fn g<I: owned, F: owned>(m: &mut Map<I, F>) -> Unit {
    both<I, F>(Some<&mut I>(&mut m.inner), &m.f)
}
fn k<I: owned, F: owned>(m: &mut Map<I, F>) -> Unit {
    peek<I, F>(|a: &mut I, q: &mut F| -> Unit { () }, &mut m.inner, &mut m.f)
}
fn main() -> Int {
    let m = Map<Int, Int> { inner: 1, f: 2 };
    g<Int, Int>(&mut m);
    k<Int, Int>(&mut m);
    destroy m;
    0
}
