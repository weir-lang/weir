// corpus.md §5.S.2 A-loan-guard-join-path-prefix ✅ R-Loan: a guard's borrow `&*q`, checked at two abort points where `q` lends `p.x.a` and `p.x.b`, lends their common prefix `x` and an unknown step, so a write to `p.y` beside it ends nothing it holds
// A loan's path joins over every check of its site (decision 1311): the guard runs at the `throw("a")` with `q = &mut p.x.a` and at the `throw("b")` with `q = &mut p.x.b`, so `&*q` lends `x.?` (`join_into` keeps the common known prefix), apart from `y` (decision 3990: with the prefix test's `==` turned `!=`, the join kept no prefix, the loan lent `*p` at an unknown step, `p.y = 5` ended it and the read `*r` was R-Loan @17). `k = 0` throws "b" with `r` at `p.x.b`, 2.
//~ OUTCOME unwind "b"
//~ TRACE two
struct I: forget { a: Int, b: Int }
struct P: forget { x: I, y: Int }
fn f[t: Throw](p: &mut P, k: Int) -> Int {
    let q = &mut p.x.a;
    let n = {
        if k < 0 { t.throw("a") } else { () };
        q = &mut p.x.b;
        if k < 1 { t.throw("b") } else { () };
        k
    } on_abort {
        let r = &*q;
        p.y = 5;
        event(if *r == 2 { "two" } else { "other" })
    };
    n
}
fn main[t: Throw]() -> Int {
    let p = P { x: I { a: 1, b: 2 }, y: 3 };
    f[t](&mut p, 0)
}
