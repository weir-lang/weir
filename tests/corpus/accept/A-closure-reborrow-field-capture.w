// corpus.md §5.K.48 A-closure-reborrow-field-capture ✅ R-Loan: a closure reborrowing a captured `&mut (*p).x` and writing `(*p).y` through the captured `p` keeps the loans' paths apart (value 7)
// (kills `src/check/calls.rs:984:21: delete field via from struct loans::Loan expression in Checker<'p>::check_closure`) a captured loan's `via` (the loans it refines) is mapped into the closure with its base: `&mut *q` refines `q`'s loan of `a.x`, not the whole of `a`, so writing `(*p).y` ends nothing it holds.
//~ OUTCOME value 7
struct P: forget copy { x: Int, y: Int }
fn main() -> Int {
    let a = P { x: 1, y: 2 };
    let p = &mut a;
    let q = &mut (*p).x;
    let f = || -> Int { let r = &mut *q; (*p).y = 4; *r = 3; 0 };
    f();
    a.x +% a.y
}
