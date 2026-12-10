// corpus.md §5.L.4 R-closure-capture-later-borrow ❌ R-Loan, W-ClosureBorrow
// The closure copies the capture `e` into the capture `z`; `link(&mut e)` then makes `e` borrow itself before `f()` runs, so `z` holds a borrow of `e` after `e`'s block ends. A closure reads its captures by reference where it runs: their origins at its creation were a snapshot, so a value read out of a capture whose type may hold a borrow may borrow anything when stored into another capture (decision 346; found by the mutation fuzzer, `WEIR_MUT_SEED=20182`, `match-flip > stmt-move > stmt-spawn@Nursery.spawn` on R-escape-callee-self-borrow, a deferred child doing the same). Borrow-liveness monitor.
//~ ERROR R-Loan @9
//~ ERROR W-ClosureBorrow @14
//~ UNCHECKED violation borrow-liveness
enum L: forget copy { Nil, Cons(&H) }
struct H: forget copy { l: L, v: Int }
struct W: forget copy { h: H }
fn link(q: &mut W) -> Unit { let r = &q.h; q.h.l = Cons(r) }
fn main() -> Int {
    let z = W { h: H { l: Nil, v: 0 } };
    {
        let e = W { h: H { l: Nil, v: 7 } };
        let f = || -> Unit { z = e; };
        link(&mut e);
        f();
        ()
    };
    match &mut z.h.l { Cons(p) => (**p).v, Nil => 0 }
}
