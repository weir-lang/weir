// corpus.md §5.K.90 R-borrow-into-same-rc ❌ R-Escape: as A-borrow-into-other-count with both `W<Rc[_] Int>`: `f` stores `q` through `&mut p` (decision 775)
// (kills `src/check/index.rs:642:49: replace == with !=` in `may_same`) Unchecked, `p` reads `wy` after its block (borrow-liveness).
//~ ERROR R-Escape @14
//~ UNCHECKED violation borrow-liveness
struct W<T>: forget copy { n: Int }
fn f(p: &mut &W<Rc[_] Int>, q: &W<Rc[_] Int>) -> Unit { *p = q }
fn main[al: Alloc, fr: Free]() -> Int {
    let x = rc[al](1);
    let wx = W<Rc[_] Int> { n: 1 };
    let p = &wx;
    {
        let y = rc[al](2);
        let wy = W<Rc[_] Int> { n: 2 };
        f(&mut p, &wy);
        destroy y;
    };
    let v = p.n;
    destroy x;
    v
}
