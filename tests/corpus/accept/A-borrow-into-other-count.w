// corpus.md §5.K.90 A-borrow-into-other-count ✅ A-borrow-into-other-pointee's neighbour: `p: &mut &W<Rc[_] Int>` cannot borrow `q: &W<Arc[_] Int>` (decision 775)
// (kills in `may_same`: `src/check/index.rs:642:9: delete match arm (Ty::Rc(c, _, s), Ty::Rc(d, _, t))`, `642:54: replace && with ||`, `642:49: replace == with !=`) An `Rc` and an `Arc` are different types, so `f` cannot store `q` through `p`, and `y` may end while `p` lives. Value 1.
//~ OUTCOME value 1
struct W<T>: forget copy { n: Int }
fn f(p: &mut &W<Rc[_] Int>, q: &W<Arc[_] Int>) -> Unit { () }
fn main[al: Alloc, fr: Free]() -> Int {
    let x = rc[al](1);
    let wx = W<Rc[_] Int> { n: 1 };
    let p = &wx;
    {
        let y = arc[al](2);
        let wy = W<Arc[_] Int> { n: 2 };
        f(&mut p, &wy);
        destroy y;
    };
    let v = p.n;
    destroy x;
    v
}
