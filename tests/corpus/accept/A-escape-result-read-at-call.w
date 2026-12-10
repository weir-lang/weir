// corpus.md §5.D.1 A-escape-result-read-at-call ✅ R-Escape clause 1: a heap `Buf<Int>` a call returns beside an `&mut` heap holder holds nothing of the arena its other argument borrows into, so it leaves the arena's block (decision 9320; value 4)
// The call hands `all` the arena's owner (R-Store clause 10: `Buf<Int>` owns region storage and does not name `a`), but the result carries what the arguments reach at the call, before that store lands; it gains the owners only where it may hide them, by holding a borrow. The surface probe `arena-result.weir` of the 2026-11-21 agent benchmark, refused before (`c` holds a borrow of `scratch`).
//~ OUTCOME value 4
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::pop as buf_pop};
struct P: forget { n: Int }
fn show<r: region>[al: Alloc](x: &Box[r] P, all: &mut Buf<Int>[_]) -> Buf<Int>[_] {
    buf_push<Int>[al](all, x.n);
    let v = buf_new<Int>[al]();
    buf_push<Int>[al](&mut v, x.n +% 1);
    v
}
fn main[al: Alloc, fr: Free]() -> Int {
    let c = {
        let a = arena[al]();
        let t = with a { new[a.alloc] P { n: 3 } };
        let all = buf_new<Int>[al]();
        let s = show[al](&t, &mut all);
        destroy[fr] all;
        destroy t;
        destroy a;
        s
    };
    let n = match buf_pop<Int>(&mut c) { Some(k) => k, None => 0 };
    destroy[fr] c;
    n
}
