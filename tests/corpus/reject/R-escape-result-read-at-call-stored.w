// corpus.md §5.D.1 R-escape-result-read-at-call-stored ❌ R-Escape: the callee stores its argument's borrow into the arena into the `&mut` holder `kept`, which outlives the arena: reading the result at the call leaves the holder's store judged (decision 9320)
// The neighbour of A-escape-result-read-at-call that must stay refused: `show` pushes `&**x` into `*all`, so `kept` borrows `t` in arena `a` and is read after both end (object-liveness monitor).
//~ ERROR R-Escape @20
//~ ERROR R-Escape @25
//~ ERROR R-Escape @27
//~ UNCHECKED violation object-liveness
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::pop as buf_pop};
struct P: forget { n: Int }
fn show<r: region>[al: Alloc](x: &Box[r] P, all: &mut Buf<&P>[_]) -> Buf<Int>[_] {
    buf_push<&P>[al](all, &**x);
    let v = buf_new<Int>[al]();
    buf_push<Int>[al](&mut v, x.n +% 1);
    v
}
fn main[al: Alloc, fr: Free]() -> Int {
    let kept = buf_new<&P>[al]();
    let c = {
        let a = arena[al]();
        let t = with a { new[a.alloc] P { n: 3 } };
        let s = show[al](&t, &mut kept);
        destroy t;
        destroy a;
        s
    };
    let n = match buf_pop<&P>(&mut kept) { Some(p) => p.n, None => 0 };
    destroy[fr] c;
    destroy[fr] kept;
    n
}
