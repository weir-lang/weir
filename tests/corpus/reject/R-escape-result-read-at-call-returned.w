// corpus.md §5.D.1 R-escape-result-read-at-call-returned ❌ R-Escape: the callee returns its argument's borrow into the arena inside a heap `Buf<&P>` beside an `&mut` holder: the result holds a borrow, so it carries the arguments' reach and leaves the arena's block refused (decision 9320)
// The neighbour of A-escape-result-read-at-call that must stay refused: the result's element borrows `t` in arena `a`, read after both end (object-liveness monitor). The heap holder `kept` gains nothing of `a` (R-Escape clause 5, decision 9530: its R-Escape lines at the call and its destroy are gone).
//~ ERROR R-Escape @21
//~ UNCHECKED violation object-liveness
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::pop as buf_pop};
struct P: forget { n: Int }
fn show<r: region>[al: Alloc](x: &Box[r] P, all: &mut Buf<Int>[_]) -> Buf<&P>[_] {
    buf_push<Int>[al](all, x.n);
    let v = buf_new<&P>[al]();
    buf_push<&P>[al](&mut v, &**x);
    v
}
fn main[al: Alloc, fr: Free]() -> Int {
    let kept = buf_new<Int>[al]();
    let c = {
        let a = arena[al]();
        let t = with a { new[a.alloc] P { n: 3 } };
        let s = show[al](&t, &mut kept);
        destroy t;
        destroy a;
        s
    };
    let n = match buf_pop<&P>(&mut c) { Some(p) => p.n, None => 0 };
    destroy[fr] c;
    destroy[fr] kept;
    n
}
