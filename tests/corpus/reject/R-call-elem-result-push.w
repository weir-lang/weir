// corpus.md §5.T R-call-elem-result-push ❌ R-Loan: a call's result `&mut Int` into the list's elements stays tied to them, so a push through the list while it is live ends it
// The result's type can point among the elements of a `Buf<Int>` the argument holds, so the call keeps its tie to the list (R-ShapeStable clauses 7 and 10, decision 9860), and the push that may move the elements ends the loan the result holds.
//~ ERROR R-Loan @16
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_mut as buf_mut};
struct List: destruct { xs: Buf<Int> }
fn first(l: &mut List) -> &mut Int {
    if 0usize < l.xs.len { buf_mut<Int>(&mut l.xs, 0usize) } else { loop { () } }
}
fn main[a: Alloc, f: Free]() -> Int {
    let l = List { xs: buf_with_capacity<Int>[a](1usize) };
    buf_push<Int>[a](&mut l.xs, 1);
    let r = first(&mut l);
    *r = 3;
    buf_push<Int>[a](&mut l.xs, 2);
    let n = *r;
    destroy[f] l;
    n
}
