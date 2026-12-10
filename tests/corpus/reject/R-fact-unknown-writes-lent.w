// corpus.md §5.W.1 R-fact-unknown-writes-lent ❌ R-OverflowFact: A-fact-unknown-writes-unique handing a value that holds an `&mut` lent from the fact's own borrow
// `W { w: &mut q.n }` lends `q.n` (R-OverflowFact clause 10), the one route besides a loan beside `q` (R-Loan) by which code whose writes are unknown reaches unique shape-holding storage, so `q.n` is forgotten though `S` holds a shape (clause 8; decision 2140). Unchecked, `bump` writes `0` and `sub_proved(q.n, i)` overflows.
//~ ERROR R-OverflowFact @9
//~ UNCHECKED violation fact
struct S: forget { e: Option<usize>, n: usize }
struct W: forget { w: &mut usize }
fn bump(x: W) -> Unit { *x.w = 0usize; }
fn walk(q: &mut S, i: usize) -> usize {
    if i < q.n { bump(W { w: &mut q.n }); sub_proved(q.n, i) } else { 0usize }
}
fn main() -> usize {
    let s = S { e: None<usize>(), n: 4usize };
    walk(&mut s, 2usize)
}
