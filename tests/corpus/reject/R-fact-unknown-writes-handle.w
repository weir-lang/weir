// corpus.md §5.W.1 R-fact-unknown-writes-handle ❌ R-OverflowFact: A-fact-unknown-writes-unique with the fact's borrow taken through the `Ref` the unknown write goes through
// `q = &*h` borrows a shape-holding `S` through a handle, a non-unique path (R-ShapeStable clause 1), so a call handed a copy of `h` (`handed`) and a write behind it (`assigned`) each forget `q.n` (R-OverflowFact clause 8; decision 2140). Unchecked, `zero` writes `0` through its copy and `sub_proved(q.n, i)` overflows.
//~ ERROR R-OverflowFact @10
//~ ERROR R-OverflowFact @14
//~ UNCHECKED violation fact
struct S: forget { e: Option<usize>, n: usize }
fn zero<r: region>(h: Ref[r] S) -> Unit { h.n = 0usize; }
fn handed<r: region>(h: Ref[r] S, i: usize) -> usize {
    let q = &*h;
    if i < q.n { zero(h); sub_proved(q.n, i) } else { 0usize }
}
fn assigned<r: region>(h: Ref[r] S, i: usize) -> usize {
    let q = &*h;
    if i < q.n { h.n = 0usize; sub_proved(q.n, i) } else { 0usize }
}
fn main[al: Alloc]() -> usize {
    let a = arena[al]();
    with a {
        let h = alloc_ref(a, S { e: None<usize>(), n: 4usize });
        let k = alloc_ref(a, S { e: None<usize>(), n: 4usize });
        let x = handed(h, 2usize);
        let y = assigned(k, 2usize);
        x
    }
}
