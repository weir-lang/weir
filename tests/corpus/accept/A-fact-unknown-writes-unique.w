// corpus.md §5.W.1 A-fact-unknown-writes-unique ✅ R-OverflowFact: a field of unique shape-holding storage keeps its fact across code whose writes are unknown
// `q: &S` points to storage holding a shape (`e: Option<usize>`) that no handle reaches (R-ShapeStable clauses 1 and 8), so a call handed a value holding an `&mut` of other storage, a call handed a `Ref`, a write behind that `Ref` and a `destroy` running glue each write all storage a handle may reach, which `q.n` is not, and `i < q.n` proves every `sub_proved(q.n, i)` (R-OverflowFact clause 8; decision 2140: before it each of the four sites forgot every field read through a borrow, R-OverflowFact @12, @14, @16, @18). 4 − 2.
//~ OUTCOME value 2
struct S: forget { e: Option<usize>, n: usize }
struct W: forget { w: &mut usize }
struct D: destruct { k: usize } drop { () }
fn bump(x: W) -> Unit { *x.w = 7usize; }
fn zero<r: region>(h: Ref[r] S) -> Unit { h.n = 0usize; }
fn walk<r: region>(q: &S, t: &mut usize, h: Ref[r] S, d: D, i: usize) -> usize {
    if i < q.n {
        bump(W { w: t });
        let x = sub_proved(q.n, i);
        zero(h);
        let y = sub_proved(q.n, i);
        h.n = 1usize;
        let z = sub_proved(q.n, i);
        destroy[] d;
        sub_proved(q.n, i)
    } else { destroy[] d; 0usize }
}
fn main[al: Alloc]() -> usize {
    let a = arena[al]();
    with a {
        let s = S { e: None<usize>(), n: 4usize };
        let t = 0usize;
        let h = alloc_ref(a, S { e: None<usize>(), n: 9usize });
        walk(&s, &mut t, h, D { k: 1usize }, 2usize)
    }
}
