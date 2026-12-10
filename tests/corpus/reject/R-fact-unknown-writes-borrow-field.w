// corpus.md §5.W.1 R-fact-unknown-writes-borrow-field ❌ R-OverflowFact: A-fact-unknown-writes-unique with the fact's field read through a borrow field of the unique shape-holding storage: a write behind a `Ref` forgets `q.b.n`
// `q = &s` points to storage holding a shape (`e: Option<usize>`) that no handle reaches, but `q.b.n` reads through `s.b: &V`, a borrow of the `Ref`'s allocation, not through owned struct fields alone (`owned_below`), so `h.n = 0usize` behind the handle forgets it (R-OverflowFact clause 8; decision 3990: with `owned_below` answering `true`, or its field lookup's `==` turned `!=` so that `b` resolved to the owned field `c: C` and `n` to `C.m`, the fact survived and the program was accepted). Unchecked, `h.n = 0usize` writes the `V` that `s.b` points to and `sub_proved(q.b.n, i)` overflows.
//~ ERROR R-OverflowFact @15
//~ UNCHECKED violation fact
struct V: forget { n: usize }
struct C: forget { m: usize, k: usize }
struct S: forget { c: C, b: &V, e: Option<usize> }
fn main[al: Alloc]() -> usize {
    let a = arena[al]();
    with a {
        let h = alloc_ref(a, V { n: 4usize });
        let s = S { c: C { m: 1usize, k: 2usize }, b: &*h, e: None<usize>() };
        let q = &s;
        let i = 2usize;
        if i < q.b.n { h.n = 0usize; sub_proved(q.b.n, i) } else { 0usize }
    }
}
