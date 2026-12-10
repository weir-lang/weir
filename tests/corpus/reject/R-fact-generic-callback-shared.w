// corpus.md §5.W.1 R-fact-generic-callback-shared ❌ R-OverflowFact, R-Spawn: a field of shape-holding storage borrowed through a `Ref` dies where a callback is handed a value of a type parameter
// `q = &**h` borrows a shape-holding `S` through a `Ref`, a non-unique path (R-ShapeStable clause 1): another handle to it among the `T` values may write `q.n`, so `f(x)` forgets it and `sub_proved(q.n, i)` is R-OverflowFact (decision 830). The call is R-Spawn too, as in R-fact-generic-callback-ref. Run unchecked, the callback writes `0` through its copy of the `Ref` and the subtraction overflows.
//~ ERROR R-OverflowFact @14
//~ ERROR R-Spawn @21
//~ UNCHECKED violation fact
struct S: forget {
    e: Option<usize>,
    n: usize,
}
fn walk<T>(h: &Ref[_] S, x: &T, f: fn(&T) -> Unit, i: usize) -> usize {
    let q = &**h;
    if i < q.n {
        f(x);
        sub_proved(q.n, i)
    } else { 0usize }
}
fn main[Alloc: Alloc]() -> usize {
    let a = arena[Alloc]();
    with a {
        let r = alloc_ref(a, S { e: None<usize>(), n: 4usize });
        walk<Ref[a] S>(&r, &r, |g: &Ref[a] S| -> Unit {
            (**g).n = 0usize;
        }, 2usize)
    }
}
