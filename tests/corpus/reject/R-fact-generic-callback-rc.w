// corpus.md §5.W.1 R-fact-generic-callback-rc ❌ R-OverflowFact, R-Spawn: a field of shape-holding storage borrowed through an `Rc` dies where a callback is handed a value of a type parameter
// `q = &**h` borrows a shape-holding `S` through an `Rc`, a non-unique path (R-ShapeStable clause 1): the rule does not ask whether the payload is writable, so `f(x)` forgets `q.n` and `sub_proved(q.n, i)` is R-OverflowFact (decision 830). An `Rc` payload has no writer yet (the cell slice), so no run violates it.
//~ ERROR R-OverflowFact @13
//~ ERROR R-Spawn @18
struct S: forget {
    e: Option<usize>,
    n: usize,
}
fn walk<T>(h: &Rc[_] S, x: &T, f: fn(&T) -> Unit, i: usize) -> usize {
    let q = &**h;
    if i < q.n {
        f(x);
        sub_proved(q.n, i)
    } else { 0usize }
}
fn main[Alloc: Alloc, Free: Free]() -> usize {
    let r = rc[Alloc](S { e: None<usize>(), n: 4usize });
    let __t1 = walk<Rc[_] S>(&r, &r, |g: &Rc[_] S| -> Unit {}, 2usize);
    destroy r;
    __t1
}
