// corpus.md §5.W.1 R-fact-generic-callback-mutex ❌ R-OverflowFact, R-NoReentry: a field of a `Mutex` payload holding no shape dies where a callback is handed a value of a type parameter
// `p` borrows a `Mutex` payload `S`, which holds no shape, so `f(x)` forgets `p.n` and `sub_proved(p.n, i)` is R-OverflowFact (decision 830). The handed `&m` could reach the payload only by locking `m` again, which R-NoReentry rejects at the caller; run unchecked, that lock deadlocks.
//~ ERROR R-OverflowFact @11
//~ ERROR R-NoReentry @16
struct S: forget {
    n: usize,
}
fn walk<T>(p: &S, x: &T, f: fn(&T) -> Unit, i: usize) -> usize {
    if i < p.n {
        f(x);
        sub_proved(p.n, i)
    } else { 0usize }
}
fn main[Lock: Lock]() -> usize {
    let m = mutex<S>(S { n: 4usize });
    Lock.with_lock(&m, |p: &mut S| -> usize {
        walk<Mutex[S]>(&*p, &m, |w: &Mutex[S]| -> Unit {
            Lock.with_lock(w, |z: &mut S| -> Unit {
                z.n = 0usize;
            });
        }, 2usize)
    })
}
