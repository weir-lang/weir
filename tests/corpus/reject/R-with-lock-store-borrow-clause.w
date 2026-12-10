// corpus.md §5.W.13 R-with-lock-store-borrow-clause ❌ R-Escape: a clause stores its `keep` borrow parameter into the payload behind its `&Mutex` parameter, and the perform site's block-local borrow outlives its block there
// An op parameter `&Mutex[&Int]` is written through (`writes_through`), so the perform crosses its `keep` argument into `m` (decision 658).
//~ ERROR R-Escape @10
//~ UNCHECKED violation borrow-liveness
effect Put { tail op put(m: &Mutex[&Int], x: keep &Int) -> Unit; }
handler H[l: Lock] for Put { tail put(m: &Mutex[&Int], x: &Int) { l.with_lock(m, |c: &mut &Int| -> Unit { *c = x }) } }
fn main[l: Lock]() -> Int {
    let a = 1; let m = mutex(&a);
    with h = H[l] {
        { let y = 2; h.put(&m, &y) };
        let v = l.with_lock(&m, |c: &mut &Int| -> Int { **c });
        destroy m;
        v
    }
}
