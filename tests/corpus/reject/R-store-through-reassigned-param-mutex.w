// corpus.md §5.K.67 R-store-through-reassigned-param-mutex ❌ R-Store: R-store-through-reassigned-param through an `&Mutex` parameter's payload, stored by `with_lock`, then `m = m2`
// Decision 3663 (hole, found by review during the R-Escape simplification attempt, decision 3660). The payload is `*m`'s storage, the caller's mutex. Borrow-liveness monitor.
//~ ERROR R-Store @7
//~ UNCHECKED violation borrow-liveness
fn g[l: Lock](m: &Mutex[&Int], m2: &Mutex[&Int]) -> Int {
    let x = 5;
    l.with_lock(m, |s: &mut &Int| -> Int { *s = &x; 0 });
    m = m2;
    0
}
fn main[l: Lock]() -> Int {
    let z = 1;
    let m = mutex(&z);
    let m2 = mutex(&z);
    g[l](&m, &m2);
    l.with_lock(&m, |s: &mut &Int| -> Int { **s })
}
