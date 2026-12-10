// corpus.md §5.V A-shared-lock-before-resume ✅ R-Envelope, R-SharedState
// Systems.md §5.6's portable `Memo(cache: Mutex[Int])`: its `linear` `get` clause acquires and releases the lock via `l.with_lock` before `resume k(v)`, so no lock is held across the suspension and its token is portable (R-SharedState, R-LockEnvelope).
//~ OUTCOME value 15
//~ TRACE hit, hit
effect Lookup { linear op get(key: Int) -> Int; }
handler Memo[l: Lock](cache: Mutex[Int]) for Lookup shared {
    linear get(key: Int) cont k {
        let v = l.with_lock(&self.cache, |c: &mut Int| -> Int {
            *c = *c +% key;
            event("hit");
            *c
        });
        resume k(v)
    }
}
fn main[l: Lock]() -> Int {
    with m = Memo[l](mutex(0)) {
        let a = m.get(5);
        let b = m.get(5);
        a +% b
    }
}
