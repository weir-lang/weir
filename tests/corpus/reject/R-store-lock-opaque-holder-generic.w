// corpus.md §5.K R-store-lock-opaque-holder-generic ❌ R-Store: A generic callee stores a borrow of its own local into the mutex an op of its `Lk<T>` capability hands out of its `&T` parameter: in `gp` the mutex lies inside an opaque `T` (decision 14888's trait-method route); only `Positions::holds_lock`'s "a type parameter's value may hold one" makes `t`'s referent a holder there.
// A design-review repro of kernel T′ (round r15433, spikes/r15433-reviews/DesignReview/p/h01_generic_own_local_into_opaque_holder.w), accepted at 9510db296; closed by holder positions (R-Store clauses 14, 15).
//~ ERROR R-Store @12
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
struct P: destruct { k: Int }
effect Lk<S> { tail op lm(s: &S) -> &Mutex[Option<&P>] row {}; }
handler Lm for Lk<Mutex[Option<&P>]> shared { tail lm(s: &Mutex[Option<&P>]) { s } }
fn put[Lock: Lock](m: &Mutex[Option<&P>], v: &P) -> Unit {
    Lock.with_lock(m, |o: &mut Option<&P>| -> Unit { *o = Some<&P>(v); })
}
fn gp<T>[Lock: Lock, k: Lk<T>](t: &T) -> Unit { let y = P { k: 5 }; put[Lock](k.lm(t), &y) }
fn main[Lock: Lock]() -> Int {
    with h = Lm {
        let m = mutex<Option<&P>>(None<&P>());
        gp<Mutex[Option<&P>]>[Lock, h](&m);
        let _y = 9;
        Lock.with_lock(&m, |o: &mut Option<&P>| -> Int {
            match *o {
                Some(p) => p.k,
                None => 0,
            }
        })
    }
}
