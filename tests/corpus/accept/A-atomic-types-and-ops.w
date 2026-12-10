// corpus.md §5.V A-atomic-types-and-ops ✅ R-AtomicOrd
// `Atomic[T]` over `Int`, fixed-width `u8` and `Bool` with `atomic_load`, `atomic_store`, `atomic_swap`, `fetch_add`, `fetch_sub` (wrapping on `u8`) and `compare_exchange` across all five orderings (`Relaxed`, `Acquire`, `Release`, `AcqRel`, `SeqCst`).
//~ OUTCOME value 15
fn main() -> Int {
    let ai = atomic(10);
    let old = atomic_swap(&ai, 3, AcqRel);
    let prev = fetch_sub(&ai, 1, Relaxed);
    let ab = atomic(false);
    let b0 = match compare_exchange(&ab, false, true, AcqRel, Acquire) {
        Ok(v) => v,
        Err(v) => v,
    };
    let au = atomic<u8>(255);
    let u0 = fetch_add(&au, 3, SeqCst);
    let u1 = fetch_sub(&au, 1, SeqCst);
    let u2 = atomic_load(&au, Acquire);
    if b0 {
        0
    } else if atomic_load(&ab, SeqCst) {
        if u0 == 255u8 {
            if u1 == 2u8 {
                if u2 == 1u8 { old +% prev +% atomic_load(&ai, SeqCst) } else { 0 }
            } else {
                0
            }
        } else {
            0
        }
    } else {
        0
    }
}
