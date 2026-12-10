// corpus.md §5.V A-atomic-into-inner ✅ R-AtomicOrd: `atomic_into_inner(a)` consumes an owned cell and gives the value it holds after the operations on it, on a `u16`, a `Bool` (with its type argument) and an `Int` cell (decision 3897)
// `fetch_add` takes the `u16` cell from 7 to 12 and returns 7; the `Bool` cell is stored `true`; the `Int` cell keeps 40. `12 * 100 + 7 + 1000 + 40 = 2247`, natively too (a plain load of each cell's word).
//~ OUTCOME value 2247
//~ EVERY value 2247
fn main() -> Int {
    let a = atomic(7u16);
    let old = fetch_add(&a, 5u16, SeqCst);
    let b = atomic(false);
    atomic_store(&b, true, Release);
    let c = atomic(40);
    let x = atomic_into_inner(a);
    let y = atomic_into_inner<Bool>(b);
    let z = atomic_into_inner(c);
    from<u16, Int>(x) *% 100 +% from<u16, Int>(old) +% (if y { 1000 } else { 0 }) +% z
}
