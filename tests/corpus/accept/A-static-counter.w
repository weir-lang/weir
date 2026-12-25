// corpus.md §5.V A-static-counter ✅ W-Static: a `static`'s name called is its address, a `Ptr[foreign] T`, taken by safe code and reached in `unsafe`; its storage starts as zeros and is one for every call and thread
// `hits` is an `Atomic[u64]` two branches of a `par` count in; `last` is a struct of numbers, written by one call and read by the next. Nothing destroys either (W-Static clause 2).
//~ OUTCOME value 243
//~ EVERY value 243
struct Seen: forget { at: Int, of: Array[3] u32, done: Bool }
static hits: Atomic[u64];
static last: Seen;
effect E { tail op run() -> Int; }
fn hit() -> Unit {
    let n = unsafe { ptr_ref(hits()) };
    let was = fetch_add(n, 1u64, SeqCst);
}
fn note(at: Int) -> Unit { let l = unsafe { ptr_mut(last()) }; (*l).at = (*l).at +% at }
handler C[th: Threads] for E shared cross {
    tail run() {
        par[th] i in 0..2 { hit() };
        hit();
        let n = unsafe { ptr_ref(hits()) };
        wrap<u64, Int>(atomic_load(n, SeqCst))
    }
}
fn main[th: Threads]() -> Int {
    note(40);
    note(200);
    let l = unsafe { ptr_ref(last()) };
    let n = with c = C[th] { c.run() };
    if (*l).done { 0 } else { n +% (*l).at }
}
