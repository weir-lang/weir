// corpus.md §5.W.16 A-const-borrow-strands ✅ W-Const clause 7: every thread's `&C` reads one static, which no thread owns, of an `affine` type too, and no two of them race (decision 16000)
// Four branches each borrow `AFF`, a `const` of an `affine` struct, whose first borrow makes the interpreter's cell, and `TABLE`; each adds what it read to an atomic. Value: 4 · (3 + 2) = 20.
// --- shared setup ---
struct Aff: forget copy affine { n: Int }
effect Go { tail op go() -> Int; }
handler Par[th: Threads] for Go shared cross { tail go() {
    let sum = atomic(0);
    par[th] i in 0..4 {
        let a = &AFF;
        let t = array_ref(&TABLE, 1usize);
        fetch_add(&sum, (*a).n +% *t, Relaxed);
    };
    atomic_load(&sum, SeqCst)
} }
// --- case ---
//~ OUTCOME value 20
const AFF: Aff = Aff { n: 3 };
const TABLE: Array[2] Int = [1, 2];
fn main[th: Threads]() -> Int { with g = Par[th]() { g.go() } }
