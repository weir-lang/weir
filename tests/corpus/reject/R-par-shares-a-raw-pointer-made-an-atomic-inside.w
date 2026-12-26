// corpus.md §5.K.208 R-par-shares-a-raw-pointer-made-an-atomic-inside ❌ R-Par: a branch wraps the pointer in an atomic of its own, and what the branches share is the pointer itself, which no type vouches for
// Found by breaking the self-hosted check: with a mutant of `Kinds::walk` (kind.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Par @9
//~ UNCHECKED outcome
effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc[heap], fr: Free[heap]] for E shared cross {
    tail run() {
        let n = alloc_raw<Int>[al](1);
        par[th] i in 0..2 { if i == 0 {} else { let src = atomic(n); } };
        unsafe { free_raw[fr](n, 1) };
        0
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { with c = C[th, al, fr] { c.run() } }
