// corpus.md §5.K.149 R-for-empty-range-reborrow-destroyed ❌ R-Escape: a counted `for` re-points `r` at `y`, but runs no iteration for `n = 0`, so `r` still borrows `b` where `b` is destroyed
// The loop ended on its back edge's origins, where `r` held only `y`'s loan (decision 1480); unchecked, `*r` reads `b.x` after its destructor ran.
//~ ERROR R-Escape @12
//~ UNCHECKED violation object-liveness
struct P: destruct { x: Int }
fn f[al: Alloc, fr: Free](n: Int) -> Int {
    let b = new[al] P { x: 1 };
    let y = 2;
    let r = &b.x;
    for k in 0..n { r = &y; };
    destroy[fr] b;
    *r
}
fn main[al: Alloc, fr: Free]() -> Int { f[al, fr](0) }
