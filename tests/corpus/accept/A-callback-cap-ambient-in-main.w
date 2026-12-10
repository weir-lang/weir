// corpus.md §5.D.1 A-callback-cap-ambient-in-main ✅ R-Home
// In `main`, `_` is `heap` both in a callback parameter's type and in a closure literal's: `fn[a: Alloc] || -> Box[_] P` written in `main` matches `f: fn[a: Alloc]() -> Box[_] P`, and its unwritten `a` region is `heap` (decision 377; decision 376's gap (b), W-Type before; value 1).
//~ OUTCOME value 1
struct P: destruct { x: Int }
fn call[al: Alloc, fr: Free](f: fn[a: Alloc]() -> Box[_] P) -> Int {
    let b = f[al]();
    let x = b.x;
    destroy b;
    x
}
fn main[al: Alloc, fr: Free]() -> Int {
    call[al, fr](fn[a: Alloc] || -> Box[_] P { new[a] P { x: 1 } })
}
