// corpus.md §5.W.18 A-dyn-marked-captures-borrow ✅ R-Dyn: a box marked `&` captures a borrow of a local and is called while the local lives (decision 9955)
// Rust's `Box<dyn Fn(i64) -> i64 + '_>` in a body.
//~ OUTCOME value 6
fn main[al: Alloc, fr: Free]() -> Int {
    let x = 5;
    let r = &x;
    let f = dyn[al] & |y: Int| -> Int { y +% *r };
    let v = f(1);
    destroy f;
    v
}
