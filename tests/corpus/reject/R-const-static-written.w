// corpus.md §5.W.16 R-const-static-written ❌ W-Type: no code writes a static, through an `&mut` made of its `&` either, nor through one of a view's element (W-Const clause 7, decision 16000)
// Run without the checker, `5` becomes `6` for every later use of `C`, though no borrow taken before the write is used after it: the write itself is the monitor's.
//~ ERROR W-Type @11
//~ ERROR W-Type @13
//~ UNCHECKED violation frozen-referent
// --- shared setup ---
const C: Int = 5;
// --- case ---
fn main() -> Int {
    let r = &C;
    let m = &mut *r;
    *m = 6;
    let e = &mut C;
    let s = &C;
    *s
}
