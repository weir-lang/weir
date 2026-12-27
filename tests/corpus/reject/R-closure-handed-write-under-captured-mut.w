// corpus.md §5.W.13 R-closure-handed-write-under-captured-mut ❌ R-Loan: R-closure-write-under-captured-mut with the closure handed to a callback parameter
// Handing it on kept every loan the call's operands hold, the closure's own among them; only the other operands' are the handing check's (decision 719). Unchecked, the write lands in the storage `s` views, which harms no run (decision 16652).
//~ ERROR R-Loan @9
//~ ERROR R-Loan @13
fn run(g: fn() -> Unit) -> Unit { g() }
fn main[p: Panic]() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let s = slice_mut[p](array_view_mut(&mut b), 1, 4);
    let f = || -> Unit {
        let t = &s;
        b = array_repeat(0u8, 4);
    };
    run(f);
    put_str[p](s, 0usize, "x");
    1
}
