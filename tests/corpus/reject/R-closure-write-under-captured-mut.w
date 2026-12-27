// corpus.md §5.W.13 R-closure-write-under-captured-mut ❌ R-Loan: a closure capturing `s`, which holds `&mut b`'s loan, assigns `b` directly
// The call kept the exclusive loans the closure's value holds as ones it writes through, but the body writes `b` itself, not through `s`: that write ends the loan (decision 719). The write is the body's, so the use after the call reports it. Unchecked, it lands in the storage `s` views, which harms no run (decision 16652).
//~ ERROR R-Loan @12
fn main[p: Panic]() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let s = slice_mut[p](array_view_mut(&mut b), 1, 4);
    let f = || -> Unit {
        let t = &s;
        b = array_repeat(0u8, 4);
    };
    f();
    put_str[p](s, 0usize, "x");
    1
}
