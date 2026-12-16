// corpus.md §5.W.13 A-closure-write-through-captured-mut ✅ R-Loan: R-closure-write-under-captured-mut writing through `s` instead of `b`
// A write through the captured `&mut` keeps its exclusive loan, called directly or handed on (decision 719).
//~ OUTCOME value 1
fn run(g: fn() -> Unit) -> Unit { g() }
fn main[p: Panic]() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let s = slice_mut[p](array_view_mut(&mut b), 1, 4);
    let f = || -> Unit { put_str[p](s, 0usize, "y"); };
    f();
    run(f);
    put_str[p](s, 0usize, "x");
    1
}
