// corpus.md §5.S.4 A-loan-reborrow-read-before-dyn-block ✅ value 0: R-loan-use-ends-reborrow-dyn-block's neighbour, the reborrow `w = &*m` read before `m` is used again (decision 7200)
// Differs from R-loan-use-ends-reborrow-dyn-block in one thing: `t = *w` before the use of `m`, so the reborrow is dead when that use ends it, as Rust's NLL has it.
//~ OUTCOME value 0
fn main[al: Alloc, fr: Free]() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &*m;
    let t = *w;
    let d = dyn[al] |x: &mut Int| -> Unit { *x = 5 };
    d({ m });
    destroy[fr] d;
    t
}
