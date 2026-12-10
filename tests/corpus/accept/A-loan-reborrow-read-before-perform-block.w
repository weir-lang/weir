// corpus.md §5.S.4 A-loan-reborrow-read-before-perform-block ✅ value 0: R-loan-use-ends-reborrow-perform-block's neighbour, the reborrow `w = &*m` read before `m` is used again (decision 7200)
// Differs from R-loan-use-ends-reborrow-perform-block in one thing: `t = *w` before the use of `m`, so the reborrow is dead when that use ends it, as Rust's NLL has it.
//~ OUTCOME value 0
effect E { tail op set(x: &mut Int) -> Unit; }
handler H for E { tail set(x: &mut Int) { *x = 5 } }
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &*m;
    let t = *w;
    with h = H { h.set({ m }) };
    t
}
