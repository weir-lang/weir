// corpus.md §5.S.4 A-loan-reborrow-read-before-call-if ✅ value 0: R-loan-use-ends-reborrow-call-if's neighbour, the reborrow `w = &*m` read before `m` is used again (decision 7200)
// Differs from R-loan-use-ends-reborrow-call-if in one thing: `t = *w` before the use of `m`, so the reborrow is dead when that use ends it, as Rust's NLL has it.
//~ OUTCOME value 0
fn set(x: &mut Int) -> Unit { *x = 5 }
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &*m;
    let t = *w;
    let c = true;
    set(if c { m } else { m });
    t
}
