// corpus.md §5.S.4 A-loan-reborrow-read-before-getrandom-local ✅ value 0: R-loan-use-ends-reborrow-getrandom-local's neighbour, the reborrow `w = &*m` read before `m` is used again (decision 7200)
// Differs from R-loan-use-ends-reborrow-getrandom-local in one thing: `t = *w` before the use of `m`, so the reborrow is dead when that use ends it, as Rust's NLL has it.
//~ OUTCOME value 0
fn main[sy: Sys]() -> u32 {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let m = &mut b;
    let w = &*m;
    let t = load_le<u32>(array_view(w), 0);
    sys_run[sy](op_getrandom(array_view_mut(m)));
    t
}
