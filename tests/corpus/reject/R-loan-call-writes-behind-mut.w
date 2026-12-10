// corpus.md §5.S.2 R-loan-call-writes-behind-mut ❌ R-Loan: a callee writing through the `&mut` its argument's referent holds ends the shared loans of what that `&mut` points to (decision 5375)
// `set` writes `**r`, so its footprint for `r` is everything, but activating `&mut m` ended only the loans of `m`'s own storage: `w`'s loan of `x`, which the `&mut` in `m` points to, stayed live. Run unchecked, `*w` reads the 5 `set` wrote under a shared borrow, which frozen-referent observes, in Kernel W's semantics as in the interpreter (decision 6510). R-loan-call-writes-behind-mut-box frees a box there instead.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
fn set(r: &mut &mut Int) -> Unit { **r = 5 }
fn main() -> Int {
    let x = 1;
    let m = &mut x;
    let w = &x;
    set(&mut m);
    *w
}
