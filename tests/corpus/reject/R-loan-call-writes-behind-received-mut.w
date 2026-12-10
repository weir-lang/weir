// corpus.md §5.S.2 R-loan-call-writes-behind-received-mut ❌ R-Loan: a callee writing through the `&mut` behind a received `&mut &mut` ends the shared reborrow of what it points to (decision 8030)
// `s` reborrows `**x`, the storage the `&mut` behind the received `x` points to; `set(&mut *x)` writes `**r`, so the call's activation ends, behind its operand's `&mut`, `s`'s loan (`write_behind`), and `*s` is R-Loan. No other route ends it: the operand's own loan is of `*x`, which `s` is not taken through, and no copy of `*x` is made. Rust refuses it too (`&mut *x` while `&**x` lives). Run unchecked, `*s` reads the 5 `set` wrote under a shared borrow, which frozen-referent observes. Found by the behind-self matrix with `write_behind` switched off (decision 8030): the route through a received `&mut` beside R-loan-state-call-writes-behind-mut's through handler state; R-loan-call-writes-behind-mut's own `&mut x` is now ended by the shared borrow first.
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
fn set(r: &mut &mut Int) -> Unit { **r = 5 }
fn f(x: &mut &mut Int) -> Int {
    let s = &**x;
    set(&mut *x);
    *s
}
fn main() -> Int {
    let n = 1;
    let m = &mut n;
    f(&mut m)
}
