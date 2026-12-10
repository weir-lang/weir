// corpus.md §5.K.67 R-store-through-ended-loan ❌ R-Loan: a function and a `tail` clause each store `&*q` through `&mut` parameter `p`, then write `*q`: what `p` points to holds a loan the write ended
// What a unit stores through an `&mut` parameter lands in storage that outlives it, where the code outside reads it after the write that ended its loan. Both units leave through one exit check (`stored_through`, decision 745); before it, the clause's own check had no ended-loan test and accepted `H`. Static only: place loans have no monitor (decision 644).
//~ ERROR R-Loan @6
//~ ERROR R-Loan @7
effect E { tail op put(p: &mut &Int, q: keep &mut Int) -> Unit; }
fn put(p: &mut &Int, q: &mut Int) -> Unit { *p = &*q; *q = 2; () }
handler H for E { tail put(p: &mut &Int, q: &mut Int) { *p = &*q; *q = 2; () } }
fn main() -> Int {
    let z = 0;
    let y = 1;
    let r = &z;
    put(&mut r, &mut y);
    let w = 3;
    let s = &z;
    with e = H { e.put(&mut s, &mut w) };
    *r +% *s
}
