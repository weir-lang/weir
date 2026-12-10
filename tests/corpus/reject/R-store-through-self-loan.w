// corpus.md §5.K.67 R-store-through-self-loan ❌ R-Loan: a function and a `tail` clause each store `&p.n` into `p.r` through `&mut` parameter `p`: the referent is left holding a loan of itself
// The caller's later `&mut s` cannot end a loan it cannot see, so `m.n = 5` writes what `s.r` still borrows. Both units leave through one exit check (`stored_through`, decision 745); before it, the clause's own check had no self-loan test and accepted `H`. Static only: place loans have no monitor (decision 644).
//~ ERROR R-Loan @7
//~ ERROR R-Loan @8
struct S: forget { r: &Int, n: Int }
effect E { tail op set(p: &mut S) -> Unit; }
fn set(p: &mut S) -> Unit { p.r = &p.n; () }
handler H for E { tail set(p: &mut S) { p.r = &p.n; () } }
fn main() -> Int {
    let z = 0;
    let s = S { r: &z, n: 1 };
    set(&mut s);
    let t = S { r: &z, n: 2 };
    with e = H { e.set(&mut t) };
    let m = &mut s;
    m.n = 5;
    let k = &mut t;
    k.n = 6;
    *s.r +% *t.r
}
