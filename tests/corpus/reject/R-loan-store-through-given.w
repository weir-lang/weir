// corpus.md §5.K.155 R-loan-store-through-given ❌ R-Loan: the callee does `*x = &mut (*q).g`, so `**t = &u` stores in `h.g`, and `u = 5` ends the loan `h` holds (R-Store clause 9; decision 16260)
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
struct S: forget { g: &Int, n: Int }
fn put(x: &mut &Int, v: &Int) -> Unit { *x = v; }
fn put2(x: &mut &mut &Int, v: &Int) -> Unit { **x = v; }
fn touch(q: &mut S, x: &mut &mut &Int) -> Unit { *x = &mut (*q).g; }
fn main() -> Int {
    let z = 7; let u = 4; let w = 1; let c0 = &z; let i = &z; let t0 = &mut i; let t = &mut t0; let h = S { g: &z, n: 1 };
    touch(&mut h, &mut *t);
    **t = &u;
    u = 5;
    *h.g
}
