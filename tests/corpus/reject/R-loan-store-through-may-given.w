// corpus.md §5.K.155 R-loan-store-through-may-given ❌ R-Loan: the store `**t = &u` lands in `i` too, though `t0` may have been given what `h` holds, so `u = 5` ends a loan `i` holds (R-Store clause 9; decision 16260)
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
struct S: forget { m: &mut &Int, g: &Int }
fn put(x: &mut &Int, v: &Int) -> Unit { *x = v; }
fn put2(x: &mut &mut &Int, v: &Int) -> Unit { **x = v; }
fn touch(q: &mut S, x: &mut &mut &Int) -> Unit { if *q.g < 0 { *x = &mut *q.m; } else { () } }
fn main() -> Int {
    let z = 7; let u = 4; let w = 1; let c0 = &z; let i = &z; let t0 = &mut i; let t = &mut t0; let h = S { m: &mut c0, g: &z };
    touch(&mut h, &mut *t);
    **t = &u;
    u = 5;
    *i
}
