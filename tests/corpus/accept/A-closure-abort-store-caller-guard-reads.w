// corpus.md §5.K.62 A-closure-abort-store-caller-guard-reads ✅ R-Loan: as R-closure-abort-store-caller-guard with the guard only reading `*r`: the loan of `b` the body stored is live there
// The abort path holds what the body stored on its way out (decision 725): `r` borrows `b`, which nothing ends before the guard reads it. Trace `guard`.
//~ OUTCOME value 0
//~ TRACE guard
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn main[a: Alloc]() -> Int {
    let b = new[a] P { x: 1 };
    let s = 0;
    let r = &s;
    let v = with c = Catch {
        let f = || -> Unit { let o = replace(&mut r, &b.x); forget o; c.throw("x") };
        { f() } on_abort { let w = *r; event("guard"); forget w; };
        1
    };
    destroy b;
    v
}
