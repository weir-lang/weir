// corpus.md §5.K.63 R-closure-abort-ends-loan-read-after-with ❌ R-Loan: as A-closure-abort-ends-loan-normal-read with `f(coin())` and `*r` read past the `with`, which the abort reaches holding the loan's dead generation
// The call's A edges carry the projection of the body's abort exits, where the guard has replaced `b`: the `with` joins that path with its normal end, so `*r` past it may read the destroyed box. Object-liveness monitor (coin `true`).
//~ ERROR R-Loan @21
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn main[a: Alloc]() -> Int {
    let b = new[a] P { x: 1 };
    let s = 0;
    let r = &s;
    let v = with c = Catch {
        let f = |k: Bool| -> Unit {
            let o = replace(&mut r, &b.x); forget o;
            if k {
                c.throw("x") on_abort { let m = replace(&mut b, new[a] P { x: 2 }); destroy m; }
            } else { () }
        };
        f(coin());
        1
    };
    let w = *r;
    destroy b;
    forget v;
    w
}
