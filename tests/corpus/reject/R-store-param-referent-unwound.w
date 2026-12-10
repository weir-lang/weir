// corpus.md §5.O.2 R-store-param-referent-unwound ❌ R-Store: a `with` body stores a borrow of its copy local through an `&mut` parameter, then aborts to the `with`; the referent is read past it before the path halts
// Decision 3664 (hole, found by review during the R-Escape simplification attempt, decision 3660). The abort unwinds `x` (`unwound_holders`) and the body block ends on the normal path; both scope ends now judge the referent `*p`. Borrow-liveness monitor.
//~ ERROR R-Store @9
//~ UNCHECKED violation borrow-liveness
fn risky[t: Throw](x: Int) -> Int { if x > 0 { t.throw("bad") } else { x } }
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn f[pr: Process](p: &mut &Int, c: Bool) -> Int {
    if c {
        let v = with t = Catch { let x = 5; let q = &mut *p; *q = &x; risky[t](1) };
        let w = **p;
        pr.abort()
    } else {
        0
    }
}
fn main[pr: Process]() -> Int {
    let z = 1;
    let r = &z;
    f[pr](&mut r, coin())
}
