// corpus.md §5.O.2 R-store-param-referent-guard-lands ❌ R-Store: a guard run on an abort that lands at a `with` of the same function stores a borrow of its own local through an `&mut` parameter, which is read past the `with` before the path halts
// Decision 3664 (hole, found by review during the R-Escape simplification attempt, decision 3660). The guard's block end is the scope end of `x`; on an abort landing in the function the path goes on, so that end judges the referent `*p`. On an abort leaving the function the exit check judges it, blamed on the abort (R-guard-store-mut-param-guard-local). Borrow-liveness monitor.
//~ ERROR R-Store @9
//~ UNCHECKED violation borrow-liveness
fn risky[t: Throw](x: Int) -> Int { if x > 0 { t.throw("bad") } else { x } }
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn f[pr: Process](p: &mut &Int, c: Bool) -> Int {
    if c {
        let v = with t = Catch { risky[t](1) on_abort { let x = 5; let q = &mut *p; *q = &x } };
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
