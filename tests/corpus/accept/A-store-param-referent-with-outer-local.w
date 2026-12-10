// corpus.md §5.O.2 A-store-param-referent-with-outer-local ✅ R-store-param-referent-unwound's and R-store-param-referent-guard-lands's neighbour: the body and the guard store a borrow of `y`, declared before the `with`, which the read past it still finds alive
// Decision 3664. Neither the abort's unwinding nor a block end inside the `with` ends `y`. Value 0, or a halt.
//~ OUTCOME value 0
fn risky[t: Throw](x: Int) -> Int { if x > 0 { t.throw("bad") } else { x } }
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn f[pr: Process](p: &mut &Int, c: Bool) -> Int {
    if c {
        let y = 5;
        let v = with t = Catch { let q = &mut *p; *q = &y; risky[t](1) on_abort { let s = &mut *p; *s = &y } };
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
