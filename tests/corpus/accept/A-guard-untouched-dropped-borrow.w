// corpus.md §5.K.21 A-guard-untouched-dropped-borrow ✅ A guard that names no local writes none: `o`'s borrow of the body's `x`, from before the guard, is gone when the guarded block aborts, so the abort path keeps the `&z` it holds then (value 7)
//~ OUTCOME value 7
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn risky[t: Throw](x: Int) -> Int { if x > 0 { t.throw("bad") } else { x } }
fn main() -> Int {
    let y = 0;
    let z = 7;
    let o = &y;
    let v = with t = Catch { let x = 5; o = &x; { o = &z; risky[t](1) } on_abort { () } };
    *o +% v
}
