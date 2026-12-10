// corpus.md §5.O.2 R-guard-store-mut-param-guard-local ❌ R-Bound
// As R-guard-store-mut-param with `x` declared in the guard and stored through `m`, a move of `o`: no holder in scope at the guard's end holds `x`, so the store into `o`'s referent is checked at `helper`'s exit, on the abort path (decision 313).
//~ ERROR R-Bound @13
//~ UNCHECKED violation borrow-liveness
fn risky[t: Throw](x: Int) -> Int { if x > 0 { t.throw("bad") } else { x } }
fn helper[t: Throw](o: &mut &Int) -> Int {
    risky[t](1) on_abort { let x = 5; let m = o; *m = &x }
}
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn main() -> Int {
    let y = 0;
    let o = &y;
    let v = with t = Catch { helper[t](&mut o) };
    *o +% v
}
