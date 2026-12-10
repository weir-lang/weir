// corpus.md §5.O.2 R-guard-store-mut-param ❌ R-Bound

// In `helper`, a guard stores a borrow of its local `x` through the `&mut` parameter `o` on the abort path that leaves the function; the failure is blamed on the `raise` kind supplied for `t` (R-Store clause 7; decision 259). Borrow-liveness monitor.
//~ ERROR R-Bound @15
//~ UNCHECKED violation borrow-liveness
fn risky[t: Throw](x: Int) -> Int { if x > 0 { t.throw("bad") } else { x } }
fn helper[t: Throw](o: &mut &Int) -> Int {
    let x = 5;
    risky[t](1) on_abort { *o = &x }
}
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn main() -> Int {
    let y = 0;
    let o = &y;
    let v = with t = Catch { helper[t](&mut o) };
    *o +% v
}
