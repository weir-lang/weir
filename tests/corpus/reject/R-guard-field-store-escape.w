// corpus.md §5.O.2 R-guard-field-store-escape ❌ R-Escape

// The guard stores a borrow of the body's `x` into a field of the outer `h` through `m = &mut h` (decision 259). Borrow-liveness monitor.
//~ ERROR R-Escape @12
//~ UNCHECKED violation borrow-liveness
struct H: forget { p: &Int }
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn risky[t: Throw](x: Int) -> Int { if x > 0 { t.throw("bad") } else { x } }
fn main() -> Int {
    let y = 0;
    let h = H { p: &y };
    let v = with t = Catch { let x = 5; let m = &mut h; risky[t](1) on_abort { m.p = &x } };
    *h.p +% v
}
