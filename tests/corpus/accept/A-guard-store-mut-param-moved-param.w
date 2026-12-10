// corpus.md §5.O.2 A-guard-store-mut-param-moved-param ✅ As R-guard-store-mut-param-guard-local storing the parameter `z` instead of the guard's `x`
// `z` borrows the caller's storage, which outlives the call, so the abort path's store through `o`'s referent is allowed (decision 313). Value 3.
//~ OUTCOME value 3
fn risky[t: Throw](x: Int) -> Int { if x > 0 { t.throw("bad") } else { x } }
fn helper[t: Throw](o: &mut &Int, z: &Int) -> Int {
    risky[t](1) on_abort { let x = 5; let m = o; *m = z }
}
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn main() -> Int {
    let y = 0;
    let z = 3;
    let o = &y;
    let v = with t = Catch { helper[t](&mut o, &z) };
    *o +% v
}
