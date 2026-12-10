// corpus.md §5.O.2 A-guard-assign-outer-borrow ✅ An `on_abort` guard stores into `o` a borrow of `z`, declared before the `with`, which outlives the abort (decision 259)
//~ OUTCOME value 7

handler Catch for Throw { raise throw(m: Str) { 0 } }
fn risky[t: Throw](x: Int) -> Int { if x > 0 { t.throw("bad") } else { x } }
fn main() -> Int {
    let y = 0;
    let z = 7;
    let o = &y;
    let v = with t = Catch { let x = 5; risky[t](1) on_abort { o = &z } };
    *o +% v
}
