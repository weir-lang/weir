// corpus.md §5.W.8 R-init-after-abort ❌ R-Init: a local is read after a `with` whose abort lands before the local is initialised
// The abort path's state keeps `x` uninitialised (edges.rs unwind, Flow::fork), so the join after the `with` does too; run unchecked, the read finds no value (decision 457; hole, found by review).
//~ ERROR R-Init @12
//~ UNCHECKED ill-formed
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn main() -> Int {
    let x: Int = uninit;
    with t = Catch {
        if coin() { t.throw("e") } else { () };
        x = 1;
    };
    x
}
