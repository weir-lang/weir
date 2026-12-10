// corpus.md §5.W.8 R-init-after-break ❌ R-Init: a local is read after a loop whose `break` never initialised it
// The state after the loop is the `break`'s, which keeps `x` uninitialised (Flow::fork); run unchecked, the read finds no value (decision 457; hole, found by review).
//~ ERROR R-Init @8
//~ UNCHECKED ill-formed
fn main() -> Int {
    let x: Int = uninit;
    loop { break; };
    x
}
