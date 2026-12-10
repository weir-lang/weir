// corpus.md §5.K.1 R-init-destroy-uninit ❌ R-Init `destroy` of a local declared `uninit` reads it before it is initialised

// A consuming form reads its operand as a use does: `destroy b` of `let b: B = uninit` is R-Init, as `let c = b` is, not a use of a moved value (decision 821: `owned_value` asked ownership alone, so it said W-Move).
//~ ERROR R-Init @9
//~ UNCHECKED ill-formed
struct B: destruct { v: Int } drop { event("b") }
fn main() -> Int {
    let b: B = uninit;
    destroy b;
    0
}
