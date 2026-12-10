// corpus.md §5.Q A-destroy-scalar ✅ `let n = 3; destroy n; 1`

// `destroy` of a value with no drop glue runs nothing, at any type. `check₂` typed `destroy` only at a non-linear struct and rejected the program until decision 130; it now takes any non-linear type, as weir does. Value 1. `destroy` of a scalar runs nothing: weir accepts it, the proved W₂ checker (§9) rejects it.
//~ OUTCOME value 1
fn main() -> Int {
    let n = 3;
    destroy n;
    1
}
