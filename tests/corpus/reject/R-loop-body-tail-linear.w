// corpus.md §5.O.1 R-loop-body-tail-linear ❌ R-Linear

// A `loop` body's tail value is dropped every iteration (`K::Loop`): it is a statement value, so `check_loop` runs the statement-value check of `check_block_inner` (`dropped_value`) on it (§8.3). Linear monitor. Variant R-loop-body-tail-linear-abort. A `loop` body's value is dropped every iteration: here a linear struct (R-Linear).
//~ ERROR R-Linear @8
//~ UNCHECKED violation linear
struct L: linear { x: Int }
fn main() -> Int {
    loop { L { x: 1 } }
}
//| struct L: linear { x: Int }
//| fn main() -> Int {
//|     loop { L { x: 1 } }
//| }
