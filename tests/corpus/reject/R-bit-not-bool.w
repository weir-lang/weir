// corpus.md §5.W.15 R-bit-not-bool ❌ W-Type
// `bit_not` takes `Int` or a fixed-width integer type (decision 446); on `Bool` it is refused. Boolean negation is the separate `if`-based `!` of the surface.
//~ ERROR W-Type @5
fn main() -> Int {
    let flipped = bit_not(true);
    0
}
