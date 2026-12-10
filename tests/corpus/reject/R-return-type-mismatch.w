// corpus.md §5.U R-return-type-mismatch ❌ W-Type
//~ ERROR W-Type @6

// `return true` in a function declared `-> Int` is W-Type.
fn main() -> Int {
    return true
}
