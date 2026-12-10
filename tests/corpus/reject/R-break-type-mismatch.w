// corpus.md §5.U R-break-type-mismatch ❌ W-Type
//~ ERROR W-Type @10

// Two `break` expressions targeting the same loop with incompatible types (`Int` and `Bool`) are W-Type.
fn main() -> Int {
    loop {
        if coin() {
            break 1
        } else {
            break true
        }
    }
}
