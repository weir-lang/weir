// corpus.md §5.W.21 R-float-wrap-op ❌ W-Type: `+%` is integer wrapping; floats add with `fadd`
//~ ERROR W-Type @5
// Static only (systems.md §1.7, decision 3863).
fn main() -> Int {
    let x = 1.5 +% 2.5;
    0
}
//| let x = 1.5 +% 2.5;
