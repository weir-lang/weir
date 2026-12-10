// corpus.md §5.W.21 R-float-literal-range ❌ W-Type: `1e309` rounds to infinity in `f64`
//~ ERROR W-Type @5
// Static only (systems.md §1.7, decision 3863).
fn main() -> Int {
    let x = 1e309;
    0
}
//| let x = 1e309;
