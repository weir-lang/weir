// corpus.md §5.W.21 R-float-literal-int ❌ W-Type: an integer literal is never a float: `let x: f64 = 1;`
//~ ERROR W-Type @5
// Static only (systems.md §1.7, decision 3863).
fn main() -> Int {
    let x: f64 = 1;
    0
}
//| let x: f64 = 1;
