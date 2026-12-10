// corpus.md §5.W.21 R-float-wrap ❌ W-Type: `wrap` is integer to integer; a float converts to an integer by `sat` or `try_from`
//~ ERROR W-Type @5
// Static only (systems.md §1.7, decision 3863).
fn main() -> Int {
    let x = wrap<f64, i32>(1.5);
    0
}
//| let x = 1.5.wrap::<i32>();
