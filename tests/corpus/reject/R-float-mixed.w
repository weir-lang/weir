// corpus.md §5.W.21 R-float-mixed ❌ W-Type: a float built-in takes operands of one float type
//~ ERROR W-Type @5
// Static only (systems.md §1.7, decision 3863).
fn main() -> Int {
    let x = fadd(1.5f32, 2.5f64);
    0
}
//| let x = 1.5f32 + 2.5f64;
