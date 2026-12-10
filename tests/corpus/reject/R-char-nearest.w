// corpus.md §5.W.26 R-char-nearest ❌ W-Type: `nearest` is to a float, and a `char` is no number
//~ ERROR W-Type @5
// Static only (systems.md §23.2, decision 4890).
fn main() -> Int {
    let x = nearest<char, f32>('a');
    0
}
//| let x = 'a'.nearest::<f32>();
