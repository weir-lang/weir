// corpus.md §5.W.26 R-char-from-float ❌ W-Type: a `char` and a float never convert
//~ ERROR W-Type @5
// Static only (systems.md §23.2, decision 4890).
fn main() -> Int {
    let x = from<char, f64>('a');
    0
}
//| let x = f64::from('a');
