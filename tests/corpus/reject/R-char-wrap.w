// corpus.md §5.W.26 R-char-wrap ❌ W-Type: `wrap` is integer to integer; a `char` converts only by `from` or `try_from`
//~ ERROR W-Type @5
// Static only (systems.md §23.2, decision 4890).
fn main() -> Int {
    let x = wrap<char, u8>('a');
    0
}
//| let x = 'a'.wrap::<u8>();
