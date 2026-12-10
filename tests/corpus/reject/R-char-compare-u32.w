// corpus.md §5.W.26 R-char-compare-u32 ❌ W-Type: a comparison takes two `char`s, not a `char` and a `u32`
//~ ERROR W-Type @5
// Static only (systems.md §23.2, decision 4890).
fn main() -> Int {
    let x = 'a' == 97u32;
    0
}
//| let x = 'a' == 97u32;
