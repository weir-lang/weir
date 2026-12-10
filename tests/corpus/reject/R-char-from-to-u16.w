// corpus.md §5.W.26 R-char-from-to-u16 ❌ R-Convert: `from<char, u16>` loses scalar values past 0xFFFF: `try_from`
//~ ERROR R-Convert @5
// Static only (systems.md §23.2, decision 4890).
fn main() -> Int {
    let x = from<char, u16>('a');
    0
}
//| let x = u16::from('a');
