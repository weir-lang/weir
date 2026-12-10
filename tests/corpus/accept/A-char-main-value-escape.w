// corpus.md §5.W.26 A-char-main-value-escape ✅ R-Char: a `char` with no printable form shows as its escape
// `'\n'` shows as `'\n'`, never as a line break (systems.md §23.1, decision 4890).
//~ OUTCOME value '\n'
fn main() -> char {
    '\n'
}
//| fn main() -> char { '\n' }
