// corpus.md §5.W.26 A-char-main-value ✅ R-Char: `main` may return a `char`; the run shows it as its literal
// A 4-byte scalar value and an escape both print as the literal that reads back as them (systems.md §23.1, decision 4890).
//~ OUTCOME value '😀'
fn main() -> char {
    '😀'
}
//| fn main() -> char { '😀' }
