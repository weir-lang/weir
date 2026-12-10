// corpus.md §5.W.26 R-char-from-u32 ❌ R-Convert: `from<u32, char>` is not total (a surrogate, a value past 0x10FFFF): `try_from`
//~ ERROR R-Convert @5
// Static only (systems.md §23.2, decision 4890).
fn main() -> Int {
    let x = from<u32, char>(65u32);
    0
}
//| let x = char::from(65u32);
