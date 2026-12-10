// corpus.md §5.W.26 A-char-compare ✅ R-Char: `==` and the order operators take two `char`s and compare scalar values, which is UTF-8's byte order
// Bits: `'a' < 'b'` (1); `'z' < 'é'` (2); `'\u{FFFF}' < '\u{10000}'` (4); `'é' == '\u{E9}'` (8); `'b' >= 'b'` (16); `'😀' > '\u{D7FF}'` (32); `'a' <= 'A'` is false (0 of 64), and the strict orders are false on equal scalar values, `'a' < 'a'` (0 of 128) and `'b' > 'b'` (0 of 256). Value 63 (systems.md §23.1, decision 4890).
//~ OUTCOME value 63
fn flag(b: Bool, k: Int) -> Int { if b { k } else { 0 } }
fn main() -> Int {
    let a = flag('a' < 'b', 1);
    let b = flag('z' < 'é', 2);
    let c = flag('\u{FFFF}' < '\u{10000}', 4);
    let d = flag('é' == '\u{E9}', 8);
    let e = flag('b' >= 'b', 16);
    let f = flag('😀' > '\u{D7FF}', 32);
    let g = flag('a' <= 'A', 64);
    let h = flag('a' < 'a', 128);
    let i = flag('b' > 'b', 256);
    a +% b +% c +% d +% e +% f +% g +% h +% i
}
//| let b = flag(&z < &'é', 2);
