// corpus.md §5.W.26 A-char-convert ✅ R-Convert's `char` rows: `from<u8, char>` is total, `from<char, D>` lossless into a type holding 0..=0x10FFFF, `from<char, char>` the identity, `try_from` tests both ways
// Bits: `from<u8, char>(233u8) == 'é'` (1); `from<char, u32>('😀') == 128512u32` (2); `from<char, Int>('A') == 65` (4); `try_from<u32, char>` of the surrogate 55296 (`D800`) is `None` (8), of 57343 (`DFFF`) `None` (16), of 1114112 (`110000`) `None` (32), of 57344 (`E000`) `Some('\u{E000}')` (64); `try_from<char, u8>('é')` is `Some(233u8)` (128) and of `'Ā'` `None` (256); `try_from<Int, char>` of -1 is `None` (512) and of 1114111 `Some('\u{10FFFF}')` (1024); `from<char, u64>('\u{10FFFF}')` is 1114111 (2048); `from<char, char>('é') == 'é'` (4096) and `try_from<char, char>('😀')` is `Some('😀')` (8192). Value 16383 (systems.md §23.2, decision 4890).
//~ OUTCOME value 16383
fn flag(b: Bool, k: Int) -> Int { if b { k } else { 0 } }
fn main() -> Int {
    let a = flag(from<u8, char>(233u8) == 'é', 1);
    let b = flag(from<char, u32>('😀') == 128512u32, 2);
    let c = flag(from<char, Int>('A') == 65, 4);
    let d = match try_from<u32, char>(55296u32) { Some(_) => 0, None => 8 };
    let e = match try_from<u32, char>(57343u32) { Some(_) => 0, None => 16 };
    let f = match try_from<u32, char>(1114112u32) { Some(_) => 0, None => 32 };
    let g = match try_from<u32, char>(57344u32) { Some(c) => flag(c == '\u{E000}', 64), None => 0 };
    let h = match try_from<char, u8>('é') { Some(x) => flag(x == 233u8, 128), None => 0 };
    let i = match try_from<char, u8>('Ā') { Some(_) => 0, None => 256 };
    let j = match try_from<Int, char>(0 -% 1) { Some(_) => 0, None => 512 };
    let k = match try_from<Int, char>(1114111) { Some(c) => flag(c == '\u{10FFFF}', 1024), None => 0 };
    let l = flag(from<char, u64>('\u{10FFFF}') == 1114111u64, 2048);
    let m = flag(from<char, char>('é') == 'é', 4096);
    let n = match try_from<char, char>('😀') { Some(c) => flag(c == '😀', 8192), None => 0 };
    a +% b +% c +% d +% e +% f +% g +% h +% i +% j +% k +% l +% m +% n
}
//| let a = flag(char::from(233u8) == 'é', 1);
//| let d = match char::from_u32(0xD800) { Some(_) => 0, None => 8 };
//| let h = match u8::try_from('é') { Some(x) => flag(x == 233, 128), None => 0 };
