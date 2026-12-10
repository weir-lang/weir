// corpus.md §5.W.26 A-char-literals ✅ R-Char: every escape form and literal source character names its scalar value, across the UTF-8 length boundaries 0x7F/0x80, 0x7FF/0x800, 0xFFFF/0x10000 and the last scalar value 0x10FFFF
// Each of the 18 literals is compared, through `from<char, u32>`, with its scalar value: `\n \r \t \0 \\ \' \"`, `\x41`, `\x7F`, `\u{80}`, `\u{7FF}`, a source `U+0800` (3 bytes), `\u{FFFF}`, a source `U+10000` (4 bytes), `\u{10FFFF}`, `é`, `😀` and `a`; each sets one bit. Value 262143 (systems.md §23.1, decision 4890).
//~ OUTCOME value 262143
fn flag(b: Bool, k: Int) -> Int { if b { k } else { 0 } }
fn main() -> Int {
    let x0 = flag(from<char, u32>('\n') == 10u32, 1);
    let x1 = flag(from<char, u32>('\r') == 13u32, 2);
    let x2 = flag(from<char, u32>('\t') == 9u32, 4);
    let x3 = flag(from<char, u32>('\0') == 0u32, 8);
    let x4 = flag(from<char, u32>('\\') == 92u32, 16);
    let x5 = flag(from<char, u32>('\'') == 39u32, 32);
    let x6 = flag(from<char, u32>('\"') == 34u32, 64);
    let x7 = flag(from<char, u32>('\x41') == 65u32, 128);
    let x8 = flag(from<char, u32>('\x7F') == 127u32, 256);
    let x9 = flag(from<char, u32>('\u{80}') == 128u32, 512);
    let x10 = flag(from<char, u32>('\u{7FF}') == 2047u32, 1024);
    let x11 = flag(from<char, u32>('ࠀ') == 2048u32, 2048);
    let x12 = flag(from<char, u32>('\u{FFFF}') == 65535u32, 4096);
    let x13 = flag(from<char, u32>('𐀀') == 65536u32, 8192);
    let x14 = flag(from<char, u32>('\u{10FFFF}') == 1114111u32, 16384);
    let x15 = flag(from<char, u32>('é') == 233u32, 32768);
    let x16 = flag(from<char, u32>('😀') == 128512u32, 65536);
    let x17 = flag(from<char, u32>('a') == 97u32, 131072);
    x0 +% x1 +% x2 +% x3 +% x4 +% x5 +% x6 +% x7 +% x8 +% x9 +% x10 +% x11 +% x12 +% x13 +% x14 +% x15 +% x16 +% x17
}
//| let x7 = flag(u32::from('\x41') == 65, 128);
//| let x16 = flag(u32::from('😀') == 128512, 65536);
