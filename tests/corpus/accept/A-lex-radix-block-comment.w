// corpus.md §5.Z.1 A-lex-radix-block-comment ✅ R-IntLit: hexadecimal, octal and binary literals, `_` separators and nested block comments
// `0xff`, `0o17`, `0b1010` and `1_000` are 255, 15, 10 and 1000; `0xffu8` is a `u8` at the top of its range and `1_0.5_0` is 10.5; the nested `/* … */` around the dead `let` is one comment.
//~ OUTCOME value 1290
fn main() -> Int {
    /* let dead = 1; /* nested */ still a comment */
    let top = 0xffu8;
    let f = 1_0.5_0;
    let x = 0xff +% 0o17 +% 0b1010 +% 1_000; /* 1280 */
    if top == 255u8 { if f == 10.5 { x +% 10 } else { 0 } } else { 0 }
}
//| fn main() -> Int {
//|     /* let dead = 1; /* nested */ still a comment */
//|     let top = 0xffu8;
//|     let f = 1_0.5_0;
//|     let x = 0xff +% 0o17 +% 0b1010 +% 1_000; /* 1280 */
//|     if top == 255u8 && f == 10.5 { x +% 10 } else { 0 }
//| }
