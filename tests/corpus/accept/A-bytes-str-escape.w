// corpus.md §5.Z.1 A-bytes-str-escape ✅ R-PanicSite

// `\r\n` in a literal is two bytes, 13 and 10, and `str_len` counts the bytes the escapes decode to: `a`, CR, LF, `b`.
//~ OUTCOME value 1
fn main[p: Panic]() -> Int {
    let s = "a\r\nb";
    if str_len(s) == 4usize {
        if str_byte[p](s, 1) == 13u8 { 1 } else { 0 }
    } else { 0 }
}
