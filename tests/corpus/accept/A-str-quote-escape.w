// corpus.md §5.Z.1 A-str-quote-escape ✅ R-PanicSite

// `\"` and `\x22` in a literal are each one byte, 34, and neither ends the literal; printing writes both as `\"`, which reparses.
//~ OUTCOME value 1
fn main[p: Panic]() -> Int {
    let s = "say \"hi\x22";
    if str_len(s) == 8usize {
        if str_byte[p](s, 4) == 34u8 {
            if str_byte[p](s, 7) == 34u8 { 1 } else { 0 }
        } else { 0 }
    } else { 0 }
}
