// corpus.md §5.Z.1 A-bytes-byte-string ✅ R-Bytes

// A byte string `b"…"` is a shared `&Slice u8` of static bytes that borrows nothing (decision 4298): its escapes are its bytes, `\xff` included; its `bytes_len` is the constant, which a `let` of it keeps, so the proved `byte_at` needs no `Panic`; a function with no parameter returns one. `str_bytes(s)` views a `Str`'s UTF-8 bytes with the string's length, allocating nothing.
//~ OUTCOME value 1
fn magic() -> &Slice u8 { b"\x7fELF" }
fn main() -> Int {
    let e = b"a\t\0\xff\"\\'z";
    let s = str_bytes("h\u{e9}");
    let m = magic();
    if bytes_len(e) == 8usize {
        if byte_at(e, 3usize) == 255u8 {
            if byte_at(s, 2usize) == 169u8 {
                if byte_at(b"ab", 1usize) == 98u8 {
                    if bytes_len(m) == 4usize { 1 } else { 0 }
                } else { 0 }
            } else { 0 }
        } else { 0 }
    } else { 0 }
}
