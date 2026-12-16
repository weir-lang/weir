// corpus.md §5.W.3 A-entry-fact-str-bytes-len ✅ R-EntryFact
// A `requires` over the `len` of a `Str`, of a whole `&Slice u8` and of a byte view is read as `str_len`/`bytes_len` reads it, by the checker and by the `fact` monitor at entry alike: `len` is no field of them (decision 3905).
// `"hello"` has 5 bytes, `buf` 8 and the view `buf[1..7]` 6, so `k = 5` passes all three facts: `5 + 8 * 10 + 6 * 100 = 685`, natively too.
//~ OUTCOME value 685
fn lens(a: Str, b: &Slice u8, v: &Slice u8, k: usize) -> usize requires k <= a.len, k <= b.len, k <= v.len {
    str_len(a) +% 10usize *% bytes_len(b) +% 100usize *% bytes_len(v)
}

fn main() -> usize {
    let s = "hello";
    let buf = array_repeat(0u8, 8);
    let n = str_len(s);
    let v = slice(array_view(&buf), 1usize, 7usize);
    if n <= bytes_len(v) {
        if n <= bytes_len(array_view(&buf)) { lens(s, array_view(&buf), v, n) } else { 0usize }
    } else {
        0usize
    }
}
