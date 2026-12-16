// corpus.md §5.Z.1 A-bytes-load-proved ✅ R-EntryFact: `load_be`, `store_be`, `store_le` and `str_load_le` without `[p]` are the proved forms: a constant window inside a `Array[10] u8` (`8 + 2 <= 10`, the last two bytes) and a window guarded by `at <= b.len - 8` or `at <= s.len - 4` entail `at + size_of(T) <= len` with no `Panic` (decision 3899)
// `word` reads eight bytes big-endian where they fit and 0 where the guard fails; `tail` the last four of a `Str` little-endian. The five checks hold.
//~ OUTCOME value 5
fn one(ok: Bool) -> Int {
    if ok { 1 } else { 0 }
}

fn word(b: &Slice u8, at: usize) -> u64 {
    if 8usize <= bytes_len(b) {
        if at <= sub_proved(bytes_len(b), 8usize) { load_be<u64>(b, at) } else { 0u64 }
    } else { 0u64 }
}

fn tail(s: Str, at: usize) -> u32 {
    if 4usize <= str_len(s) {
        if at <= sub_proved(str_len(s), 4usize) { str_load_le<u32>(s, at) } else { 0u32 }
    } else { 0u32 }
}

fn main() -> Int {
    let b: Array[10] u8 = array_repeat(0u8, 10);
    store_be<u16>(array_view_mut(&mut b), 8, 258u16);
    store_le(array_view_mut(&mut b), 0, 67305985u32);
    one(word(array_view(&b), 2) == 217298682020626690u64)
        +% one(word(array_view(&b), 3) == 0u64)
        +% one(load_le<u16>(array_view(&b), 8) == 513u16)
        +% one(tail("WXYZ", 0) == 1515804759u32)
        +% one(tail("WXYZ", 1) == 0u32)
}
