// corpus.md §5.Z.1 A-bytes-align-offset ✅ R-Bytes: `bytes_align_offset(b, n)` is below `n`, the same at each call on one view, 0 for an `n` of 0 or 1, and `k` less modulo `n` for a view `k` bytes into `b`; the value reads no answer itself (decision 14010)
// Each test holds wherever the buffer sits, so `weir run` and a native binary agree although their answers may differ. Value 4, one a test.
//~ OUTCOME value 4
fn one(t: Bool) -> Int { if t { 1 } else { 0 } }
fn main[p: Panic]() -> Int {
    let b: Array[100] u8 = array_repeat(0u8, 100);
    let k = bytes_align_offset(array_view(&b), 32usize);
    let w = slice[p](array_view(&b), 3usize, 100usize);
    let k3 = bytes_align_offset(w, 32usize);
    let back = if k3 +% 3usize == k { true } else { k3 +% 3usize == k +% 32usize };
    let zero = if bytes_align_offset(array_view(&b), 0usize) == 0usize { bytes_align_offset(w, 1usize) == 0usize } else { false };
    one(k < 32usize) +% one(k == bytes_align_offset(array_view(&b), 32usize)) +% one(back) +% one(zero)
}
