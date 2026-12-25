// corpus.md §5.K.207 A-entry-fact-view-of-itself ✅ R-EntryFact: a view cut from itself has the length it had less the cut: `v.len` is 15, then 11, and in a loop a cut under a test of the length left
// R-entry-fact-view-of-itself's neighbour (decision 16430).
//~ OUTCOME value 27
fn last(b: &Slice u8) -> Int {
    let v = b;
    let n = 0;
    loop {
        if 1usize < v.len { v = slice(v, 1usize, bytes_len(v)); n = n +% 1 } else { break () }
    };
    n
}
fn main() -> Int {
    let a = array_repeat(1u8, 16usize);
    let v = array_view(&a);
    v = slice(v, 1usize, bytes_len(v));
    let one = byte_at(v, 14usize);
    v = slice(v, 4usize, bytes_len(v));
    from<u8, Int>(one) +% from<u8, Int>(byte_at(v, 10usize)) +% last(v) +% last(array_view(&a))
}
