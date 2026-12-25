// corpus.md §5.K.207 R-entry-fact-view-of-itself ❌ R-EntryFact: `v = slice(v, 1, bytes_len(v))` leaves `v.len` one less than it was, not one less than itself: a length read after the store is `v.len == v.len − 1`, from which every fact follows
// The new length is told by the old one (decision 16430). Accepted, the calls read out of bounds natively.
//~ ERROR R-EntryFact @9
//~ ERROR R-EntryFact @14
//~ UNCHECKED violation fact
fn twice(b: &Slice u8) -> u8 requires 2usize <= b.len {
    let v = slice(b, 1usize, bytes_len(b));
    v = slice(v, 1usize, bytes_len(v));
    byte_at(v, 0usize)
}
fn main() -> Int {
    let a = array_repeat(7u8, 16usize);
    let v = array_view(&a);
    v = slice(v, 1usize, bytes_len(v)); let last = byte_at(v, 15usize);
    let two = array_repeat(7u8, 2usize);
    from<u8, Int>(last) +% from<u8, Int>(twice(array_view(&two)))
}
