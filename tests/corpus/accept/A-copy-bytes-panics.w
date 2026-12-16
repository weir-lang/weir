// corpus.md §5.Z.1 A-copy-bytes-panics ✅ R-PanicSite: `copy_bytes[p]` between views of different lengths performs `p.panic` instead of copying a prefix (decision 4501)
// A 3-byte source and a 4-byte destination: the run halts at the program's `Panic`.
//~ OUTCOME halt "copy between views of different lengths"
//~ TRACE fatal:copy between views of different lengths
fn main[p: Panic]() -> Int {
    let d: Array[4] u8 = array_repeat(0u8, 4);
    let s: Array[3] u8 = array_repeat(0u8, 3);
    copy_bytes[p](array_view_mut(&mut d), array_view(&s));
    1
}
