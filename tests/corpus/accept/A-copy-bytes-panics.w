// corpus.md §5.Z.1 A-copy-bytes-panics ✅ R-PanicSite: `copy_bytes[p]` between views of different lengths performs `p.panic` instead of copying a prefix (decision 4501)
// A 3-byte source and a 4-byte destination: the run halts at the program's `Panic`.
//~ OUTCOME halt "copy between views of different lengths"
//~ TRACE fatal:copy between views of different lengths
fn main[p: Panic]() -> Int {
    let d: Bytes[4] = bytes_new(4);
    let s: Bytes[3] = bytes_new(3);
    copy_bytes[p](&mut d, &s);
    1
}
