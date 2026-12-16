// corpus.md §5.K.42 A-bytes-fuel-per-8192 ✅ zeroing a byte array pays one fuel unit per whole 8192 bytes, so 130 buffers of 8191 bytes cost no fuel beyond their steps
// (kills `src/interp.rs:1548:21: replace / with % in M<'a, 'p, 't>::pay_bytes`) Decision 569: `n / 8192` is 0 for 8191 bytes; the mutant charges 8191 each, past the million-unit fuel limit after 123 iterations (inconclusive). Value 130.
//~ OUTCOME value 130
fn main() -> Int {
    let i = 0;
    loop {
        if i == 130 { break i } else { () };
        let b: Array[8191] u8 = array_repeat(0u8, 8191);
        i = i +% 1;
    }
}
