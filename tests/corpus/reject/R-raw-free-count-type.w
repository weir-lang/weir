// corpus.md §5.K.33 R-raw-free-count-type ❌ W-Type: `free_raw`'s slot count is a `usize`, not `true`
// (kills `src/check/raw.rs:302:9: replace Checker<'p>::usize_operand with ()`) A raw op's slot count or offset is checked as a `usize`; run unchecked, the `Bool` count is ill-formed.
//~ ERROR W-Type @7
//~ UNCHECKED ill-formed
fn main[al: Alloc, fr: Free]() -> Int {
    let p = alloc_raw<Int>[al](1usize);
    unsafe { ptr_write(p, 4); let v = ptr_read(p); free_raw[fr](p, true); v }
}
