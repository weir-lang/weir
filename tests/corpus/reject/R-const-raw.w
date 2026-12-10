// corpus.md §5.W.16 R-const-raw ❌ R-Comptime

// The initialiser's `unsafe` block reads a raw slot it freed: the `raw` monitor fires during the evaluation, which is R-Comptime at the `const`, with a note at the `unsafe` code. Static only.
// --- shared setup ---
fn stale[al: Alloc, f: Free]() -> u8 {
    let p = alloc_raw<u8>[al](1usize);
    unsafe {
        ptr_write(p, 7u8);
        free_raw[f](p, 1usize);
        ptr_read(p)
    }
}
// --- case ---
//~ ERROR R-Comptime @15
const B: u8 = stale[Alloc, Free]();
fn main() -> u8 { B }
//| const B: u8 = stale();
