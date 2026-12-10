// corpus.md §5.W.16 R-const-mark-std-unmarked ❌ R-Comptime

// `std::path::is_separator` is std's and not declared `const fn`, so no `const` of another package may run it: R-Comptime at each place the compile-time code names it, `A`'s call and the call in `slash`, the file's own helper `B` runs (a note at `B`), once per place however many roots reach it (`C` runs `slash` too). `A`, `B` and `C` are not run, as for any failing check of their reach, so `main`, which reads `B`, reports nothing more (R-Comptime clauses 2, 8, 9; decision 92).
// --- shared setup ---
use std::path::{is_separator};
// --- case ---
//~ ERROR R-Comptime @11
//~ ERROR R-Comptime @13
fn slash() -> Bool {
    let c = 47u8;
    is_separator(c)
}
const A: Bool = is_separator(92u8);
const B: Bool = slash();
const C: Bool = slash();
fn main() -> Bool { B }
//| fn slash() -> Bool {
//|     let c = b'/';
//|     is_separator(c)
//| }
//| const A: Bool = is_separator(b'\\');
//| const B: Bool = slash();
//| const C: Bool = slash();
//| fn main() -> Bool { B }
