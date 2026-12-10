// corpus.md §5.W.16 R-const-panic ❌ R-Comptime

// The initialiser `unwrap`s `None` under the compile-time root's `Panic`, which halts the evaluation: R-Comptime at the `const` with the message, and a note at the `unwrap`. `B` has no value, so `main`, which reads it, reports nothing more (R-Comptime clause 2). Static only.
// --- shared setup ---
fn first(o: Option<u8>) -> Option<u8> { o }
// --- case ---
//~ ERROR R-Comptime @8
const B: u8 = unwrap<u8>[Panic](first(None<u8>));
fn main() -> u8 { B }
//| const B: u8 = first(None).unwrap();
