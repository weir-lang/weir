// corpus.md §5.W.16 R-const-fuel ❌ R-Comptime

// `loop {}` never ends: the evaluation exhausts the compile-time fuel, a count the compiler fixes, so the verdict is the same on every machine. Static only.
//~ ERROR R-Comptime @5
const N: Int = loop {};
fn main() -> Int { N }
//| const N: Int = loop {};
