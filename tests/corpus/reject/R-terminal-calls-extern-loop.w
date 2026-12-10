// corpus.md §5.O.6 R-terminal-calls-extern-loop ❌ R-Conform
//~ ERROR R-Conform @8

// A `terminal` clause calls an extern whose body loops: the extern is a code unit of the divergence graph, and its call performs `diverge` (termination restriction, §8.7). Inconclusive (fuel).
//~ UNCHECKED inconclusive fuel
effect Die { terminal op die() -> !; }
extern "C" fn spin() -> ! { loop { } }
handler Fail for Die { terminal die() { spin() } }
fn main() -> Unit { with f = Fail { f.die() } }
//| effect Die { terminal op die() -> !; }
//| extern "C" fn spin() -> ! { loop { } }
//| handler Fail for Die { terminal die() { spin() } }
//| fn main() -> Unit { with f = Fail { f.die() } }
