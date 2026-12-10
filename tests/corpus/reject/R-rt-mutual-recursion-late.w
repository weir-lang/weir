// corpus.md §5.K.14 R-rt-mutual-recursion-late ❌ R-Residual

// Mutual recursion performs `diverge` when the limited function is declared after its partner. (kills `src/check/index.rs:438:36: replace > with < in call_graph`; `src/check/index.rs:480:26: replace += with *= in tarjan`)
//~ ERROR R-Residual @8
//~ UNCHECKED inconclusive depth
fn main() -> Int { ping(1) }
fn pong(n: Int) -> Int { ping(n) +% 1 }
fn ping(n: Int) -> Int within realtime { pong(n) +% 1 }
//| fn main() -> Int { ping(1) }
//| fn pong(n: Int) -> Int { ping(n) + 1 }
//| fn ping(n: Int) -> Int within realtime { pong(n) + 1 }
