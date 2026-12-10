// corpus.md §5.K.14 R-rt-mutual-recursion ❌ R-Residual

// Mutual recursion performs `diverge`, also when the limited function comes first and calls its partner first. (kills `src/check/index.rs:438:36: replace > with < in call_graph`; `src/check/index.rs:471:14: replace += with *= in tarjan`)
//~ ERROR R-Residual @6
//~ UNCHECKED inconclusive depth
fn ping(n: Int) -> Int within realtime { pong(n) +% 1 }
fn pong(n: Int) -> Int { ping(n) +% 1 }
fn main() -> Int { ping(1) }
//| fn ping(n: Int) -> Int within realtime { pong(n) + 1 }
//| fn pong(n: Int) -> Int { ping(n) + 1 }
//| fn main() -> Int { ping(1) }
