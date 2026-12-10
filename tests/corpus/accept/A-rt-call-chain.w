// corpus.md §5.K.14 A-rt-call-chain ✅ A call chain of non-looping functions does not diverge

// `tick` fits `realtime`. (kills `src/check/index.rs:444:51: replace && with || in call_graph`)
//~ OUTCOME value 2
fn helper(n: Int) -> Int { n +% 1 }
fn step(n: Int) -> Int { helper(n) }
fn tick(n: Int) -> Int within realtime { step(n) }
fn main() -> Int { tick(1) }
//| fn helper(n: Int) -> Int { n + 1 }
//| fn step(n: Int) -> Int { helper(n) }
//| fn tick(n: Int) -> Int within realtime { step(n) }
//| fn main() -> Int { tick(1) }
