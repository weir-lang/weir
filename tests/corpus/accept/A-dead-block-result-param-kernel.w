// corpus.md §5.K.68 A-dead-block-result-param-kernel ✅ R-Escape: `g` throws before its tail `&a`, so its body's path is dead at its end and the result borrows nothing
// A path dead at a block's end reaches no scope end (R-Escape clause 12): the block yields `!`, which borrows nothing. Weir kept the tail's origins and reported the result borrowing parameter `a`, which `KW.check` did not (found by `model-frag-diff`, decision 786).
//~ OUTCOME unwind "m"
fn g[c: Throw](a: Int) -> &Int { c.throw("m"); &a }
fn main[t: Throw]() -> Int { let r = g[t](1); *r }
