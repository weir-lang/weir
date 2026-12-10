// corpus.md §5.K.33 R-overflow-fact-closure-write-loop-back ❌ R-OverflowFact: as R-overflow-fact-closure-write-exit, with a loop that goes round before it breaks
// (kills `Facts::widen`'s `unstable` deletion: the loop head's widened facts dropped the terms a closure may write, so after the loop `a < n` gave a fact on `a` that `set()` breaks; decision 487 is the same hole at `Flow::fork`) Unchecked, `set()` writes `u32::MAX` and the `fact` monitor fires.
//~ ERROR R-OverflowFact @10
//~ UNCHECKED violation fact
fn g(a: u32, n: u32) -> u32 {
    let set = || -> Unit { a = 4294967295u32 };
    loop { if coin() { break; } else { () } };
    if a < n {
        set();
        add_proved(a, 1u32)
    } else { 0u32 }
}
fn main() -> u32 {
    g(0u32, 5u32)
}
