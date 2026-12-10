// corpus.md §5.W.1 R-overflow-fact-closure-write-exit ❌ R-OverflowFact: a closure that writes `a` keeps `a` unstable past a loop the code leaves by `break`
// A path that leaves by an exit (`break`, `return`, an abort) carries no facts, but it did drop which terms may change behind its back, so after `loop { break; }` the test `a < n` gave a fact on `a` that `set()` breaks; unchecked, `set()` writes `u32::MAX` and the `fact` monitor fires.
//~ ERROR R-OverflowFact @10
//~ UNCHECKED violation fact
fn g(a: u32, n: u32) -> u32 {
    let set = || -> Unit { a = 4294967295u32 };
    loop { break; };
    if a < n {
        set();
        add_proved(a, 1u32)
    } else { 0u32 }
}
fn main() -> u32 {
    g(0u32, 5u32)
}
