// corpus.md §5.W.1 R-overflow-fact-closure-write-exit-with ❌ R-OverflowFact: a closure that writes `a` keeps `a` unstable past a `break` out of a `with`, the loop's only exit
// A jump that crosses a `with` carries no facts but the terms that may change behind its back (`Facts::unstable_only`); here it is the only path out of the loop, so dropping them too would let `a < n` give a fact on `a` that `apply(set)` breaks, a write the call does not show. Unchecked, `set()` writes `u32::MAX` and the `fact` monitor fires. (Decision 7650; kills `src/check/facts.rs: delete field unstable from struct Facts expression in Facts::unstable_only`, as of b431abf5, under which the program was accepted and its checked run tripped `fact`.)
//~ ERROR R-OverflowFact @12
//~ UNCHECKED violation fact
handler Catch for Throw { raise throw(m: Str) { () } }
fn apply(f: fn() -> Unit) -> Unit { f() }
fn g(a: u32, n: u32) -> u32 {
    let set = || -> Unit { a = 4294967295u32 };
    loop { with c = Catch { break }; };
    if a < n {
        apply(set);
        add_proved(a, 1u32)
    } else { 0u32 }
}
fn main() -> u32 {
    g(0u32, 5u32)
}
