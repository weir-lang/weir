// corpus.md §5.K.208 R-overflow-fact-of-the-argument-not-of-the-result ❌ R-OverflowFact: `f` ensures that its result is not 0, which `r` keeps through the join; `c`, its argument, may be 0
// Found by breaking the self-hosted check: with a mutant of `Known::unequal` (fact.weir) it told otherwise, and no other case showed it.
//~ ERROR R-OverflowFact @9
//~ UNCHECKED outcome
fn f(x: usize) -> usize ensures result != 0 { if x == 0usize { 1usize } else { x } }
fn g(c: usize) -> usize {
    let r = 1usize;
    if c < 4usize { r = f(c) } else {};
    div_proved(100usize, c)
}
fn main() -> usize { 0 }
