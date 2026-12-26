// corpus.md §5.K.208 R-overflow-fact-the-largest-usize-is-not-an-ints ❌ R-OverflowFact: `i < 18446744073709551615` leaves room for one; the fact about `t`, an `Int`, says nothing of `i`
// Found by breaking the self-hosted check: with a mutant of `floor` (value.weir) it told otherwise, and no other case showed it.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED outcome
fn f(t: Int, i: usize) -> usize {
    if t >= 1099511627777 { if i < 18446744073709551615usize { add_proved(i, 1usize) } else { 0 } } else { 0 }
}
fn main() -> usize { 0 }
