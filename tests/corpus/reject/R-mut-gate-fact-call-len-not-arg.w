// corpus.md §5.K.196 R-mut-gate-fact-call-len-not-arg ❌ R-OverflowFact: `str_len(shorten("abc"))`: the length of a function's result is no value of the fragment, whatever its argument's length (clause 2), so `str_len(shorten("abc")) - 1` is unproved
// (kills `src/check/facts.rs:2892:21: replace && with || in Checker<'p>::len_term`, as of b3dd1345, under which any one-argument call had its argument's length, `3`, and `sub_proved` was accepted) `shorten` returns `""`, so the difference is `0 - 1`.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
fn shorten(s: Str) -> Str { "" }
fn main() -> usize { sub_proved(str_len(shorten("abc")), 1usize) }
