// corpus.md §5.K.208 R-canon-row-of-an-effect-with-a-terminal-op ❌ R-Canon: an effect whose op declares a `row` is a trait, whose ops are `tail` or `fallible`: `terminal` is told at the op, beside the install that no canonical handler serves
// Found by breaking the self-hosted check: with a mutant of `trait_effect` (canon.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Canon @8
//~ ERROR R-Canon @9
//~ UNCHECKED ill-formed
effect Lg {}
handler LgF for Lg shared {}
effect Poke<Self_> { terminal op poke() -> Int row { Lg, Free, Alloc }; }
fn main[al: Alloc, fr: Free]() -> Int { with l = LgF { with hc = canon Poke<Box[heap] Int>[l, fr, al] { 0 } } }
