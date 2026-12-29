// corpus.md §5.K.208 R-canon-handler-that-asks-portable-of-its-capability ❌ R-Canon: `ShowK` takes a `portable` `Get`, and the trait's row lets an installation supply one that is not
// Found by breaking the self-hosted check: with a mutant of `within_row` (conform.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Canon @9
//~ UNCHECKED outcome
effect Get < T = Int > { tail op get() -> T;}
effect Show < Self_ > { tail op show(x: &Self_) -> Int row { Get };}
struct K: forget {}
handler ShowK[b: Get portable] for Show < K > { tail show(x: &K) { 0} }
canon Show < K > = ShowK;
fn main() -> Int { 0}
