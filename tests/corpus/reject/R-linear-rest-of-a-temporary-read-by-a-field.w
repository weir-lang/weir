// corpus.md §5.K.208 R-linear-rest-of-a-temporary-read-by-a-field ❌ R-Linear, R-Kinds: `make().n` takes one field of a value that nobody names and leaves `d`, which is `linear`; that `H` is only `destruct` is told at its declaration (R-Kinds)
// Found by breaking the self-hosted check: with a mutant of `projects` (place.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Kinds @7
//~ ERROR R-Linear @9
//~ UNCHECKED violation linear
struct D: linear { v: Int }
struct H: destruct { n: Int, d: D }
fn make() -> H { H { n: 1, d: D { v: 2 } } }
fn main() -> Int { make().n }
