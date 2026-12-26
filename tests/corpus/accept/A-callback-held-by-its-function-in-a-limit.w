// corpus.md §5.K.207 A-callback-held-by-its-function-in-a-limit ✅ R-Residual: a `within` block runs a callback parameter that its type holds to the limit, or the limit of the function around it
//~ OUTCOME value 3
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn typed(f: fn() -> Int within soft) -> Int { within soft { f() } }
fn whole(f: fn() -> Int) -> Int within soft { within soft { f() } }
fn main() -> Int { typed(|| -> Int { 1 }) +% whole(|| -> Int { 2 }) }
