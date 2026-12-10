// corpus.md §5.K.4 A-limit-words-are-names ✅ W-Name `limit`, `within`, `bound` and `row` are keywords only where an item, a limit or a capability bound starts, so each may name a function, a parameter or a local

// `limit` starts an item only at the top level, `within` a limit only after a result type or a `fn` type, and a block only before a name.
fn limit(within: Int) -> Int { within }
fn f(limit: Int, bound: Int, row: Int, within: Int) -> Int { let env: Int = limit +% bound; env +% row +% within }
fn main() -> Int { f(1, 2, 3, limit(4)) }
