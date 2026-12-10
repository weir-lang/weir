// corpus.md §5.W.17 R-canon-row-param-no-default ❌ R-Canon

// `Emit<T>` has a type parameter without a default, so an installation of `canon Log<…>` could not choose the `Emit` its row supplies (R-Canon clause 2). Static only.
// --- shared setup ---
effect Emit<T> { tail op emit(x: T) -> Unit; }
effect Log<Self_> { tail op log(x: &Self_) -> Unit row { Emit }; }
handler LogInt[e: Emit<Int>] for Log<Int> { tail log(x: &Int) { e.emit(*x) } }
// --- case ---
//~ ERROR R-Canon @6
canon Log<Int> = LogInt;
fn main() -> Int { 0 }
