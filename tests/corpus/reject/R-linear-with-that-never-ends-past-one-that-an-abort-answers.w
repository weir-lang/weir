// corpus.md §5.K.17 R-linear-with-that-never-ends-past-one-that-an-abort-answers ❌ R-Linear: the body of a `with` ends by its own abort, past an inner `with` that another ended: what a guard consumed on that path is gone, and is owed on the other (R-Linear)
//~ ERROR R-Linear @7
//~ UNCHECKED violation linear
handler Catch for Throw { raise throw(m: Str) { 0 } }
#[on_abort = end] struct P: linear { a: Int }
fn end(p: P) -> Unit { discard p }
fn main() -> Int { let p = P { a: 1 }; if 1 < 2 { 1 } else { with t = Catch { with u = Catch { u.throw("y") }; t.throw("boom") on_abort p } } }
