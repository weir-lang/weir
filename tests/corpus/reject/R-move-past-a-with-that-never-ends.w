// corpus.md §5.K.17 R-move-past-a-with-that-never-ends ❌ W-Move: the same, and the value is used after (W-Move)
//~ ERROR W-Move @7
//~ UNCHECKED violation object-liveness
handler Catch for Throw { raise throw(m: Str) { 0 } }
#[on_abort = end] struct P: linear { a: Int }
fn end(p: P) -> Unit { discard p }
fn main() -> Int { let p = P { a: 1 }; with t = Catch { with u = Catch { u.throw("y") }; t.throw("boom") on_abort p }; end(p); 0 }
