// corpus.md §5.K.17 R-answer-discard-unreached ❌ R-Linear

// R-answer-discard with `Drop` never installed: the clause is checked once all the same. With `Drop` installed, the `with`'s site check finds the same R-Linear under the concrete type, so only this case pins the body instance's own check. (kills `Index::discard_abandons`'s `Ty::Answer` arm and its `!=`)
//~ ERROR R-Linear @8
struct V: forget { v: Int }
struct L: linear { b: Box[home] V }
effect P { once op a() -> Unit; }
handler Drop[f: Fatal, al: Alloc] for P { once a() cont k { let r = resume k(()); discard r; f.fatal("done") } }
fn main() -> Int { 1 }
