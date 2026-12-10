// corpus.md §5.K.33 A-shared-clause-local-enum-arg ✅ R-ShapeStable: in a `shared` clause a borrow of a local enum is unique
// (kills `src/check/expr.rs:316:38: replace != with == in Checker<'p>::check_expr_kind`) only a place rooted at `self` is non-unique there, so `peek(&o)` is no R-ShapeStable. Value 3.
//~ OUTCOME value 3
enum Opt: forget copy { Full(Int), Empty }
effect E { tail op run() -> Int; }
fn peek(o: &Opt) -> Int { match &*o { Full(p) => *p, Empty => 0 } }
handler H(e: Opt) for E shared {
    tail run() { let o = Full(3); peek(&o) }
}
fn main() -> Int { with h = H(Full(1)) { h.run() } }
