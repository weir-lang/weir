// corpus.md §5.O.5 A-migrate-token-fields-borrow-not-held ✅ R-migrate-token-fields-borrow with `g.x()` before the suspension: the suspension state does not hold `g`, which no later code uses (decision 336)
// Default path: value 1 (the executor may also cancel the task: halt).
//~ OUTCOME value 1
struct A: forget affine { v: Int }
effect X { tail op x() -> Int; }
handler G(r: &Int) for X shared { tail x() { *self.r } }
fn main() -> Int {
    let a = A { v: 1 };
    with g = G(&a.v) {
        let n = g.x();
        with io = WorkStealing { io.readable() };
        n
    }
}
