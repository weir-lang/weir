// corpus.md §5.O.5 A-migrate-token-fields-borrow-portable ✅ R-migrate-token-fields-borrow with `A` portable: what the token's instance's fields borrow may move with the task (decision 336)
// Default path: value 1 (the executor may also cancel the task: halt).
//~ OUTCOME value 1
struct A: forget { v: Int }
effect X { tail op x() -> Int; }
handler G(r: &Int) for X shared { tail x() { *self.r } }
fn main() -> Int {
    let a = A { v: 1 };
    with g = G(&a.v) {
        with io = WorkStealing { io.readable() };
        g.x()
    }
}
