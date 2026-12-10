// corpus.md §5.O.5 A-migrate-token-fields-borrow-closure-portable ✅ R-migrate-token-fields-borrow-closure with `A` portable: the token the closure's suspension leaves behind may be used on the thread the task moved to, with what its instance's fields borrow (decision 842)
// Default path: value 1 (the executor may also cancel the task: halt).
//~ OUTCOME value 1
struct A: forget { v: Int }
effect X { tail op x() -> Int; }
handler G(r: &Int) for X shared { tail x() { *self.r } }
fn main() -> Int {
    let a = A { v: 1 };
    let mzf1 = || -> Unit { with io = WorkStealing { io.readable() }; };
    with g = G(&a.v) {
        mzf1();
        g.x()
    }
}
