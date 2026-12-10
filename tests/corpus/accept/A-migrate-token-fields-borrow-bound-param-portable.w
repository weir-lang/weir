// corpus.md §5.O.5 A-migrate-token-fields-borrow-bound-param-portable ✅ R-migrate-token-fields-borrow-bound-param with `A` portable (decision 851)
// Default path: value 1 (the executor may also cancel the task: halt).
//~ OUTCOME value 1
struct A: forget { v: Int }
effect X { tail op x() -> Int; }
handler G(r: &Int) for X shared { tail x() { *self.r } }
fn go[g: X]() -> Int { with io = WorkStealing { io.readable() }; g.x() }
fn f(p: &Int) -> Int { with g = G(p) { go[g]() } }
fn main() -> Int {
    let a = A { v: 1 };
    f(&a.v)
}
