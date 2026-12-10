// corpus.md §5.O.5 A-migrate-token-fields-borrow-finally-portable ✅ R-migrate-token-fields-borrow-finally with `A` portable: the pending `finally`'s token may move with what its instance's fields borrow (decision 344)
// Default path: value 0.
//~ OUTCOME value 0
struct A: forget { v: Int }
effect X { tail op x() -> Int; }
effect Y { tail op y() -> Int; }
handler G(r: &Int) for X shared { tail x() { *self.r } }
handler H[t: X] for Y shared { tail y() { 0 } finally { t.x(); () } }
fn main() -> Int {
    let a = A { v: 1 };
    with g = G(&a.v) { with h = H[g] { with io = WorkStealing { io.readable() }; 0 } }
}
