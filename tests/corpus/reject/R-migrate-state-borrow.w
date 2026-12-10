// corpus.md §5.O.5 R-migrate-state-borrow ❌ R-Migrate

// An op result that borrows the handler's state (`tail peek() { &self.a.v }`, `a: A` affine) is live across `io.readable()`: the `State` node it reaches is as portable as the capability's `portable_state`. Migration monitor. An op result borrows the handler's state, which holds an `affine` struct, across a migration.
//~ ERROR R-Migrate @13
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
effect E { tail op peek() -> &Int; }
handler H(a: A) for E shared { tail peek() { &self.a.v } }
fn main() -> Int {
    with io = WorkStealing {
        with h = H(A { v: 1 }) {
            let p = h.peek();
            io.readable();
            *p
        }
    }
}
