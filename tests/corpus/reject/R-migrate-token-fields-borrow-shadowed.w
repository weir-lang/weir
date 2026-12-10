// corpus.md §5.O.5 R-migrate-token-fields-borrow-shadowed ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// R-migrate-token-fields-borrow with `g` shadowed at the suspension by an inner `with g = H`: the suspension state holds the inner token, which later code names, and not the outer one, which is portable by its signature and so was not left behind; after the inner `with`, `g.x()` reads the non-portable `a` on the thread the task moved to. A token left behind is judged as a held one is, with what its instance's fields borrow (decision 842). Migration monitor.
//~ ERROR R-Migrate @13
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
effect X { tail op x() -> Int; }
handler G(r: &Int) for X shared { tail x() { *self.r } }
handler H for X shared { tail x() { 2 } }
fn main() -> Int { with mv = WorkStealing {
    let a = A { v: 1 };
    with g = G(&a.v) {
        let n = with g = H {
            shield { mv.readable() };
            g.x()
        };
        n +% g.x()
    }
} }
