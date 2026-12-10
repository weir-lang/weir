// corpus.md §5.O.5 R-migrate-token-fields-borrow-callee ❌ R-Bound: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// R-migrate-token-fields-borrow with the suspension and the perform in `go[g: X]`: `go` holds `g` across a migration, so its bound is `g: portable`, and the token `main` supplies, whose instance's fields borrow the non-portable `a` there, does not satisfy it (decision 336). Migration monitor.
//~ ERROR R-Bound @11
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
effect X { tail op x() -> Int; }
handler G(r: &Int) for X shared { tail x() { *self.r } }
fn go[g: X, mv: Io]() -> Int { shield { mv.readable() }; g.x() }
fn main() -> Int { with mv = WorkStealing {
    let a = A { v: 1 };
    with g = G(&a.v) { go[g, mv]() }
} }
