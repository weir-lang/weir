// corpus.md §5.O.5 R-migrate-token-fields-borrow-bound-param ❌ R-Bound: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// R-migrate-token-fields-borrow-callee one call further: `f` supplies `go`'s `portable` bound with `g`, whose fields borrow `f`'s parameter's referent, so `go` may take that referent to another thread, and `main`'s argument must be portable (R-Migrate clause 6). R-Bound's supply check asked `g`'s portability component by component and recorded nothing as held (decision 851). Migration monitor.
//~ ERROR R-Bound @12
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
effect X { tail op x() -> Int; }
handler G(r: &Int) for X shared { tail x() { *self.r } }
fn go[g: X, mv: Io]() -> Int { shield { mv.readable() }; g.x() }
fn f[mv: Io](p: &Int) -> Int { with g = G(p) { go[g, mv]() } }
fn main() -> Int { with mv = WorkStealing {
    let a = A { v: 1 };
    f[mv](&a.v)
} }
