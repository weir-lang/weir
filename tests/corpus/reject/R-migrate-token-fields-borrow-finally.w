// corpus.md §5.O.5 R-migrate-token-fields-borrow-finally ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// R-migrate-token-fields-borrow with the token used only by a pending `finally`: `H`'s `finally` performs `t.x()` on the `Δ_inst` token `g`, whose instance's fields borrow the non-portable `a`, after the body may have moved the task at `io.readable()`. The pending cleanup's tokens were judged by their signatures only; a token is portable only with what its instance node reaches (decision 344, R-ShareCap clause 3). Migration monitor.
//~ ERROR R-Migrate @12
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
effect X { tail op x() -> Int; }
effect Y { tail op y() -> Int; }
handler G(r: &Int) for X shared { tail x() { *self.r } }
handler H[t: X] for Y shared { tail y() { 0 } finally { t.x(); () } }
fn main() -> Int { with mv = WorkStealing {
    let a = A { v: 1 };
    with g = G(&a.v) { with h = H[g] { shield { mv.readable() }; 0 } }
} }
