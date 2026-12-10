// corpus.md §5.O.5 R-migrate-token-fields-borrow ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// The body of `with g = G(&a.v)` suspends under a `WorkStealing` executor, which may move the task to another thread, and then performs `g.x()`, whose clause reads `*self.r`, the non-portable `a`. `G`'s token is portable by its signature (`shared`, its field a `&Int`); the suspension state holds it, and what its instance's fields borrow here must be portable too (decision 336; found by the mutation fuzzer, `WEIR_MUT_SEED=24471`, `stmt-swap > splice-stmt` on A-migrate-self-borrow-inst-io-local). Neighbours: A-migrate-token-fields-borrow-portable, A-migrate-token-fields-borrow-not-held, R-migrate-token-fields-borrow-callee. Migration monitor.
//~ ERROR R-Migrate @11
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
effect X { tail op x() -> Int; }
handler G(r: &Int) for X shared { tail x() { *self.r } }
fn main() -> Int { with mv = WorkStealing {
    let a = A { v: 1 };
    with g = G(&a.v) {
        shield { mv.readable() };
        g.x()
    }
} }
