// corpus.md §5.K.24 R-par-cap-not-threads-shared ❌ R-Par
// `par[g]` with `g` not a `Threads` capability is R-Par at `g` only: the branches naming `g` do not also share it as a token, since the `par`'s own capability is never judged as shared (kills `src/check/builtins.rs:655:42: replace match guard x != cap with true in Checker<'p>::check_par`).
//~ ERROR R-Par @14
struct A: forget affine { v: Int }
effect E { tail op get() -> Int; }
effect X { tail op x() -> Int; }
handler G(r: &Int) for X shared { tail x() { *self.r } }
handler C for E shared cross {
    tail get() { 0 }
    finally {
        let a = A { v: 1 };
        with g = G(&a.v) {
            par[
                g
            ] i in 0..2 { g.x(); () }
        }
    }
}
fn main() -> Int { with c = C { c.get() } }
