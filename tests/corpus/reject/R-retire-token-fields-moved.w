// corpus.md §5.L.6 R-retire-token-fields-moved ❌ R-Escape
// The body of `with g = G(&a.v)` moves `a`, which `g`'s fields borrow; performing `g.x()` and destroying a `Note`, whose glue performs on `g`, whose clause reads `*self.r`, after the move are uses of the instance, which depends on what its fields borrow (R-Escape clauses 6 and 9). Object-liveness monitor.
//~ ERROR R-Escape @15
//~ ERROR R-Escape @16
//~ UNCHECKED violation object-liveness
struct A: forget { v: Int }
effect X { tail op x() -> Int; }
handler G(r: &Int) for X shared { tail x() { *self.r } }
struct Note: destruct { n: Int } drop[g: X] { g.x(); () }
fn main() -> Unit {
    let a = A { v: 1 };
    with g = G(&a.v) {
        let n = Note { n: 1 };
        let m = a;
        g.x();
        destroy[g] n
    }
}
