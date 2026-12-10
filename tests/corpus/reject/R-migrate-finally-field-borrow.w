// corpus.md §5.O.5 R-migrate-finally-field-borrow ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// As R-migrate-finally-captures with `handler G(r: &Int)`, `finally { let v = *self.r; () }`, installed as `G(&a.v)` with `a` affine: what the handler's fields borrow moves with the task too. Migration monitor.
//~ ERROR R-Migrate @12
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
effect X { tail op x() -> Unit; }
handler G(r: &Int) for X shared { tail x() { () } finally { let v = *self.r; () } }
fn main() -> Unit { with mv = WorkStealing {
    let a = A { v: 1 };
    with g = G(&a.v) {
        shield { mv.readable() }
    }
} }
