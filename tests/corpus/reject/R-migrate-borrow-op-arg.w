// corpus.md §5.O.5 R-migrate-borrow-op-arg ❌ R-Migrate

// As R-migrate-borrow-param-referent with an op: `tail t(r: &Int) { with io = WorkStealing { io.readable() }; *r }` performed as `h.t(&a.v)`. The clause holds its perform-site frame across a migration, so the capability records the op (`OpMigration::holds_args`) and the perform checks its arguments. Migration monitor.
//~ ERROR R-Migrate @11
struct A: forget affine { v: Int }
effect T { tail op t(r: &Int) -> Int; }
handler H for T shared { tail t(r: &Int) { with io = WorkStealing { io.readable() }; *r } }
fn main() -> Int {
    with h = H {
        let a = A { v: 1 };
        h.t(&a.v)
    }
}
