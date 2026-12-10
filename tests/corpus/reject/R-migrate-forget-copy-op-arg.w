// corpus.md §5.O.5 R-migrate-forget-copy-op-arg ❌ R-Migrate

// As R-migrate-borrow-op-arg with `forget r;` first: forgetting a copy value takes a copy and `r` stays readable (decision 124), so the clause still holds its perform-site frame across the migration (decision 276). Migration monitor.
//~ ERROR R-Migrate @11
struct A: forget affine { v: Int }
effect T { tail op t(r: &Int) -> Int; }
handler H for T shared { tail t(r: &Int) { forget r; with io = WorkStealing { io.readable() }; *r } }
fn main() -> Int {
    with h = H {
        let a = A { v: 1 };
        h.t(&a.v)
    }
}
