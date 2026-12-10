// corpus.md §5.O.5 A-migrate-op-arg-portable ✅ As R-migrate-borrow-op-arg with `A` not `affine`

// Value 1. As R-migrate-borrow-op-arg with the argument pointing into a portable struct.
//~ OUTCOME value 1
struct A: forget { v: Int }
effect T { tail op t(r: &Int) -> Int; }
handler H for T shared { tail t(r: &Int) { with io = WorkStealing { io.readable() }; *r } }
fn main() -> Int {
    with h = H {
        let a = A { v: 1 };
        h.t(&a.v)
    }
}
