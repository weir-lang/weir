// corpus.md §5.O.5 A-migrate-borrow-param-portable ✅ As R-migrate-borrow-param-referent with `A` not `affine`

// Value 1. As R-migrate-borrow-param-referent with the argument pointing into a portable struct.
//~ OUTCOME value 1
struct A: forget { v: Int }
fn wait[io: Io](r: &Int) -> Int { io.readable(); *r }
fn main() -> Int {
    with io = WorkStealing {
        let a = A { v: 1 };
        wait[io](&a.v)
    }
}
