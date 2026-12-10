// corpus.md §5.O.5 A-migrate-borrow-param-read-before ✅ As R-migrate-borrow-param-referent where `wait` is `{ let x = *r; io.readable(); x }`

// only a copy is held across the migration, so `wait` does not hold `r`'s referent and the call is not constrained. Value 1.
//~ OUTCOME value 1
struct A: forget affine { v: Int }
fn wait[io: Io](r: &Int) -> Int { let x = *r; io.readable(); x }
fn main() -> Int {
    with io = WorkStealing {
        let a = A { v: 1 };
        wait[io](&a.v)
    }
}
