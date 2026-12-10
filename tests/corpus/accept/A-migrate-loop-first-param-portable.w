// corpus.md §5.O.5 A-migrate-loop-first-param-portable ✅ As R-migrate-loop-first-param-referent with `A` not `affine`

// Value 1. `spin` holds its referent across the migration, which is portable here.
//~ OUTCOME value 1
struct A: forget { v: Int }
fn spin[io: Io](r: &Int, n: Int) -> Int {
    loop {
        let v = *r;
        if n > 0 { return v } else { () };
        io.readable();
        n = n +% 1;
    }
}
fn main() -> Int {
    with io = WorkStealing {
        let a = A { v: 1 };
        spin[io](&a.v, 0)
    }
}
