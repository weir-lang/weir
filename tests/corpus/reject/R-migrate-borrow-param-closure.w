// corpus.md §5.O.5 R-migrate-borrow-param-closure ❌ R-Migrate

// As R-migrate-borrow-param-referent with a closure, `let f = |r: &Int| -> Int { io.readable(); *r }; f(&a.v)` (`ClosureSig::holds_params`). Migration monitor.
//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
fn main() -> Int {
    with io = WorkStealing {
        let a = A { v: 1 };
        let f = |r: &Int| -> Int { io.readable(); *r };
        f(&a.v)
    }
}
