// corpus.md §5.O.5 R-migrate-borrow-into-rc ❌ R-Migrate

// Portability was decided by type (`local_portable`, `Index::portable`), so `r: &Int` was portable although it points into an `Rc` (§8.12). A value is now portable only if its type is and every node its origins reach is (`Checker::migrate_held`, `non_portable_dep`). Migration monitor. Variant: a borrow into an `affine` struct (the same check). `r: &Int` is portable by type, but it points into an `Rc`, which the task carries to another thread.
//~ ERROR R-Migrate @11
//~ UNCHECKED violation migration
struct P: forget { v: Int }
fn main[alloc: Alloc, fr: Free]() -> Int {
    with io = WorkStealing {
        let c = rc[alloc](P { v: 1 });
        let r = &(*c).v;
        io.readable() on_abort { destroy c };
        let x = *r;
        destroy c;
        x
    }
}
//| struct P: forget { v: Int }
//| fn main[alloc: Alloc, fr: Free]() -> Int {
//|     with io = WorkStealing {
//|         let c = rc[alloc](P { v: 1 });
//|         let r = &(*c).v;
//|         io.readable() on_abort { destroy c };
//|         let x = *r;
//|         destroy c;
//|         x
//|     }
//| }
