// corpus.md §5.T R-migrate-enum-rc-variant ❌ R-Migrate
//~ ERROR R-Migrate @8
//~ UNCHECKED violation migration
enum Val: destruct { Shared(Rc[heap] Int), Empty }
fn main[alloc: Alloc, fr: Free]() -> Int {
    let v = Shared(rc[alloc](5));
    with io = WorkStealing {
        io.readable() on_abort { match v { Shared(r) => destroy r, Empty => () } };
        match v { Shared(r) => { let x = *r; destroy r; x }, Empty => 0 }
    }
}
