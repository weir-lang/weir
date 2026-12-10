// corpus.md §5.T R-migrate-match-payload-borrow ❌ R-ShapeStable, R-Migrate
//~ ERROR R-Migrate @10
//~ ERROR R-ShapeStable @10
//~ UNCHECKED violation migration
struct P: forget { v: Int }
enum E: forget { S(P), N }
fn main[alloc: Alloc, fr: Free]() -> Int {
    let c = rc[alloc](S(P { v: 1 }));
    with io = WorkStealing {
        let v = match &(*c) { S(p) => { io.readable() on_abort { destroy c }; p.v }, N => 0 }; destroy c; v
    }
}
