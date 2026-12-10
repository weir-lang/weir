// corpus.md §5.V R-migrate-generic-portable-borrow ❌ R-Migrate
// `fn hold<T: portable>[io: Io](x: T) -> T { io.readable(); x }` exports `holds_params` for `x` because `T` may carry a borrow; calling `hold<&Int>[io](&(*c).v)` where `c: Rc[P]` is rejected at the call (R-Migrate; migration monitor).
//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
struct P: forget { v: Int }
fn hold<T: copy portable>[io: Io](x: T) -> T { io.readable(); x }
fn main[alloc: Alloc, fr: Free]() -> Int {
    with io = WorkStealing {
        let c = rc[alloc](P { v: 7 });
        let r = hold<&Int>[io](&(*c).v) on_abort { destroy c };
        let v = *r; destroy c; v
    }
}
