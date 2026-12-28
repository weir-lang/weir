// corpus.md §5.S.2 R-migrate-argument-of-an-instance-of-a-generic-effect ❌ R-Migrate: `h.put` takes the type parameter of its effect, which is an `Rc` here, and suspends under a migrating executor
//~ ERROR R-Migrate @7
//~ UNCHECKED violation migration
effect E<T> { once op put(x: T) -> Int; }
handler H[fr: Free[heap]] for E<Rc[heap] Int> { once put(x: Rc[heap] Int) cont k { let v = *x; destroy x; resume k(v) } }
fn main[al: Alloc, fr: Free[heap]]() -> Int {
    with h = H[fr] { with io = WorkStealing { io.readable(); h.put(rc[al](1)) } }
}
