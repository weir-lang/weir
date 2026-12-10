// corpus.md §5.K.33 R-region-type-param-as-region ❌ W-Name: a type parameter does not name a region: `Free[T]` and `Box[T] N` with `T: copy`
// (kills `src/check/handlers.rs:572:32: delete ! in Checker<'p>::check_with`) A region position naming a type parameter is W-Name (hole, found by this mutation pass: the handler was accepted, its field fixed `T` to `heap`, and `finally` reclaimed the heap box with the arena's `Free`, an ambient-monitor violation in a checked run). The mutant lets the capability fix `T` too, adding W-Type at the `with`.
//~ ERROR W-Name @7
//~ UNCHECKED violation ambient
struct N: forget { x: Int }
effect E { tail op get() -> Int; }
handler H<T: copy>[f: Free[T]](b: Box[T] N) for E {
    tail get() { self.b.x }
    finally { let b = self.b; destroy b }
}
fn main[al: Alloc]() -> Int {
    let c = arena[al]();
    with h = H<Int>[c.free](new[al] N { x: 1 }) { h.get() }
}
