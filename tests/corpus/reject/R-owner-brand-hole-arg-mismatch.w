// corpus.md §5.K.55 R-owner-brand-hole-arg-mismatch ❌ W-Type: a brand hole `&mut Pool` given an `Int` argument
// `id<&mut Pool>(5)`: the hole's argument has another head, so `filled` leaves the type argument as written and the argument is W-Type. (kills `src/check/calls.rs:317:14: replace match guard t.same_head(arg) && !matches!(t, Ty::Owner(..)) with true in filled`, `src/check/calls.rs:317:31: replace && with || in filled`)
//~ ERROR W-Type @6
fn id<T>(x: T) -> T { x }
fn main() -> Int {
    let m = id<&mut Pool>(5);
    0
}
