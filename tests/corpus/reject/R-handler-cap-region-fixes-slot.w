// corpus.md §5.K.33 R-handler-cap-region-fixes-slot ❌ R-Home: a handler capability `f: Free[r]` fixes region parameter `r`, so a field argument in another region is R-Home
// (kills `src/check/handlers.rs:572:40: replace || with && in Checker<'p>::check_with`, `src/check/handlers.rs:572:57: replace == with != in Checker<'p>::check_with`) `H[c.free]` fixes `r` to the arena `c` through the capability (R-Home), so `new[al] N` in `heap` for `b: Box[r] N` is R-Home at the `with` (W-Type before decision 3020); if the capability did not fix `r`, the field would fix it to `heap` and `finally` would reclaim a heap box with the arena's `Free` (ambient monitor).
//~ ERROR R-Home @13
//~ UNCHECKED violation region-identity
struct N: forget { x: Int }
effect E { tail op get() -> Int; }
handler H<r: region>[f: Free[r]](b: Box[r] N) for E {
    tail get() { self.b.x }
    finally { let b = self.b; destroy b }
}
fn main[al: Alloc]() -> Int {
    let c = arena[al]();
    with h = H[c.free](new[al] N { x: 1 }) { h.get() }
}
// Decision 12709: unchecked, region-identity reports the `heap` box handed for the field typed `Box[r] N`, `r` fixed to the arena, before the `ambient` reclaim the header describes.
