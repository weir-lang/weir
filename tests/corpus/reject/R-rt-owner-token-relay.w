// corpus.md §5.E R-rt-owner-token-relay ❌ R-Bound: an arena's `alloc` over the root `Alloc` reaches a `realtime` function through an unlimited one
// `mid` hands its `Alloc` to `start`, so its inferred bound holds that parameter to `realtime`'s row (R-Bound); `main` supplies `a.alloc`, whose clause row holds its backing's `{heap, block, halt}` (R-BoundSupply clause 3, decision 5860), outside that bound.
//~ ERROR R-Bound @15
//~ UNCHECKED violation effect-row
struct Voice: destruct { pitch: Int }
fn start[al: Alloc]() -> Int within realtime {
    let v = new[al] Voice { pitch: 440 };
    let t = v.pitch;
    destroy v;
    t
}
fn mid[al: Alloc]() -> Int { start[al]() }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a { mid[a.alloc]() }
}
