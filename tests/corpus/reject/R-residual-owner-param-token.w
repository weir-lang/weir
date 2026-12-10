// corpus.md §5.K.203 R-residual-owner-param-token ❌ R-Residual, R-BoundSupply: an arena a function is handed allocates through a backing out of view, so its `alloc` token charges `Alloc`, which `names only {Free}` excludes
// (kills `src/check/calls.rs:678:17: replace == with != in Checker<'p>::region_cap`; decision 6260) `rt_a` is handed the arena `s`, so `new[s.alloc]` runs a backing its caller chose: the region token `s.alloc` charges `Alloc` where it is used (R-Owner clause 7, `owner_charge`), which `names only {Free}` excludes. The arena's release where `rt_a` ends runs that backing too, which a limit admitting `Free` but not `Alloc` does not hold: R-BoundSupply at the call (decision 6301).
//~ ERROR R-Residual @8
//~ ERROR R-BoundSupply @11
//~ UNCHECKED violation effect-row
struct V: forget { x: Int }
fn rt_a(s: Arena) -> Int within names only {Free} {
    with s { let v = new[s.alloc] V { x: 2 }; let r = v.x; forget v; r }
}
fn main[al: Alloc]() -> Int {
    rt_a(arena[al]())
}
