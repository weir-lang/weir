// corpus.md §5.E R-owner-token-names-ground ❌ R-BoundSupply: an arena's `alloc` over the root `Alloc` is supplied to a function within `names only {Alloc} ground {}`
// The limit's names admit `Alloc`, its ground nothing: `a.alloc`'s clause row holds its backing's `{heap, block, halt}` (R-BoundSupply clause 3, decision 5860).
//~ ERROR R-BoundSupply @14
//~ UNCHECKED violation effect-row
struct Voice: destruct { pitch: Int }
fn start[al: Alloc]() -> Int within names only {Alloc} ground {} {
    let v = new[al] Voice { pitch: 440 };
    let t = v.pitch;
    destroy v;
    t
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a { start[a.alloc]() }
}
