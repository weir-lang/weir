// corpus.md §5.E R-rt-owner-token-root ❌ R-BoundSupply: an arena's `alloc` over the root `Alloc` is supplied to a `realtime` function
// `a.alloc` refills through its backing, `main`'s root `Alloc`, whose clause row is `{heap, block, halt}`. The owner's capability had an empty clause row (its backing's row charged where the arena was made, R-Owner clause 7), so R-BoundSupply admitted it and `effect-row` fired at the arena's first chunk inside `start`. Its clause row is now closed over its backing's atom and row, as a handler instance's over its Δ_inst (R-BoundSupply clause 3, decision 5860). A-rt-owner-token-fixedbuffer is its accepted neighbour.
//~ ERROR R-BoundSupply @14
//~ UNCHECKED violation effect-row
struct Voice: destruct { pitch: Int }
fn start[al: Alloc]() -> Int within realtime {
    let v = new[al] Voice { pitch: 440 };
    let t = v.pitch;
    destroy v;
    t
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a { start[a.alloc]() }
}
//| fn start() -> Int within realtime with Alloc {
//|     let v = new Voice { pitch: 440 };
//|     v.pitch
//| }
//|
//| fn main() -> Int with Alloc {
//|     let a = arena();
//|     with a { start() }
//| }
