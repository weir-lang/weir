// corpus.md §5.J R-bound-root-main-alloc ❌ R-BoundSupply: `main` within `realtime` allocates on the root `Alloc` the root supplies it
// The root supplies `main`'s capabilities, so it is their caller: the root `Alloc`'s clause row `{heap, block, halt}` (effect-bounds.md §4.4) is held to `main`'s limit at the capability, as R-BoundSupply holds a capability any caller hands a limited callee. `realtime`'s names are open, so declaring `al: Alloc` is no R-Residual. Unchecked, `effect-row` charges the root heap at the allocation (hole found by review, BoundHunt m01).
//~ ERROR R-BoundSupply @6
//~ UNCHECKED violation effect-row
struct V: forget { x: Int }
fn main[al: Alloc]() -> Int within realtime { let v = new[al] V { x: 440 }; let r = v.x; forget v; r }
//| fn main() -> Int within realtime with Alloc { let v = Box::new(3); let r = *v; r }
