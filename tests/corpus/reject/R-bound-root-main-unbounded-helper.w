// corpus.md §5.J R-bound-root-main-unbounded-helper ❌ R-BoundSupply: `main` within `realtime` hands its root `Alloc` to an unlimited helper that allocates
// `start` is unlimited, so the call hands it nothing a limit holds; `main`'s residual has `Alloc`, which open names admit. Only the root's supply of `al` to `main` holds the row `{heap, block, halt}`. Unchecked, `effect-row` fires at the allocation in `start`, inside `main`'s extent (BoundHunt m12).
//~ ERROR R-BoundSupply @7
//~ UNCHECKED violation effect-row
struct V: forget { x: Int }
fn start[al: Alloc]() -> Int { let v = new[al] V { x: 440 }; let r = v.x; forget v; r }
fn main[al: Alloc]() -> Int within realtime { start[al]() }
//| fn main() -> Int within realtime with Alloc { start() }
