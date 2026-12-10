// corpus.md §5.E R-rt-owner-token-pool-tracked ❌ R-BoundSupply: a pool's and a tracked arena's `alloc` over the root `Alloc` are supplied to a `realtime` function
// Every owner's `alloc` refills through its backing: its clause row holds the backing's atom and row (R-BoundSupply clause 3, decision 5860), as R-rt-owner-token-root's arena's does.
//~ ERROR R-BoundSupply @15
//~ ERROR R-BoundSupply @18
//~ UNCHECKED violation effect-row
struct Voice: destruct { pitch: Int }
fn start[al: Alloc]() -> Int within realtime {
    let v = new[al] Voice { pitch: 440 };
    let t = v.pitch;
    destroy v;
    t
}
fn main[al: Alloc]() -> Int {
    let p = pool[al]();
    let x = with p { start[p.alloc]() };
    destroy p;
    let t = tracked_arena[al]();
    let y = with t { start[t.alloc]() };
    destroy t;
    x +% y
}
