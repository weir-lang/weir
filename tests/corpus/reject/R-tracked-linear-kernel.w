// corpus.md §5.H.1 R-tracked-linear-kernel ❌ R-RegionRef: R-tracked-linear inside Kernel W: `alloc_ref(t, L { n: 1 })` of a linear `L`, which the release of `t` would destroy (R-RegionRef clause 3)
// Unchecked, the release destroys `L` and linear reports it. Kills the model mutant that drops `releasedPayload`'s linear check (decision 13736).
//~ ERROR R-RegionRef @8
//~ UNCHECKED violation linear
struct L: linear { n: Int }
fn main[al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let x = alloc_ref(t, L { n: 1 });
    destroy t;
    1
}
