// corpus.md §5.W.18 A-dyn-compose ✅ R-Dyn: `compose(f, g)` moves two `dyn` boxes into a third; destroying it releases all three (value 8)

// advrev2 hof/chain: the boxes in the same region are moved into the new box (R-Dyn clause 3); `destroy h` runs its release, which destroys the captured boxes and frees the block through the region's `Free`.
//~ OUTCOME value 8
fn compose[al: Alloc](f: Box[_] dyn fn(Int) -> Int, g: Box[_] dyn fn(Int) -> Int) -> Box[_] dyn fn(Int) -> Int {
    dyn[al] |x: Int| -> Int { g(f(x)) }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let h = compose[al](dyn[al] |x: Int| -> Int { x +% 1 }, dyn[al] |x: Int| -> Int { x *% 2 });
    let r = h(3);
    destroy h;
    r
}
