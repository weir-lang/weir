// corpus.md §5.D.2 R-arc-linear-payload ❌ R-RegionRef, R-Linear: a linear payload must not sit in a heap `Arc` (R-RegionRef clause 10; decision 777)
// As R-rc-linear-payload: the cell has no destructor to consume it. Unchecked, the linear monitor fires at the destroy.
//~ ERROR R-RegionRef @8
//~ ERROR R-Linear @9
//~ UNCHECKED violation linear
struct L: linear { x: Int }
fn f[al: Alloc[heap]]() -> Int {
    let c = arc[al](L { x: 1 });
    destroy[] c;
    1
}
fn main[al: Alloc[heap]]() -> Int { f[al]() }
