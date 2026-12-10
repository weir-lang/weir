// corpus.md §5.K.14 R-rc-linear-payload ❌ R-Linear, R-RegionRef: a linear payload must not sit in a heap `Rc`, which keeps cells alive through cycles and destroys nothing; the linear cell has no destructor to consume it
//~ ERROR R-RegionRef @6
//~ ERROR R-Linear @7
struct L: linear { x: Int }
fn f[al: Alloc[heap]]() -> Int {
    let c = rc[al](L { x: 1 });
    destroy[] c;
    1
}
fn main[al: Alloc[heap]]() -> Int { f[al]() }
