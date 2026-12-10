// corpus.md §5.D.2 R-arc-holds-owner ❌ R-RegionRef: a heap `Arc` of a struct holding a tracked owner (R-RegionRef clause 10; decision 777)
// A heap cell may sit in a never-destroyed cycle, so its payload must not hold a region owner. Unchecked, this run is acyclic and silent: static only (as R-rc-holds-owner-generic-boxed-answer).
//~ ERROR R-RegionRef @7
struct H: destruct { t: Tracked[Int] }
fn main[al: Alloc]() -> Int {
    let h = H { t: tracked_arena[al]() };
    let r = arc[al](h);
    destroy r;
    0
}
