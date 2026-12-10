// corpus.md §5.O.3 R-arena-stores-other-box ❌ R-RegionRef

// As R-arena-stores-box with the box allocated in another arena `b`, released while the stored box is owned. Region-liveness monitor.
//~ ERROR R-RegionRef @10
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let r = with b { alloc_ref(a, new[b.alloc] P { x: 1 }) };
    r.x
}
