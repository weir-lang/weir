// corpus.md §5.D A-arena-peer-borrow-store ✅ value 2: a value in a plain arena handed, through its handle, a borrow of a value allocated after it (decision 12630)
// An arena runs no glue at its release (R-RegionRef clause 1), so R-RegionRef clause 3's refusal of a borrow of the region's own storage is a tracked region's alone.
//~ OUTCOME value 2
struct Leaf: forget { d: u8 }
struct W: forget { p: &Leaf }
fn main[al: Alloc]() -> u8 {
    let z = Leaf { d: 1u8 };
    let a = arena[al]();
    let w = alloc_ref(a, W { p: &z });
    let b = alloc_ref(a, Leaf { d: 2u8 });
    w.p = &*b;
    w.p.d
}
