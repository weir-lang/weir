// corpus.md §5.D A-tracked-peer-store-glue-blind ✅ value 2: a value with no glue in a tracked region handed, through its handle, a borrow of a peer allocated after it (decision 12630)
// R-RegionRef clause 3 refuses a borrow of `t`'s storage only where glue that can see it runs on the value it is stored into: `W` has none, and glue reading `W`'s borrow from elsewhere would hold a borrow of `t`'s storage too, refused where it is stored.
//~ OUTCOME value 2
struct Leaf: destruct { d: u8 } drop { event("leaf") }
struct W: forget { p: &Leaf }
fn main[al: Alloc]() -> u8 {
    let z = Leaf { d: 1u8 };
    let t = tracked_arena[al]();
    let w = alloc_ref(t, W { p: &z });
    let b = alloc_ref(t, Leaf { d: 2u8 });
    w.p = &*b;
    let v = w.p.d;
    destroy t;
    destroy z;
    v
}
