// corpus.md §5.D.1 A-region-write-local-borrow ✅ R-Spawn
// With no child running, writing through a `Ref` while a local borrows a handle into the same region is an ordinary write: only a live cross-thread child that reaches the region's handles makes it R-Spawn (decision 233).
//~ OUTCOME value 4
//~ TRACE
struct Node: forget copy { v: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    let br = &r;
    r.v = 3;
    let s = *br;
    s.v +% 1
}
