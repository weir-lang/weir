// corpus.md §5.D.1 R-pool-owner-not-destroyed ❌ W-ExplicitDrop
// A `Pool` region owner is `destruct`: leaving scope without `destroy p` drops the nodes still live in `p` without running their destructors and is rejected by W-ExplicitDrop (`UNCHECKED violation explicit-drop`).
//~ ERROR W-ExplicitDrop @12
//~ UNCHECKED violation explicit-drop
struct Noisy: destruct { v: Int } drop { event("noisy") }
struct Wrap<T>: forget { x: T }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let _oa = Some<Arena>(a);
    let p = pool[al]();
    let _g = gen_new(p, Noisy { v: 1 });
    let _w = Wrap<Pool[Noisy]> { x: p };
    0
}
