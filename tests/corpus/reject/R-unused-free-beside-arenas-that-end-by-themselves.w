// corpus.md §5.K.208 R-unused-free-beside-arenas-that-end-by-themselves ❌ R-UnusedCap: a tracked arena gives its chunks back to the `Alloc` it was made with, and `B`'s drop asks for nothing: no `destroy` here uses `fr`
// Found by breaking the self-hosted check: with a mutant of `taken` (unused.weir) it told otherwise, and no other case showed it.
//~ ERROR R-UnusedCap @6
//~ UNCHECKED outcome
struct B: destruct { x: Int } drop {}
fn main[al: Alloc, fr: Free]() -> Unit {
    let t = tracked_arena[al]();
    let u = tracked_arena[al]();
    let z = alloc_ref(u, B { x: 2 });
    destroy t;
    destroy u
}
