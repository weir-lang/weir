// corpus.md §5.K.52 R-arena-struct-holds-heap-box ❌ R-RegionRef: a struct stored in an arena owns a heap box, which the arena's release never frees
// (kills `src/interp/region.rs:262:55: replace && with || in M<'a, 'p, 't>::finish_release`, `src/interp/region.rs:262:69: replace && with || in M<'a, 'p, 't>::finish_release`) Unchecked, the arena's release counts only a box in the arena, or one a cell of it points to; the struct is no cell, so the heap box is reported at the run's end instead.
//~ ERROR R-RegionRef @9
//~ UNCHECKED violation explicit-drop
struct V: forget { x: Int }
struct S: forget { b: Box[heap] V, n: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, S { b: new[al] V { x: 1 }, n: 2 });
    0
}
