// corpus.md §5.K.208 R-drop-row-of-a-destructor-that-allocates-in-its-home ❌ R-DropRow: the destructor of an `R[a]` takes an `Alloc` that serves `a`, and `main` has only the heap's `al`
// Found by breaking the self-hosted check: with a mutant of `served` (droprow.weir) it told otherwise, and no other case showed it.
//~ ERROR R-DropRow @11
//~ UNCHECKED violation ambient
struct P: forget copy { x: Int }
struct R: destruct { q: Ptr[heap] P, b: Box[home] P } drop[g: Alloc[home]] {}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a {
        let s: R[a] = unsafe { R { q: alloc_raw<P>[al](0), b: new[a.alloc] P { x: 1 } } };
        destroy s;
    };
    0
}
