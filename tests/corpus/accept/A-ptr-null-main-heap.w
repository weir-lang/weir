// corpus.md §5.V A-ptr-null-main-heap ✅ R-Provenance: in `main` an unannotated `ptr_null<Int>()` is a `Ptr[heap] Int`, the region a written `_` names there, so it joins an `alloc_raw` pointer of the root `Alloc` in one `if` (decision 5106)
// With no expected type the null pointer takes the unit's ambient region (R-Provenance clause 2: it reaches no storage, so any region is sound), and in `main` the ambient region `_` is `heap` (decision 203). It once took the bare `_`, which the `if` told apart from `heap` (W-Type), and an inferred `let` type written back did not check.
//~ OUTCOME value 1
fn main[al: Alloc, fr: Free]() -> Int {
    let z = ptr_null<Int>();
    let p = alloc_raw<Int>[al](1usize);
    let w: Ptr[heap] Int = if ptr_is_null(p) { p } else { z };
    let n = if ptr_is_null(w) { 1 } else { 0 };
    unsafe { free_raw[fr](p, 1usize) };
    n
}
