// corpus.md §5.L.13 R-loc-drop-abort ❌ R-DropRow; Core W reports R-Bound

// Drop glue that may abort is reported at the perform. Core W reports R-Bound (decision 125): the glue is checked once, inference narrows the bound that would remove the error, and R-Bound is at the `destroy` (or `retire`) that supplies the capability. Drop glue that may abort is reported at the perform, not at the drop body's `{`.
//~ ERROR R-Bound @9
struct Flusher: destruct {} drop[t: Throw] {
    event("flush");
    t.throw("io")
}
fn main[t: Throw]() -> Unit { let x = Flusher {}; destroy x }
