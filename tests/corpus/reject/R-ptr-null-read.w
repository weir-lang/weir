// corpus.md §5.V R-ptr-null-read ❌ R-Linear: `k` is never consumed; unchecked, a `ptr_read` of `ptr_null`'s pointer, offset or not, fires the `raw` monitor: it has no provenance (R-Provenance clause 2, decision 2002)
// `ptr_offset` of a pointer with no provenance keeps none: arithmetic never gives a pointer an allocation it did not come from.
//~ ERROR R-Linear @7
//~ UNCHECKED violation raw
struct K: linear {}
fn main() -> Int {
    let k = K {};
    let p = ptr_offset(ptr_null<Int>(), 1usize);
    unsafe { ptr_read(p) }
}
