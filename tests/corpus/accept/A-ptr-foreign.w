// corpus.md §5.V A-ptr-foreign ✅ R-Provenance: `Ptr[foreign] T` names memory no Weir region owns; safe code makes one from an address (`ptr_from_addr`), offsets and passes it, tests it for null, reads its alignment and keeps it in an atomic cell, since none of these reaches through it
// Address 0 is the null pointer. A foreign pointer is a `Ptr` like any other to the checker, its region `foreign` admitted in any signature, and the interpreter keeps it as an opaque handle (R-Provenance clause 4): what reaches through it is `unsafe` and, unrun here, would be a `raw` violation under `weir run` (R-ptr-foreign-region).
//~ OUTCOME value 1600
fn step(p: Ptr[foreign] u8, n: usize) -> Ptr[foreign] u8 { ptr_offset(p, n) }
fn main() -> Int {
    let p = ptr_from_addr<u8>(4096usize);
    let q = step(p, 2usize);
    let z: Ptr[foreign] u8 = ptr_from_addr<u8>(0usize);
    let cell = atomic<Ptr[foreign] u8>(q);
    let back = atomic_load<Ptr[foreign] u8>(&cell, SeqCst);
    let pad = wrap<usize, Int>(ptr_align_offset(back, 8usize));
    let nulls = (if ptr_is_null(z) { 1 } else { 0 }) +% (if ptr_is_null(p) { 10 } else { 0 });
    nulls *% 1000 +% pad *% 100 +% wrap<usize, Int>(ptr_tag_of(back))
}
