// corpus.md §5.K.200 R-ptr-foreign-destroy-loop ❌ R-UnsafeScope: `destroy_raw` is `unsafe`; unchecked, a counted `for` destroying a `Ptr[foreign]`'s slots fires the `raw` monitor at the first, since the interpreter holds no memory C owns (R-Provenance clause 4): the one-unit destroy loop (decision 4541) takes only storage the interpreter holds
// (decision 5095; kills `src/interp/raw.rs:42:5: replace backed -> bool with true` and `42:11: replace < with <= in backed`, as of 7ff68178, under which the destroy loop read the foreign pointer's allocation as interpreter storage and the run panicked indexing it)
//~ ERROR R-UnsafeScope @7
//~ UNCHECKED violation raw
fn main() -> Int {
    let p: Ptr[foreign] u8 = ptr_from_addr<u8>(4096usize);
    for i in 0usize..2usize { destroy_raw(ptr_offset(p, i)) };
    0
}
