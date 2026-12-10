// corpus.md §5.K.153 R-realloc-raw-opaque ❌ R-UnsafeOpaque: `realloc_raw` of a pointer to a closure, handed in as a parameter: moving the slots copies the closure value, which `unsafe` code must never do
// (kills `src/check/raw.rs:188:23: replace == with != in Checker<'p>::check_raw`) Decision 1420: `realloc_raw` moves its slots as `ptr_copy` does, so it checks R-UnsafeOpaque on `T` as `ptr_copy` does; `alloc_raw`'s own check never ran on a pointer that came in as an argument, and `resize_raw`, which moves nothing, checks none (under the mutant it checks `resize_raw`'s and not this).
//~ ERROR R-UnsafeOpaque @5
fn grow[al: Alloc[heap]](p: Ptr[heap] fn(Int) -> Int) -> Ptr[heap] fn(Int) -> Int {
    unsafe { realloc_raw[al](p, 1usize, 2usize) }
}
fn main() -> Int { 0 }
