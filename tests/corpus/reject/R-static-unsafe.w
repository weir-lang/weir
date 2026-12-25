// corpus.md §5.V R-static-unsafe ❌ R-UnsafeScope, W-Type: the address of a `static` is safe to take and what is there is reached only in `unsafe`, an `Atomic` too; `ptr_cast` takes a `Ptr[foreign] T` alone
// No row says that two calls share `n`, so the `unsafe` block does (R-NoAmbient). Unchecked, `ptr_read` of the slot cast to another type finds none in the interpreter.
//~ ERROR R-UnsafeScope @8
//~ ERROR W-Type @11
//~ UNCHECKED violation raw
static n: Atomic[u64];
static m: u64;
fn next() -> u64 { let c = ptr_ref(n()); fetch_add(c, 1u64, SeqCst) }
fn cast[a: Alloc[heap]]() -> Unit {
    let p = alloc_raw<u64>[a](1usize);
    let q = ptr_cast<u32>(p);
    unsafe { free_raw[a](p, 1usize) }
}
fn main[a: Alloc[heap]]() -> Int { cast[a](); from<u32, Int>(unsafe { ptr_read(ptr_cast<u32>(m())) }) }
