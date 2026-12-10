// corpus.md §5.K.14 A-rc-field-free ✅ A struct's glue destroying its `Rc` field frees the cell through the `Free` of the cell's region at the destroy site, as for a box field (trace `alloc, free`)

// The last handle of `s.r` frees its cell in `home`, the heap here, so `MyFree`'s clause runs from inside `S`'s glue.
//~ OUTCOME value 1
//~ TRACE alloc, free
struct S: destruct { r: Rc[home] Int }
handler MyFree[up: Free] for Free region up { tail free(p: Mem[_]) { event("free"); up.free(p) } }
handler MyAlloc[up: Alloc] for Alloc region up { fallible alloc(l: Layout) { event("alloc"); up.alloc(l) } tail free(p: Mem[_]) { event("free"); up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[alloc: Alloc, fr: Free]() -> Int {
    with f = MyFree[fr] { with a = MyAlloc[alloc] { let s = S { r: rc[a](5) }; destroy s; 1 } }
}
