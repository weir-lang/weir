// corpus.md §5.L.2 A-box-free-clause ✅ R-DropRow

// Reclaiming a box performs `free⟨r⟩` through the innermost `Free` serving its region, so the user clause runs (trace `alloc, free`).
//~ OUTCOME value 1
//~ TRACE alloc, free
struct P: forget { x: Int }
handler MyFree[up: Free] for Free region up { tail free(p: Mem[_]) { event("free"); up.free(p) } }
handler MyAlloc[up: Alloc] for Alloc region up { fallible alloc(l: Layout) { event("alloc"); up.alloc(l) } tail free(p: Mem[_]) { event("free"); up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[alloc: Alloc, fr: Free]() -> Int {
    with f = MyFree[fr] { with a = MyAlloc[alloc] { let b = new[a] P { x: 1 }; destroy b; 1 } }
}
//| with f = MyFree[fr] { with a = MyAlloc[alloc] { let b = new[a] P { x: 1 }; destroy b; 1 } }
