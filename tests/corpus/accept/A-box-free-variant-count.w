// corpus.md §5.T A-box-free-variant-count ✅ A boxed enum variant's `alloc` is handed the enum's layout whichever variant the box holds, and `free` its block (trace `alloc, 24, free, alloc, 24, free`)

// `alloc(l)` is handed the canonical layout of the boxed type (`Index::layout`): for an enum, its largest variant's, so a box's storage does not depend on its tag (decision 451's boxed variants, decision 637); `free(m)` is handed the block alone, whose size its allocator knows (decision 653).
//~ OUTCOME value 1
//~ TRACE alloc, 24, free, alloc, 24, free
enum E: forget { V(Int, Int), W }
fn say(n: usize) -> Unit { if n == 24usize { event("24") } else { event("other") } }
handler MyFree[up: Free] for Free region up { tail free(p: Mem[_]) { event("free"); up.free(p) } }
handler MyAlloc[up: Alloc] for Alloc region up { fallible alloc(l: Layout) { event("alloc"); say(l.size); up.alloc(l) } tail free(p: Mem[_]) { event("free"); up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[alloc: Alloc, fr: Free]() -> Int {
    with f = MyFree[fr] {
        with a = MyAlloc[alloc] {
            let b = new[a] V(1, 2);
            destroy b;
            let c = new[a] W;
            destroy c;
            1
        }
    }
}
