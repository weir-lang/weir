// corpus.md §5.D A-unbox-glue-not-run ✅ `unbox` releases the block through the `Free` it is given without running the payload's drop glue, which runs once, at the caller's later `destroy` (trace `alloc, free, drop`; value 7)

// The payload `S` has a destructor. `unbox[f](b)` moves it out, then frees the block through `f` (the user clause logs `free`); the destructor runs only at `destroy s` (R-DropRow, W-ExplicitDrop).
//~ OUTCOME value 7
//~ TRACE alloc, free, drop
struct S: destruct { x: Int } drop { event("drop") }
handler MyAlloc[up: Alloc] for Alloc region up { fallible alloc(l: Layout) { event("alloc"); up.alloc(l) } tail free(p: Mem[_]) { event("free"); up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[alloc: Alloc]() -> Int {
    with a = MyAlloc[alloc] {
        let b = new[a] S { x: 7 };
        let s = unbox[a](b);
        let v = s.x;
        destroy s;
        v
    }
}
//| with a = MyAlloc[alloc] { let s = Box::into_inner[a](Box::new[a](S { x: 7 })); s.x }
