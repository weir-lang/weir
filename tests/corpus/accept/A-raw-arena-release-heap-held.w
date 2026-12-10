// corpus.md §5.K.28 A-raw-arena-release-heap-held ✅ R-UnsafeScope, R-DropRow, R-UnsafeOpaque

// A heap raw allocation holds a `destruct` value while an arena is released: the release concerns only the arena's storage, so the heap value is not its business (interp 5475 `==`→`!=` in raw_held would fail it). The value is destroyed by `destroy_raw` before `free_raw`, which the trace shows. Value 7.
//~ OUTCOME value 7
//~ TRACE tick
effect Tick { tail op tick(n: Int) -> Unit; }
handler Rec for Tick { tail tick(n: Int) { event("tick") } }
struct D: destruct { v: Int } drop[t: Tick] { t.tick(self.v) }
fn main[al: Alloc, f: Free]() -> Int {
    let p = alloc_raw<D>[al](1usize);
    unsafe { ptr_write(p, D { v: 7 }); };
    let s = arena[al]();
    destroy s;
    with t = Rec {
        unsafe {
            destroy_raw[t](p);
            free_raw[f](p, 1usize);
        };
        7
    }
}
