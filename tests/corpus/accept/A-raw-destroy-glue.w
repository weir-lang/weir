// corpus.md §5.W.2 A-raw-destroy-glue ✅ R-UnsafeScope, R-DropRow, R-UnsafeOpaque

// A `destruct` struct whose drop glue performs `tick` through a capability: written into a slot, `destroy_raw` runs the glue (the handler traces `tick`), then `free_raw` returns the storage. Value 7.
//~ OUTCOME value 7
//~ TRACE tick
effect Tick { tail op tick(n: Int) -> Unit; }
handler Rec for Tick { tail tick(n: Int) { event("tick") } }
struct D: destruct { v: Int } drop[t: Tick] { t.tick(self.v) }
fn main[al: Alloc, f: Free]() -> Int {
    let p = alloc_raw<D>[al](1usize);
    with t = Rec {
        unsafe {
            ptr_write(p, D { v: 7 });
            destroy_raw[t](p);
            free_raw[f](p, 1usize);
        };
        7
    }
}
