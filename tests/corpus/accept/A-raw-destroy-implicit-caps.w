// corpus.md §5.K.29 A-raw-destroy-implicit-caps ✅ R-UnsafeScope, R-DropRow, R-UnsafeOpaque

// A `destruct` struct whose drop glue needs `tick`, destroyed by `destroy_raw(p)` with no explicit capability list inside `with t`: the glue takes `t` from the enclosing scope. Value 7. (mutant interp.rs 5769:60 `delete !`, which turns the empty list into `Some([])`.)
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
            destroy_raw(p);
            free_raw[f](p, 1usize);
        };
        7
    }
}
