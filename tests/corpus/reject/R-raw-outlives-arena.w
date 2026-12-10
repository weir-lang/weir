// corpus.md §5.W.2 R-raw-outlives-arena ❌ R-Escape
// A pointer into an arena escapes the block that destroys the arena, then is used: R-Escape at the escape. Unchecked, the arena's release freed its raw storage, so the access fires `raw`.
//~ ERROR R-Escape @10
//~ UNCHECKED violation raw
fn main[al: Alloc]() -> Int {
    let p = {
        let s = arena[al]();
        let q = with s { alloc_raw<Int>[s.alloc](1usize) };
        destroy s;
        q
    };
    unsafe { ptr_write(p, 1); ptr_read(p) }
}
