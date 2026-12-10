// corpus.md §5.K.51 R-layout-int-size ❌ W-Type: a `Layout` whose size is an `Int`; unchecked, the root reads it as its number and hands out a block, which is then freed twice
// (kills `layout_of_value`'s `Int` arm)
//~ ERROR W-Type @7
//~ UNCHECKED violation raw
fn main[al: Alloc]() -> Int {
    let n = 16;
    let m = al.alloc(unsafe { Layout { size: n, align: 8usize } });
    let p = unsafe { mem_into_ptr(m) };
    al.free(unsafe { mem_from_ptr(p, 16usize) });
    al.free(unsafe { mem_from_ptr(p, 16usize) });
    1
}
