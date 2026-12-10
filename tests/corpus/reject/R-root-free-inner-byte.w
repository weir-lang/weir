// corpus.md §5.K.51 R-root-free-inner-byte ❌ W-Type: an unrelated `let`; unchecked, the root's `free` is handed byte 8 of a block it handed out
// (kills `root_storage_op`'s `!root || index != 0 || raw.region != region`)
//~ ERROR W-Type @6
//~ UNCHECKED violation raw
fn main[al: Alloc]() -> Int {
    let bad: Bool = 1;
    let m = al.alloc(unsafe { layout_array<u8>(16usize) });
    let p = unsafe { mem_into_ptr(m) };
    al.free(unsafe { mem_from_ptr(ptr_offset(p, 8usize), 8usize) });
    1
}
