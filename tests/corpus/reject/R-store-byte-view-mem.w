// corpus.md §5.K.184 R-store-byte-view-mem ❌ R-Escape: R-Store clause 4, a callee stores a `&u8` into an allocator's block, and the block is freed before the byte is read
// A block lends its bytes (`mem_ptr`), though `Mem` names none: `h` gained nothing from `&m`. Accepted at 17c1399a7.
//~ ERROR R-Escape @16
//~ UNCHECKED violation raw
struct H: forget { r: &u8 }
fn first(m: &Mem[_]) -> &u8 { unsafe { ptr_ref(mem_ptr(m)) } }
fn keep(h: &mut H, m: &Mem[_]) -> Unit { h.r = first(m); () }
fn main[al: Alloc]() -> u8 {
    let l = unsafe { layout_new(4usize, 1usize) };
    let m = al.alloc(l);
    unsafe { ptr_write(mem_ptr(&m), 9u8) };
    let z = 7u8;
    let h = H { r: &z };
    keep(&mut h, &m);
    al.free(m);
    *h.r
}
