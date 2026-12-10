// corpus.md §5.K.196 A-mut-gate-destroy-loop-shape ✅ R-UnsafeScope: a counted `for` runs at one unit of fuel only when its body is `destroy_raw(ptr_offset(p, i))`, `i` its binder (decision 4541): a body passing `ptr_offset(p, i)` to another function runs it per slot (trace `seven, seven`), and `destroy_raw(ptr_offset(p, 0usize))` destroys slot 0, not the binder's (value 0)
// (kills `src/interp/raw.rs:939:20: replace match guard Builtin::from_name(callee) == Some(Builtin::Raw(op)) with true in M<'a, 'p, 't>::scalar_destroy_loop`, `959:20: replace || with && in M<'a, 'p, 't>::scalar_destroy_loop`, as of 84896eb4, under which `show`'s loop destroyed both slots, so the explicit `destroy_raw(p)` met an uninitialised slot, and the fixed-index loop destroyed slot 1, which the explicit `destroy_raw` met again: `violation[raw]`)
//~ OUTCOME value 0
//~ TRACE seven, seven
fn show(q: Ptr[heap] u8) -> Unit { if unsafe { ptr_read(q) } == 7u8 { event("seven") } else { event("other") } }
fn main[al: Alloc, fr: Free]() -> Int {
    let p = alloc_raw<u8>[al](2usize);
    unsafe { ptr_write(p, 7u8); ptr_write(ptr_offset(p, 1usize), 7u8) };
    for i in 0usize..2usize { show(ptr_offset(p, i)) };
    unsafe {
        destroy_raw(p);
        destroy_raw(ptr_offset(p, 1usize));
        free_raw[fr](p, 2usize)
    };
    let q = alloc_raw<u8>[al](2usize);
    unsafe { ptr_write(q, 1u8); ptr_write(ptr_offset(q, 1usize), 2u8) };
    unsafe {
        for i in 1usize..2usize { destroy_raw(ptr_offset(q, 0usize)) };
        destroy_raw(ptr_offset(q, 1usize));
        free_raw[fr](q, 2usize)
    };
    0
}
