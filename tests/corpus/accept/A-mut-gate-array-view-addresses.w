// corpus.md §5.K.196 A-mut-gate-array-view-addresses ✅ R-UnsafeScope: an array view's element `k` sits `k` elements past element 0, so element 1 of a `u32` array is 4 bytes on, and the paddings of elements 0 and 1 to 16-alignment differ by 4 modulo 16, wherever the array's base sits
// (kills `src/interp/raw.rs:203:42: replace + with * in M<'a, 'p, 't>::ptr_addr`, `203:42: replace + with -`, `203:46: replace * with +`, `203:46: replace * with /`, as of 84896eb4, under which the difference was 0, 12, 1 and 0. It measured element 1's own padding until decision 4762: where a stack array sits past its alignment is the implementation's, and native put it elsewhere.)
//~ OUTCOME value 4
fn main[pn: Panic]() -> usize {
    let a: Array[4] u32 = array_repeat(0u32, 4usize);
    let p = slice_ptr(array_view(&a));
    let q = ptr_offset(p, 1usize);
    let d = ptr_align_offset(p, 16usize) +% 16usize -% ptr_align_offset(q, 16usize);
    rem[pn](d, 16usize)
}
