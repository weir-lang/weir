// corpus.md §5.K.196 A-mut-gate-array-repeat-layout ✅ R-Array: an `array_repeat` array of `u8` lays its elements out a byte apart, as a literal's: its view's element 1 sits one byte past element 0, so their paddings to 8-alignment differ by 1 modulo 8, wherever the array's base sits
// (kills `src/check/types.rs:46:9: delete match arm ExprKind::Call{callee, ..} in makes_array` and `src/check/types.rs:47:40: replace == with != in makes_array`, as of 84896eb4, under which the check recorded no element type for the call, the run laid each element out as a word, and the difference was 0. It measured the base's own padding until decision 4762: where a stack array sits past its alignment is the implementation's, and native put it elsewhere.) Value 1.
//~ OUTCOME value 1
fn main[pn: Panic]() -> Int {
    let a: Array[4] u8 = array_repeat(7u8, 4usize);
    let p = slice_ptr(array_view(&a));
    let q = ptr_offset(p, 1usize);
    let d = ptr_align_offset(p, 8usize) +% 8usize -% ptr_align_offset(q, 8usize);
    wrap<usize, Int>(rem[pn](d, 8usize))
}
