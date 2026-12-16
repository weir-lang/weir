// corpus.md §5.Z.1 A-bytes-copy-dyn-capture ✅ R-Dyn: a `dyn` literal captures a `Array[n] u8` local: it is a portable copy that reaches no handle and writes through no borrow (R-Dyn clause 3), so the box holds its bytes as they were where it was made (decision 4865; R-Dyn before it)
// `f` holds `b` with byte 0 at 7; the later write of 1 into `b` does not reach the box. Value `7 + 1 * 10` → 17.
//~ OUTCOME value 17
fn main[al: Alloc]() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    byte_set(array_view_mut(&mut b), 0usize, 7u8);
    let f = dyn[al] || -> Int { from<u8, Int>(byte_at(array_view(&b), 0usize)) };
    byte_set(array_view_mut(&mut b), 0usize, 1u8);
    let v = f() +% from<u8, Int>(byte_at(array_view(&b), 0usize)) *% 10;
    destroy f;
    v
}
