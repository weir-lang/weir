struct R: forget { d: Ptr[heap] Int }
pub fn put(v: &mut R, i: usize) -> Unit { i = i +% 1usize; unsafe { ptr_write(ptr_offset(v.d, i), 1) } }
fn main() -> Int { 0 }
