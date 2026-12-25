struct R: forget { d: Ptr[heap] Int }
pub fn f(v: &mut R, i: usize, p: Ptr[heap] Int) -> Unit { unsafe { ptr_write(ptr_offset(v.d, i), 1); let r = ptr_mut(p); *r = 2 } }
fn main() -> Int { 0 }
