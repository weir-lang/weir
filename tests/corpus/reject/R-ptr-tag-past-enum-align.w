// corpus.md §5.V R-ptr-tag-past-enum-align ❌ R-Linear: `k` is never consumed; unchecked, `ptr_tag(p, 32)` on a pointer to an enum whose payload holds a `Simd[8] f32` fires the `raw` monitor: the enum is aligned to its most aligned payload field, 32, so only the bits below 32 are free (decision 3873)
// `W`'s payload starts at offset 32 and `W` is 32-aligned, so tagging 16 (`ptr_tag(p, 16usize)`) keeps the pointer, which an enum laid out 8-aligned (before decision 3873) would have refused; 32 is the first bit a `W` slot's address may have set.
//~ ERROR R-Linear @8
//~ UNCHECKED violation raw
struct K: linear {}
enum W: forget copy { V(u8, Simd[8] f32), N(u8) }
fn main[al: Alloc, fr: Free]() -> Int {
    let k = K {};
    let p = alloc_raw<W>[al](1usize);
    let q = unsafe { ptr_tag(p, 16usize) };
    let r = unsafe { ptr_tag(p, 32usize) };
    unsafe { free_raw[fr](p, 1usize) };
    0
}
