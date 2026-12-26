// corpus.md §5.K.208 A-typebound-pointer-from-a-shared-view-of-a-mut-slice ✅ R-TypeBound: `slice_ptr(&*s)` answers a pointer into what `s` borrows, which the caller owns: a value stored there needs nothing of `dest`'s region
// Found by breaking the self-hosted check: with a mutant of `note_store` (slots.weir) it told otherwise, and no other case showed it.
//~ OUTCOME value 0
struct P: forget {}
fn put<T, r: region>(s: &mut Slice T, dest: Ptr[r] T, x: T) -> Unit {
    let p: Ptr[r] T = slice_ptr(&*s);
    unsafe { ptr_write(p, x) }
}
fn store<r: region>(s: &mut Slice Box[heap] P, dest: Ptr[r] Box[heap] P, x: Box[heap] P) -> Unit {
    put<Box[heap] P>(s, dest, x)
}
fn main() -> Int { 0 }
