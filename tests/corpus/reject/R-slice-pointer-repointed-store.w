// corpus.md §5.W.4 R-slice-pointer-repointed-store ❌ R-TypeBound: a pointer once obtained from a mutable view is replaced by a pointer to other storage, whose region must be able to reclaim every new value (decision 14974)
// The pointer retains its type, not its proof that the slots were already exposed. The heap box requires the heap’s Free, not the destination region’s.
//~ ERROR R-TypeBound @11
struct P: forget { n: Int }
fn put<T, r: region>(s: &mut Slice T, dest: Ptr[r] T, x: T) -> Unit {
    let p: Ptr[r] T = slice_ptr(&*s);
    p = dest;
    unsafe { ptr_write(p, x) }
}
fn store<r: region>(s: &mut Slice Box[heap] P, dest: Ptr[r] Box[heap] P, x: Box[heap] P) -> Unit {
    put<Box[heap] P>(s, dest, x)
}
fn main() -> Int { 0 }
