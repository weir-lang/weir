// corpus.md §5.K.30 R-slice-ptr-not-slice ❌ W-Type: `slice_ptr` of a value that is not a slice borrow
// `slice_ptr` takes a `&Slice[r] T` or `&mut Slice[r] T`; an integer is neither.
//~ ERROR W-Type @6
fn main() -> Int {
    let x: Int = 3;
    let p = unsafe { slice_ptr(x) };
    0
}
