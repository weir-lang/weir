// corpus.md §5.O.3 R-swap-unsized-slice ❌ W-Type: `swap` of two `&mut Slice u8` views of one length, as `swap(a, b)` and as `swap(&mut *a, &mut *b)`: `Slice T` is unsized, so it has no value to move, and `swap` exchanges two values of one sized `T` (hole, found by review)
// `swap` is two `replace`s, whose value operand `*b` of an unsized `Slice u8` is W-Move's, and a generic `fn g<T>(a: &mut T, b: &mut T)` is W-Type at `T = Slice u8` (R-UnsafeScope clause 7). Unchecked, the interpreter moves the first view's slot out and reads it moved (object-liveness); `weir build` refuses an unsized value. Neighbour: A-swap-views-and-elements swaps the two `&mut` views themselves.
//~ ERROR W-Type @7
//~ ERROR W-Type @8
//~ UNCHECKED violation object-liveness
fn g(a: &mut Slice u8, b: &mut Slice u8) -> Unit {
    swap(a, b);
    swap(&mut *a, &mut *b);
}
fn main() -> Int {
    let x = [1u8, 2u8];
    let y = [3u8, 4u8];
    g(array_view_mut(&mut x), array_view_mut(&mut y));
    let r = array_get(&x, 0usize);
    from<u8, Int>(r)
}
