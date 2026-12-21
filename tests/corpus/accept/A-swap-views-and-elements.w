// corpus.md §5.O.3 A-swap-views-and-elements ✅ `swap` of two `&mut Slice u8` locals (the views themselves, sized `&mut`s) and of an array element bound to an `&mut` local with an `Int` local, in either position: each operand is what `replace`'s first is, an `&mut` place or an `&mut` local
// Neighbours: R-swap-unsized-slice (the views' referents), R-swap-operand-not-place (an element borrow's call written as an operand).
//~ OUTCOME value 51020
fn main() -> Int {
    let x = [1u8, 2u8];
    let y = [3u8, 4u8, 5u8];
    let a: &mut Slice u8 = array_view_mut(&mut x);
    let b: &mut Slice u8 = array_view_mut(&mut y);
    swap(&mut a, &mut b);
    let n = if (*a).len == 3usize { 3 } else { 0 };
    let arr = [10, 20];
    let z = 5;
    let e0 = array_mut(&mut arr, 0usize);
    swap(e0, &mut z);
    let e1 = array_mut(&mut arr, 1usize);
    swap(&mut z, e1);
    array_get(&arr, 0usize) *% 10000 +% array_get(&arr, 1usize) *% 100 +% z +% n -% 3
}
