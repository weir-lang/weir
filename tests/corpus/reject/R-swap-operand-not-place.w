// corpus.md §5.O.3 R-swap-operand-not-place ❌ W-Type: an element borrow's call `array_mut(&mut arr, 0usize)` written as `swap`'s first operand, then as its second: each operand is what `replace`'s first is, an `&mut` place or an `&mut` local, so the borrow is bound to a local first
// Neighbour: A-swap-views-and-elements binds each element borrow to an `&mut` local, as the surface's `swap(&mut a[0], &mut x)` lowers.
//~ ERROR W-Type @8
//~ ERROR W-Type @9
fn main() -> Int {
    let arr = [10, 20];
    let z = 5;
    swap(array_mut(&mut arr, 0usize), &mut z);
    swap(&mut z, array_mut(&mut arr, 1usize));
    array_get(&arr, 0usize) +% z
}
