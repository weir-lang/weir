// corpus.md §5.V A-shape-element-handed-to-a-callback ✅ R-Disjoint clause 2 × R-ShapeStable: a callback handed an element of a list may change a variant behind the `&mut` it holds, not the element (decision 17131)
//~ OUTCOME value 5
struct L: forget { v: &mut Int, next: Next }
enum Next: forget { More(&mut L), End }
fn cbw(g: fn(&mut L) -> Unit, x: &mut L) -> Unit { g(x) }
fn first(q: &mut Slice L) -> &mut {q[0usize]} L requires 0usize < q.len { unsafe { ptr_mut(slice_ptr(&*q)) } }
fn f(q: &mut Slice L) -> Int { if 0usize < q.len { let x = first(q); cbw(|z: &mut L| -> Unit { *(*z).v = 5; }, &mut *x); *(*x).v } else { 0 } }
fn main() -> Int {
    let n = 0;
    let k = 1;
    let l = L { v: &mut k, next: End };
    let a = [L { v: &mut n, next: More(&mut l) }];
    f(array_view_mut(&mut a))
}
