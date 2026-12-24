// corpus.md §5.L.4 A-loan-element-of-result ✅ R-loan-element-of-result's neighbour: the element is read before the write, or the slice is taken of a field written out, or reborrowed out of one, and another is written
//~ OUTCOME value 10
struct C: forget { t: Array[2] Int, u: Int }
fn all(c: &C) -> &Slice Int { array_view(&(*c).t) }
fn at(v: &Slice Int, i: usize) -> &{v[i]} Int requires i < v.len { unsafe { ptr_ref(ptr_offset(slice_ptr(v), i)) } }
struct It: forget { s: &mut Slice Int, i: usize }
fn at_mut(v: &mut Slice Int, i: usize) -> &mut {v[i]} Int requires i < v.len { unsafe { ptr_mut(ptr_offset(slice_ptr(v), i)) } }
fn next(it: &mut It) -> Int {
    let i = it.i;
    let s = &mut *it.s;
    if i < s.len { let p = at_mut(s, i); it.i = i +% 1usize; *p = 4; *p } else { 0 }
}

fn main() -> Int {
    let c = C { t: [1, 2], u: 0 };
    let v = all(&c);
    let a = if 0usize < v.len { let p = at(v, 0usize); let n = *p; c.t = [3, 4]; n } else { 0 };
    let w = array_view(&c.t);
    let b = if 0usize < w.len { let p = at(w, 0usize); c.u = 2; *p } else { 0 };
    let g = [0, 0];
    let it = It { s: array_view_mut(&mut g), i: 0usize };
    a +% b +% c.u +% next(&mut it)
}
