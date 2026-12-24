// corpus.md §5.L.4 A-loan-element-of-either ✅ R-loan-element-of-either's neighbour: the element is read before the write, or the storage written is neither, or another field is written, through the `&mut` the element's own was taken through or beside the field a call declares it lends of
//~ OUTCOME value 5
struct C: forget { t: Array[2] Int, u: Int }
fn pick(a: &C, b: &C) -> &Slice Int { if a.u < 1 { array_view(&(*a).t) } else { array_view(&(*b).t) } }
fn at(v: &Slice Int, i: usize) -> &{v[i]} Int requires i < v.len { unsafe { ptr_ref(ptr_offset(slice_ptr(v), i)) } }
fn through(c: &mut C) -> Int {
    let r = &mut *c;
    let v = array_view(&(*r).t);
    if 0usize < v.len { let p = at(v, 0usize); (*r).u = 9; *p } else { 0 }
}
fn nth(c: &C, i: usize) -> &{c.t[i]} Int requires i < 2 { unsafe { ptr_ref(ptr_offset(slice_ptr(array_view(&(*c).t)), i)) } }
fn declared() -> Int { let c = C { t: [1, 2], u: 0 }; let p = nth(&c, 0usize); c.u = 9; *p }
fn main() -> Int {
    let c = C { t: [1, 2], u: 0 };
    let d = C { t: [1, 2], u: 0 };
    let e = C { t: [1, 2], u: 0 };
    let v = pick(&c, &d);
    let a = if 0usize < v.len { let p = at(v, 0usize); e.t = [5, 6]; let n = *p; c.t = [3, 4]; n } else { 0 };
    a +% through(&mut c) +% d.u +% declared()
}
