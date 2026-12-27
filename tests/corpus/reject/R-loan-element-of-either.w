// corpus.md §5.L.4 R-loan-element-of-either ❌ R-Loan clauses 21, 28: an element of a slice that may lie in either of two storages is borrowed from both, at any path: a call lent it of one of its arguments, or of a borrow bound on two paths. So is an element a call declares it lends out of a struct holding an array
//~ ERROR R-Loan @20
//~ ERROR R-Loan @26
//~ ERROR R-Loan @33
//~ ERROR R-Loan @37
//~ ERROR R-Loan @41
//~ ERROR R-Loan @44
//~ ERROR R-Loan @47
//~ UNCHECKED violation frozen-referent
struct N: forget { t: Array[2] Int, u: Int }
struct C: forget { n: N, t: Array[2] Int, u: Int } struct H: forget { c: C }
fn all(c: &C) -> &Slice Int { array_view(&(*c).t) }
fn pick(a: &C, b: &C) -> &Slice Int { if a.u < 1 { array_view(&(*a).t) } else { array_view(&(*b).t) } }
fn inner(a: &C, b: &N) -> &Slice Int { if a.u < 1 { array_view(&(*a).t) } else { array_view(&(*b).t) } }
fn at(v: &Slice Int, i: usize) -> &{v[i]} Int requires i < v.len { unsafe { ptr_ref(ptr_offset(slice_ptr(v), i)) } }
fn mk() -> C { C { n: N { t: [7, 8], u: 0 }, t: [1, 2], u: 0 } }
fn either() -> Int {
    let c = mk(); let d = mk();
    let v = pick(&c, &d);
    if 0usize < v.len { let p = at(v, 0usize); c.t = [3, 4]; *p } else { 0 }
}
fn within() -> Int {
    let c = mk();
    let r = &c;
    let v = inner(r, &r.n);
    if 0usize < v.len { let p = at(v, 0usize); c.t = [3, 4]; *p } else { 0 }
}
fn bound() -> Int {
    let c = mk(); let d = mk();
    let r = &d;
    if c.u < 1 { r = &c } else { () };
    let v = all(r);
    if 0usize < v.len { let p = at(v, 0usize); c.t = [3, 4]; *p } else { 0 }
}
fn elem(c: &C, i: usize) -> &{c.t[i]} Int requires i < 2 { unsafe { ptr_ref(ptr_offset(slice_ptr(array_view(&(*c).t)), i)) } }
fn declared() -> Int {
    let c = mk(); let p = elem(&c, 0usize); c.t = [3, 4]; *p
}
fn behind() -> Int {
    let c = mk(); let h = H { c: mk() }; let o = &mut h;
    let p = elem(&(*o).c, 0usize); (*o).c.t = [3, 4]; *p +% c.u
}
fn given(o: &mut H) -> Int {
    let p = elem(&(*o).c, 0usize); (*o).c.t = [3, 4]; *p
}
fn passed(c: &mut C) -> Int {
    let p = elem(&*c, 0usize); (*c).t = [3, 4]; *p
}
fn main() -> Int { let h = H { c: mk() }; let c = mk(); either() +% within() +% bound() +% declared() +% behind() +% given(&mut h) +% passed(&mut c) }
