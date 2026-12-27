// corpus.md §5.L.4 R-loan-element-of-result ❌ R-Loan clauses 21, 28: an element, or a range, of a slice a call lent out of the storage behind its receiver: the call chose which field it lies in, so a write of any ends it, an array field's elements among them, inline or bound before
//~ ERROR R-Loan @16
//~ ERROR R-Loan @22
//~ ERROR R-Loan @32
//~ UNCHECKED violation frozen-referent
struct N: forget { t: Array[2] Int }
struct C: forget { n: N, u: Int }
fn all(c: &C) -> &Slice Int { array_view(&(*c).n.t) }
fn at(v: &Slice Int, i: usize) -> &{v[i]} Int requires i < v.len { unsafe { ptr_ref(ptr_offset(slice_ptr(v), i)) } }
fn rest(v: &Slice Int, lo: usize) -> &{v[lo..v.len]} Slice Int requires lo <= v.len { unsafe { ptr_slice(ptr_offset(slice_ptr(v), lo), sub_proved(v.len, lo)) } }

fn whole(c: &mut C) -> Int {
    let v = all(&*c);
    if 0usize < v.len {
        let p = at(v, 0usize);
        (*c).n.t = [3, 4]; *p
    } else { 0 }
}
fn holder(c: &mut C) -> Int {
    let v = all(&*c);
    if 0usize < v.len {
        let p = at(v, 0usize); (*c).n = N { t: [3, 4] }; *p
    } else { 0 }
}
fn range() -> Int {
    let c = C { n: N { t: [1, 2] }, u: 0 };
    let v = all(&c);
    if 0usize < v.len {
        let r = rest(v, 0usize);
        if 0usize < r.len {
            let p = at(r, 0usize);
            c.n.t = [3, 4]; *p
        } else { 0 }
    } else { 0 }
}

fn main() -> Int {
    let c = C { n: N { t: [1, 2] }, u: 0 };
    whole(&mut c) +% holder(&mut c) +% range()
}
