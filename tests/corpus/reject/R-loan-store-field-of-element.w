// corpus.md §5.K.155 R-loan-store-field-of-element ❌ R-Loan: `&u` stored in a field of the struct an element `&mut` points to is held by the elements' storage, so `u = 5` ends a loan `p` holds: where the store or the write lands is the walk of R-Store clause 9 (decision 16260)
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
use std::slice::{index_mut as sl_mut, index_ref as sl_ref};
struct Q: forget { f: &Int }
struct Z: forget { x: Int }
fn main() -> Int {
    let z = Z { x: 7 }; let u = 4; let i = Q { f: &z.x }; let ps = [&mut i]; let p = array_view_mut(&mut ps);
    if 0usize < p.len { let e = sl_mut<&mut Q>(&mut *p, 0usize); let q = &mut (**e).f; *q = &u; } else { () };
    u = 5;
    if 0usize < p.len { let e = sl_ref<&mut Q>(&*p, 0usize); *(**e).f } else { 0 }
}
