// corpus.md §5.K.155 R-loan-store-payload-of-element ❌ R-Loan: as R-loan-store-field-of-element, through a payload binder of the enum the element points to: where the store or the write lands is the walk of R-Store clause 9 (decision 16260)
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
use std::slice::{index_mut as sl_mut, index_ref as sl_ref};
struct Z: forget { x: Int }
fn main() -> Int {
    let z = Z { x: 7 }; let u = 4; let i = Some<&Int>(&z.x); let ps = [&mut i]; let p = array_view_mut(&mut ps);
    if 0usize < p.len { let e = sl_mut<&mut Option<&Int>>(&mut *p, 0usize); match &mut **e { Some(q) => { *q = &u; }, None => () } } else { () };
    u = 5;
    if 0usize < p.len { let e = sl_ref<&mut Option<&Int>>(&*p, 0usize); match &**e { Some(q) => **q, None => 0 } } else { 0 }
}
