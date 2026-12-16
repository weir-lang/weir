// corpus.md §5.S.2 A-loan-param-mut-elem-payloads ✅ value 5: R-loan-param-mut-elem-write's neighbour, std's `MapIterMut::next`: two payload binders of one element lent from a received `&mut`'s referent, `Pr { a: &*k, b: v }`
// Handing on `v` makes an `&mut` of its payload, which lands on the element range lent from `*(*s).m`; `&*k` borrows the other payload, a borrow into that range whose storage holds no `&mut` to `*(*s).m`: R-Loan clause 26 freezes only a loan whose stand-ins reach the range's source, and `places_meet` keeps the two payloads apart (a first cut of decision 9090 refused this and std's `HashMap` cursor).
//~ OUTCOME value 5
use std::slice::{index_mut as elem_mut};
enum En: forget { E(Int, Int) }
struct Pr: forget { a: &Int, b: &mut Int }
struct It: forget { m: &mut Array[2] En }
fn next(s: &mut It) -> Pr {
    let m = &mut *(*s).m;
    let e = elem_mut<En>(array_view_mut(m), 0usize);
    match &mut *e {
        E(k, v) => Pr { a: &*k, b: v },
    }
}
fn main() -> Int { let n = [E(5, 1), E(2, 3)]; let s = It { m: &mut n }; let p = next(&mut s); *p.b = 4; *p.a }
