// corpus.md §5.K.207 R-store-through-owned-operand ❌ R-Loan: a function given a box of `&mut s` puts `&mut o` in `s`, which is then used after `&o.x`
// A callee stores through the `&mut`s that an owned operand holds, as through one that is an `&mut` (R-Store clause 9, decision 16631).
//~ ERROR R-Loan @16
//~ UNCHECKED violation frozen-referent
struct Pt: forget copy { x: Int, y: Int }
struct Slot<T: forget>: forget { v: T }
struct K: forget { s: Slot<&mut Pt>, p: &Int }
fn put<T: forget>[f: Free](b: Box[_] &mut Slot<T>, x: T) -> Unit { let s = *b; destroy[f] b; let old = replace(&mut (*s).v, x); forget old }
fn take(k: K) -> Int { (*k.s.v).x = 5; *k.p }
fn main[al: Alloc, f: Free]() -> Int {
    let d = Pt { x: 0, y: 0 };
    let o = Pt { x: 41, y: 0 };
    let s = Slot<&mut Pt> { v: &mut d };
    put<&mut Pt>[f](new[al] (&mut s), &mut o);
    let p = &o.x;
    take(K { s: s, p: p })
}
