// corpus.md §5.S.4 R-loan-mut-generic-store-boxed ❌ R-Loan: `put<&mut Pt>(new (&mut s), &mut o)` beside `p = &o.x`, `put<T>` storing its `T` through the `&mut Slot<T>` a by-value `Box` holds: the store test looks through the box, so the call writes everything through `&mut o` and ends `p`'s loan (decision 14536)
// R-loan-mut-generic-store-handed's route with the holder boxed: a parameter passed by value is a store target through an `&mut` it holds of its own, a box's included. `s` then holds `&mut o` and is handed beside `p` to `take`, which writes `o.x` under the read. Unchecked, frozen-referent reports the read.
//~ ERROR R-Loan @21
//~ UNCHECKED violation frozen-referent
struct Pt: forget copy { x: Int, y: Int }
struct Slot<T: forget>: forget { v: T }
struct K: forget { s: Slot<&mut Pt>, p: &Int }
fn put<T: forget>[f: Free](b: Box[_] &mut Slot<T>, x: T) -> Unit {
    let s = *b;
    destroy b;
    let old = replace(&mut (*s).v, x);
    forget old
}
fn take(k: K) -> Int { (*k.s.v).x = 5; *k.p }
fn main[al: Alloc, f: Free]() -> Int {
    let d = Pt { x: 0, y: 0 };
    let o = Pt { x: 41, y: 0 };
    let p = &o.x;
    let s = Slot<&mut Pt> { v: &mut d };
    put<&mut Pt>[f](new[al] (&mut s), &mut o);
    take(K { s: s, p: p })
}
