// corpus.md §5.S.4 R-loan-mut-generic-store-handed ❌ R-Loan: `put<&mut Pt>(&mut s, &mut o)` beside `p = &o.x`, `put<T>` storing its `T` through `s: &mut Slot<T>`: the callee may hand the `&mut` back in storage the caller holds, so the call writes everything through it and ends `p`'s loan (decision 13705)
// The store route of R-loan-mut-generic-id-handed: `s` then holds `&mut o` and is handed beside `p` to `take`, which writes `o.x` under the read; `Buf::push` is the same route. Rust refuses it (E0502). Unchecked, frozen-referent reports the read.
//~ ERROR R-Loan @16
//~ UNCHECKED violation frozen-referent
struct Pt: forget copy { x: Int, y: Int }
struct Slot<T: forget>: forget { v: T }
struct K: forget { s: Slot<&mut Pt>, p: &Int }
fn put<T: forget>(s: &mut Slot<T>, x: T) -> Unit { let old = replace(&mut (*s).v, x); forget old }
fn take(k: K) -> Int { (*k.s.v).x = 5; *k.p }
fn main() -> Int {
    let d = Pt { x: 0, y: 0 };
    let o = Pt { x: 41, y: 0 };
    let p = &o.x;
    let s = Slot<&mut Pt> { v: &mut d };
    put<&mut Pt>(&mut s, &mut o);
    take(K { s: s, p: p })
}
