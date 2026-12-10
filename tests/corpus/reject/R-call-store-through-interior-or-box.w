// corpus.md §5.K.53 R-call-store-through-interior-or-box ❌ R-Escape: a callee may store a borrow through a `Mutex` behind `&`, `& &`, a struct field behind `&`, or an owned box
// Behind `&`, a `Mutex` payload stays writable (decision 652): `viam`, `viah` (a `Mutex` field) and `viar` (`& &Mutex`) may store `src` in `s`; `viab` may through the `&mut` its owned box holds. Each caller's `s` keeps a borrow of `inner` past its block. (kills in `has_mut_borrow_in` the deleted arms `Ty::Borrow(Shared, ..)` and `Ty::Boxed | …`; in `interior_mut_borrow_in` `replace -> bool with false` and the deleted arms `Ty::Borrow(Shared) | Boxed | Ptr | Slice`, `Ty::RRef | Gen | Rc | Mutex` and `Ty::Named(..)`) `viar`'s store also leaves a borrow of what `h` points to in it (R-Loan).
//~ ERROR R-Escape @18
//~ ERROR R-Escape @21
//~ ERROR R-Escape @24
//~ ERROR R-Escape @27
struct S: forget { r: &Int }
struct W: forget { m: &mut S }
struct Hold: forget { x: Mutex[W] }
fn viam[l: Lock](m: &Mutex[W], src: &Int) -> Unit { l.with_lock(m, |w: &mut W| -> Unit { w.m.r = src }) }
fn viah[l: Lock](h: &Hold, src: &Int) -> Unit { l.with_lock(&h.x, |w: &mut W| -> Unit { w.m.r = src }) }
fn viar[l: Lock](h: & &Mutex[W], src: &Int) -> Unit { l.with_lock(&**h, |w: &mut W| -> Unit { w.m.r = src }) }
fn viab[fr: Free](b: Box[_] W, src: &Int) -> Unit { b.m.r = src; destroy b }
fn main[l: Lock, al: Alloc, fr: Free]() -> Int {
    let outer = 0;
    let s1 = S { r: &outer };
    let m1 = mutex(W { m: &mut s1 });
    { let inner = 1; viam[l](&m1, &inner); };
    let s2 = S { r: &outer };
    let h2 = Hold { x: mutex(W { m: &mut s2 }) };
    { let inner = 2; viah[l](&h2, &inner); };
    let s3 = S { r: &outer };
    let m3 = mutex(W { m: &mut s3 });
    { let inner = 3; let rm = &m3; viar[l](&rm, &inner); };
    let s4 = S { r: &outer };
    let b4 = new[al] W { m: &mut s4 };
    { let inner = 4; viab[fr](b4, &inner) };

    destroy m1; destroy h2; destroy m3;
    *s1.r +% *s2.r +% *s3.r +% *s4.r
}
