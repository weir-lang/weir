// corpus.md §5.S.2 A-loan-handle-mutex-arg-reuse ✅ value 3: a shared borrow `rm` of a `Mutex` whose payload holds an `&mut`, handed to a callee whose `with_lock` callback writes through it, then locked again by the caller (hole 6724's neighbour)
// A `Mutex` payload is written only through the `&mut` a `with_lock` callback is handed, which the lock makes for the callback's run: no copy of `rm` reads the payload outside a lock, so `rm` freezes nothing that write reaches and its loan stays live (decision 6724; R-Loan's `handle_mut_borrow`, deleted by decision 7770, stopped at `Mutex`).
//~ OUTCOME value 3
struct S: forget { r: &Int }
struct W: forget { m: &mut S }
fn viar[l: Lock](h: & &Mutex[W], src: &Int) -> Unit { l.with_lock(&**h, |w: &mut W| -> Unit { w.m.r = src }) }
fn viam[l: Lock](m: &Mutex[W], src: &Int) -> Unit { l.with_lock(m, |w: &mut W| -> Unit { w.m.r = src }) }
fn main[l: Lock]() -> Int {
    let outer = 0;
    let other = 3;
    let s3 = S { r: &outer };
    let m3 = mutex(W { m: &mut s3 });
    let rm = &m3; viam[l](rm, &other); let k = l.with_lock(rm, |w: &mut W| -> Int { *w.m.r });
    destroy m3;
    *s3.r
}
