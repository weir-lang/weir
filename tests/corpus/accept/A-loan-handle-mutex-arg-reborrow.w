// corpus.md §5.S.2 A-loan-handle-mutex-arg-reborrow ✅ value 3: A-loan-handle-mutex-arg-reuse with `&rm` handed on as `& &Mutex[W]`, whose callback stores `src` into `*s3` (hole 6724's neighbour)
// The write-back reads what the arguments reached as the call took them, so `s3`, re-pointed at `other`, holds no ended loan.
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
    { let rm = &m3; viar[l](&rm, &other); };
    destroy m3;
    *s3.r
}
