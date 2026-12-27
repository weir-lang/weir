// corpus.md §5.D.1 R-loan-callee-stores-past-a-mutex-payload ❌ R-Loan: a callee handed `&m` stores its other argument behind the `&mut S` that the payload of `m` holds, so `s` holds the borrow of `t` after the call
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct S: forget { r: &Int }
struct W: forget { m: &mut S }
fn set[l: Lock](m: &Mutex[W], src: &Int) -> Unit { l.with_lock(m, |w: &mut W| -> Unit { w.m.r = src }) }
fn main[l: Lock]() -> Int {
    let n = 0; let t = 3; let s = S { r: &n };
    let m = mutex(W { m: &mut s });
    set[l](&m, &t);
    t = 9;
    *s.r
}
