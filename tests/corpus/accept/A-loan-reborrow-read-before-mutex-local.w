// corpus.md §5.S.4 A-loan-reborrow-read-before-mutex-local ✅ value 0: R-loan-use-ends-reborrow-mutex-local's neighbour, the reborrow `w = &*m` read before `m` is used again (decision 7200)
// Differs from R-loan-use-ends-reborrow-mutex-local in one thing: `t = *w` before the use of `m`, so the reborrow is dead when that use ends it, as Rust's NLL has it.
//~ OUTCOME value 0
struct S2: forget { r: &mut Int }
struct H: destruct { m: Mutex[S2], a: &Int }
fn main[l: Lock]() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &*m;
    let t = *w;
    let h = H { m: mutex(S2 { r: m }), a: &t };
    l.with_lock(&h.m, |p: &mut S2| -> Unit { *p.r = 5 });
    let x = *h.a;
    destroy h;
    x
}
