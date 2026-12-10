// corpus.md §5.S.4 A-loan-reborrow-read-before-mutex-one-arg ✅ value 0: R-loan-use-ends-reborrow-mutex-one-arg's neighbour, the reborrow `w = &*m` read before `m` is used again (decision 7200)
// Differs from R-loan-use-ends-reborrow-mutex-one-arg in one thing: `t = *w` before the use of `m`, so the reborrow is dead when that use ends it, as Rust's NLL has it.
//~ OUTCOME value 0
struct S2: forget { r: &mut Int }
struct H: destruct { m: Mutex[S2], a: &Int }
fn g[l: Lock](h: &H) -> Int {
    l.with_lock(&(*h).m, |p: &mut S2| -> Unit { *p.r = 5 });
    *(*h).a
}
fn main[l: Lock]() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &*m;
    let t = *w;
    let h = H { m: mutex(S2 { r: m }), a: &t };
    let x = g[l](&h);
    destroy h;
    x
}
