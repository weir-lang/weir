// corpus.md §5.K.103 A-par-branch-writes-its-own-by-a-value-made-there ✅ R-Par: the same in branches that each have the storage (value 0)
// Control of R-par-branch-writes-by-a-value-made-there.
//~ OUTCOME value 0
effect E { tail op go() -> Unit; }
struct W<T: forget>: forget { t: T, k: Int }
fn w(x: W<&mut Int>) -> Unit { *x.t = 1 }
fn lkw[lk: Lock](m: &Mutex[&mut Int]) -> Unit { lk.with_lock(m, |y: &mut &mut Int| -> Unit { **y = 1 }) }
handler A[th: Threads, lk: Lock] for E shared cross {
    tail go() {
        let q = mutex<Int>(0); lk.with_lock(&q, |y: &mut Int| -> Unit { *y = 1 });
        par[th] i in 0..2 {
            let x = 0; let m = &mut x; w(W<&mut Int> { t: m, k: 0 })
        };
        ()
    }
}
handler B[th: Threads, lk: Lock] for E shared cross {
    tail go() {
        let q = mutex<Int>(0); lk.with_lock(&q, |y: &mut Int| -> Unit { *y = 1 });
        par[th] i in 0..2 {
            let x = 0; let c = mutex<&mut Int>(&mut x); lk.with_lock(&c, |y: &mut &mut Int| -> Unit { **y = 1 })
        };
        ()
    }
}
handler C[th: Threads, lk: Lock] for E shared cross {
    tail go() {
        let q = mutex<Int>(0); lk.with_lock(&q, |y: &mut Int| -> Unit { *y = 1 });
        par[th] i in 0..2 {
            let x = 0; let c = mutex<&mut Int>(&mut x); lkw[lk](&c)
        };
        ()
    }
}
fn main[th: Threads, lk: Lock]() -> Int {
    with e = A[th, lk] { e.go() };
    with e = B[th, lk] { e.go() };
    with e = C[th, lk] { e.go() };
    0
}
