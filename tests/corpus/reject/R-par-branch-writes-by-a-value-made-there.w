// corpus.md §5.K.103 R-par-branch-writes-by-a-value-made-there ❌ R-Par: the branches of a `par` write what they share by a struct made of its `&mut` and handed to a callee, and under the lock of a mutex made of it, there and in a callee
// R-Par clause 5, as R-Spawn clause 13 has it: decisions 17165 and 17166.
//~ ERROR R-Par @15
//~ ERROR R-Par @24
//~ ERROR R-Par @33
//~ UNCHECKED violation data-race
effect E { tail op go() -> Unit; }
struct W<T: forget>: forget { t: T, k: Int }
fn w(x: W<&mut Int>) -> Unit { *x.t = 1 }
fn lkw[lk: Lock](m: &Mutex[&mut Int]) -> Unit { lk.with_lock(m, |y: &mut &mut Int| -> Unit { **y = 1 }) }
handler A[th: Threads, lk: Lock] for E shared cross {
    tail go() {
        let x = 0; let m = &mut x; let q = mutex<Int>(0); lk.with_lock(&q, |y: &mut Int| -> Unit { *y = 1 });
        par[th] i in 0..2 {
            let z = m; w(W<&mut Int> { t: z, k: 0 })
        };
        ()
    }
}
handler B[th: Threads, lk: Lock] for E shared cross {
    tail go() {
        let x = 0; let m = &mut x;
        par[th] i in 0..2 {
            let c = mutex<&mut Int>(m); lk.with_lock(&c, |y: &mut &mut Int| -> Unit { **y = 1 })
        };
        ()
    }
}
handler C[th: Threads, lk: Lock] for E shared cross {
    tail go() {
        let x = 0; let c = mutex<&mut Int>(&mut x);
        par[th] i in 0..2 {
            if i == 0 { lkw[lk](&c) } else { let z = x; () }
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
