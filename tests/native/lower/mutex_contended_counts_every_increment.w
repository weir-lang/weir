// Decision 626: a `Mutex` is its own lock word.
// Replaces tests/native.rs `mutex_contended_counts_every_increment`.
effect E { tail op run() -> Int; }
handler C[th: Threads, l: Lock] for E shared cross {
    tail run() {
        let m = mutex(0);
        par[th] i in 0..8 {
            let j: Int = 0;
            loop {
                if j == 20000 { break } else { () };
                l.with_lock(&m, |p: &mut Int| -> Unit { *p = *p +% 1 });
                j = j +% 1
            }
        };
        l.with_lock(&m, |p: &mut Int| -> Int { *p })
    }
}
fn main[th: Threads, l: Lock]() -> Int { with c = C[th, l] { c.run() } }

//> outcome: value 160000
//> trace:
