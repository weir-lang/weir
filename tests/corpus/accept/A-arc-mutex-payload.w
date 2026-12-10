// corpus.md §5.D.2 A-arc-mutex-payload ✅ An `Arc` of a `Mutex[Int]` incremented from two `par` branches: the payload is written only through the lock (W-Type clause 15; decision 775)
// `l.with_lock(&*a, …)` borrows the payload shared and writes inside the lock. Every schedule sees both increments: trace `two`.
//~ OUTCOME value 0
//~ TRACE two
//~ EVERY value 0
effect E { tail op get() -> Int; }
handler C[th: Threads, al: Alloc, fr: Free, l: Lock] for E shared cross {
    tail get() { 0 }
    finally {
        let a = arc[al](mutex(0));
        par[th] i in 0..2 {
            l.with_lock(&*a, |p: &mut Int| -> Unit { *p = *p +% 1 })
        };
        let n = l.with_lock(&*a, |p: &mut Int| -> Int { *p });
        destroy a;
        if n == 2 { event("two") } else { event("lost") }
    }
}
fn main[th: Threads, al: Alloc, fr: Free, l: Lock]() -> Int { with c = C[th, al, fr, l] { c.get() } }
//| effect E { fn get() -> Int; }
//| handler C: shared cross for E with Panic, th: Threads, Alloc, Lock {
//|     fn get() {
//|         let a = arc(mutex(0));
//|         par[th] i in 0..2 { (*a).with_lock(|p| { *p += 1 }); }
//|         let n = (*a).with_lock(|p| *p);
//|         if n == 2 { event("two") } else { event("lost") }
//|         0
//|     }
//| }
//| fn main() -> Int with Panic, Threads, Alloc, Lock { with C { get() } }
