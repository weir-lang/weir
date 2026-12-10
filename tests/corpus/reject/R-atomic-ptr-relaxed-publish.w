// corpus.md §5.V R-atomic-ptr-relaxed-publish ❌ R-UnsafeScope: a node published through an `Atomic[Ptr]` with `Relaxed`, its field read on another thread by a `ptr_read` outside `unsafe` (decision 2000)
// Branch 0 writes the node and stores the pointer `Relaxed`; branch 1 loads it `Relaxed` and, seeing it, reads the node. Dereferencing what an atomic pointer holds is `unsafe` code's (U1), so the read outside `unsafe` is R-UnsafeScope; unchecked, `Relaxed` gives no happens-before edge, so on the path where branch 1 sees the node the monitor reports `violation data-race`: the pointee is a plain raw location, not an atomic one.
//~ ERROR R-UnsafeScope @17
//~ UNCHECKED violation data-race
effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc[heap], fr: Free[heap]] for E shared cross {
    tail run() {
        let n = alloc_raw<Int>[al](1usize);
        let slot = atomic<Ptr[heap] Int>(ptr_null<Int>());
        let src = atomic(n);
        par[th] i in 0..2 {
            if i == 0 {
                unsafe { ptr_write(atomic_load(&src, Relaxed), 42) };
                atomic_store(&slot, atomic_load(&src, Relaxed), Relaxed)
            } else {
                let p = atomic_load(&slot, Relaxed);
                if ptr_is_null(p) { () } else { let v = ptr_read(p); () }
            }
        };
        unsafe { free_raw[fr](n, 1usize) };
        0
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { with c = C[th, al, fr] { c.run() } }
