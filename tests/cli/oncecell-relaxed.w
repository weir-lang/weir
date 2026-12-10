// The prelude's `OnceCell` with its two orderings weakened to `Relaxed` (decision 1980): an
// `unsafe portable(T)` struct whose code breaks its own assertion. The checker accepts it (the
// orderings are the `unsafe` code's obligation, systems.md §3.8 "modes"), and the data-race
// monitor must catch it: without the `Release`/`Acquire` edge the reader's slot read races with
// the setter's `ptr_write`.
struct Cell<T>: destruct unsafe portable(T) { state: Atomic[u8], data: Ptr[home] T } drop[f: Free[home]] {
    unsafe {
        if atomic_load(&self.state, Acquire) == 2u8 { destroy_raw[f](self.data) } else { () };
        free_raw[f](self.data, 1usize)
    }
}
fn set<T, r: region>(c: &Cell<T>[r], v: T) -> Result<Unit, T> {
    match compare_exchange(unsafe { &c.state }, 0u8, 1u8, Relaxed, Relaxed) {
        Ok(_) => { unsafe { ptr_write(c.data, v); atomic_store(&c.state, 2u8, Relaxed) }; Ok<Unit, T>(()) },
        Err(_) => Err<Unit, T>(v),
    }
}
fn get<T, r: region>(c: &Cell<T>[r]) -> Option<&{c} T> {
    if atomic_load(unsafe { &c.state }, Relaxed) == 2u8 { Some<&T>(unsafe { ptr_ref(c.data) }) } else { None<&T> }
}
effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc, f: Free] for E shared cross {
    tail run() {
        let data = alloc_raw<Int>[al](1usize);
        let c = unsafe { Cell<Int> { state: atomic<u8>(0u8), data: data } };
        let out = atomic(0);
        par[th] i in 0..2 {
            if i == 0 {
                match set<Int>(&c, 42) { Ok(_) => (), Err(_) => () }
            } else {
                match get<Int>(&c) { Some(x) => atomic_store(&out, *x, SeqCst), None => atomic_store(&out, 42, SeqCst) }
            }
        };
        destroy[f] c;
        atomic_load(&out, SeqCst)
    }
}
fn main[th: Threads, al: Alloc, f: Free]() -> Int { with c = C[th, al, f] { c.run() } }
