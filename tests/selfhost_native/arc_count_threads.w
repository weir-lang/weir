// An `Arc`'s count under four threads that each clone and drop handles of it: a count not kept by
// atomic instructions loses some, and the payload is then never freed, or is freed while it is held.
effect E { tail op get() -> Int; }
struct S: destruct { v: Int } drop { event("glue") }
handler C[th: Threads, al: Alloc, fr: Free] for E shared cross {
    tail get() { 7 }
    finally {
        let r = arc[al](S { v: 1 });
        par[th] i in 0..4 { for j in 0..10000 { let b = arc_clone(&r); destroy b } };
        destroy r
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { with c = C[th, al, fr] { c.get() } }
