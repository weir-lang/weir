// corpus.md §5.D.2 A-arc-par-shared ✅ An `Arc` shared across `par`: each branch clones and drops its own handle, the payload's glue runs once at the last handle (R-Par clause on portable captures; decision 775)
// Neighbour of R-par-share-rc: the same program with `rc` is R-Par, unchecked the migration monitor fires. `Arc[r] S` is portable because `S` is, and its count is atomic. Value 0, trace `glue`.
//~ OUTCOME value 0
//~ TRACE glue
effect E { tail op get() -> Int; }
struct S: destruct { v: Int } drop { event("glue") }
handler C[th: Threads, al: Alloc, fr: Free] for E shared cross {
    tail get() { 0 }
    finally {
        let r = arc[al](S { v: 1 });
        par[th] i in 0..2 { let b = arc_clone(&r); let v = (*b).v; destroy b };
        destroy r
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { with c = C[th, al, fr] { c.get() } }
//| struct S { v: Int } drop { event("glue") }
//| effect E { fn get() -> Int; }
//| handler C: shared cross for E with Panic, th: Threads, Alloc {
//|     fn get() {
//|         let r = arc(S { v: 1 });
//|         par[th] i in 0..2 { let b = arc_clone(&r); let v = (*b).v; }
//|         0
//|     }
//| }
//| fn main() -> Int with Panic, Threads, Alloc { with C { get() } }
