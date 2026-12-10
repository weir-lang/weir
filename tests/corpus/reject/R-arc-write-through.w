// corpus.md §5.D.2 R-arc-write-through ❌ W-Type, R-Par: a `par` branch writes an `Arc`'s payload through its own clone while the other reads it (W-Type clause 15; decision 775)
// The branches share no local (each has its own clone `b`), yet both handles reach one cell: the frozen payload is what makes `Arc` safe to share. Unchecked, the data-race monitor reports the read racing with the write.
//~ ERROR R-Par @12
//~ ERROR W-Type @12
//~ UNCHECKED violation data-race
effect E { tail op get() -> Int; }
struct S: forget { v: Int }
handler C[th: Threads, al: Alloc, fr: Free] for E shared cross {
    tail get() { 0 }
    finally {
        let r = arc[al](S { v: 1 });
        par[th] i in 0..2 { let b = arc_clone(&r); if i == 0 { (*b).v = 2 } else { let v = (*b).v; () }; destroy b };
        destroy r
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { with c = C[th, al, fr] { c.get() } }
//| struct S { v: Int }
//| effect E { fn get() -> Int; }
//| handler C: shared cross for E with Panic, th: Threads, Alloc {
//|     fn get() {
//|         let r = arc(S { v: 1 });
//|         par[th] i in 0..2 { let b = arc_clone(&r); if i == 0 { (*b).v = 2 } else { let v = (*b).v; } }
//|         0
//|     }
//| }
//| fn main() -> Int with Panic, Threads, Alloc { with C { get() } }
