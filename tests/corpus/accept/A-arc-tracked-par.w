// corpus.md §5.D.2 A-arc-tracked-par ✅ An `Arc` in a tracked arena shared across `par` under the arena's `with`; the arena is released after the last handle (R-RegionRef clause 10; decision 777)
// A tracked release runs any glue the cells' last handles did not; here the last handle runs it before `destroy t`. Value 0, trace `glue`.
//~ OUTCOME value 0
//~ TRACE glue
effect E { tail op get() -> Int; }
struct S: destruct { v: Int } drop { event("glue") }
handler C[th: Threads, al: Alloc] for E shared cross {
    tail get() { 0 }
    finally {
        let t = tracked_arena[al]();
        let r = with t { arc[t.alloc](S { v: 1 }) };
        with t { par[th] i in 0..2 { let b = arc_clone(&r); let v = (*b).v; destroy[] b } };
        destroy[] r;
        destroy t
    }
}
fn main[th: Threads, al: Alloc]() -> Int { with c = C[th, al] { c.get() } }
