// corpus.md §5.K.90 A-rc-destroy-glue-explicit-cap ✅ `destroy[c]` of an `Rc` runs its payload's glue with `c` alone: the innermost `Cell`, whose clause aborts, adds no edge where a linear `l` is live (decision 775)
// (kills `src/check/drops.rs:660:13: delete match arm Ty::Boxed(_, t) | Ty::Rc(_, _, t) | Ty::Mutex(t) in Checker<'p>::nested_glue_in`: without it the cell's payload glue is also resolved lexically, through `d`, whose `fallible` clause puts an A edge at the `destroy` with `l` unguarded) Value 1, trace `five`.
//~ OUTCOME value 1
//~ TRACE five
effect Cell { fallible op get() -> Int; }
handler Five for Cell { tail get() { 5 } }
handler Six for Cell { fallible get() { abort(6) } }
struct L: linear {}
struct G: destruct { n: Int } drop[c: Cell] { if c.get() == 5 { event("five") } else { event("other") } }
fn main[al: Alloc, fr: Free]() -> Int {
    with c = Five {
        with d = Six {
            let r = rc[al](G { n: 1 });
            let l = L {};
            destroy[c] r;
            discard l;
            1
        }
    }
}
