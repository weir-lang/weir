// corpus.md §5.L.3 A-loop-reinit-consumed ✅ W-ExplicitDrop

// The loop assigns `b` and destroys it in the same iteration: owned neither on entry nor at the back edge (`unwind "done"`).
//~ OUTCOME unwind "done"
struct Ast: forget { n: Int }
fn main[alloc: Alloc, fr: Free, t: Throw]() -> Unit {
    let b = new[alloc] Ast { n: 1 };
    destroy b;
    let i = 0;
    loop {
        b = new[alloc] Ast { n: i };
        destroy b;
        i = i +% 1;
        if i == 3 { t.throw("done") } else { () };
    }
}
//| loop { b = new[alloc] Ast { n: i }; destroy b; i = i + 1; if i == 3 { t.throw("done") } else { () }; }
