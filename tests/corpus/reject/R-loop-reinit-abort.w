// corpus.md §5.L.3 R-loop-reinit-abort ❌ W-ExplicitDrop

// The second iteration throws while the box the first one assigned is owned; only the back edge's state shows it (explicit-drop monitor).
//~ ERROR W-ExplicitDrop @11
//~ UNCHECKED violation explicit-drop
struct Ast: forget { n: Int }
fn main[alloc: Alloc, fr: Free, t: Throw]() -> Unit {
    let b = new[alloc] Ast { n: 1 };
    destroy b;
    let i = 0;
    loop {
        if i == 1 { t.throw("done") } else { () };
        b = new[alloc] Ast { n: 2 };
        i = i +% 1;
    }
}
//| loop { if i == 1 { t.throw("done") } else { () }; b = new[alloc] Ast { n: 2 }; i = i + 1; }
