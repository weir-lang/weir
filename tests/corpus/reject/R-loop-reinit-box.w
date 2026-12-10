// corpus.md §5.L.3 R-loop-reinit-box ❌ W-ExplicitDrop

// `b` is destroyed before the loop and assigned in it, so it is owned again when the loop repeats; the next assignment drops it implicitly (explicit-drop monitor).
//~ ERROR W-ExplicitDrop @10
//~ UNCHECKED violation explicit-drop
struct Ast: forget { n: Int }
fn main[alloc: Alloc, fr: Free]() -> Unit {
    let b = new[alloc] Ast { n: 1 };
    destroy b;
    loop {
        b = new[alloc] Ast { n: 2 };
    }
}
//| let b = new[alloc] Ast { n: 1 }; destroy b;
//| loop { b = new[alloc] Ast { n: 2 }; }
