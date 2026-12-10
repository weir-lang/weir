// corpus.md §5.M.1 R-builtin-arity ❌ W-Arity

// Each built-in takes a fixed number of arguments and capabilities: `rc` takes exactly one `Alloc` capability (`rc[t, al](1)` passes two), and, except `budget`, the rest take no capabilities.
//~ ERROR W-Arity @12
//~ ERROR W-Arity @13
//~ ERROR W-Arity @14
//~ ERROR W-Arity @15
//~ ERROR W-Arity @17
//~ UNCHECKED ill-formed
struct P: forget { x: Int }
fn main[t: Throw, al: Alloc]() -> Unit {
    let a = rc[t, al](1);
    let b = rc();
    drop_empty();
    let c = pop();
    let r = arena[al]();
    let d = leak_ref(r);
    ()
}
