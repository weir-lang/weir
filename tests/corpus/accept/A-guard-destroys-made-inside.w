// corpus.md §5.L.3 A-guard-destroys-made-inside ✅ R-Edge: a guard destroys a value its guarded expression initialised before the abort
// `b` is uninitialised where the guarded block starts and initialised inside it before the throw: the abort path runs the guard, which destroys `b`, so the path ends `b` moved (R-Edge clause 5). Rejected until decision 3060: before it, `b` was judged at the throw against what the guard consumes of the state before the block, where `b` was not yet owned.
//~ OUTCOMES value 0 | unwind "m"
struct P: forget { x: Int }
fn main[al: Alloc, f: Free, t: Throw]() -> Int {
    let b: Box[heap] P = uninit;
    {
        b = new[al] P { x: 1 };
        if coin() { t.throw("m") } else { () }
    } on_abort {
        destroy b;
    };
    destroy b;
    0
}
