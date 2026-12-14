// corpus.md §5.S.2 R-handle-mut-closure-assign-then-write ❌ W-Type, R-Spawn: `f(x: S)` runs a closure assigning `x.h = x.h`, then writes through the `&mut` the `Rc` payload `x.h` reaches holds and reads it (mutant 14442)
// The write dereferences an `&mut` past the handle: W-Type (decision 82, K1; decision 7713), however the closure re-pointed `x.h`. Unchecked, frozen-referent reports the read. Neighbour: A-handle-mut-closure-assign-payload-in-place.
//~ ERROR W-Type @19
//~ ERROR R-Spawn @26
//~ UNCHECKED violation frozen-referent
struct S2: forget {
    r: &mut Int,
}

struct S: forget {
    h: &Rc[heap] S2,
}

fn f(x: S) -> Int {
    let mzf1 = || -> Unit {
        x.h = x.h;
    };
    mzf1();
    *(*x.h).r = 5;
    *(*x.h).r
}

fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = f(S { h: &b });
    destroy b;
    v
}
