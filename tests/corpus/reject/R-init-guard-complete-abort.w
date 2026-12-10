// corpus.md §5.W.8 R-init-guard-complete-abort ❌ W-ExplicitDrop: an `on_abort` block completes a partly initialised local holding a box on an abort that ends it
// `s` holds a box in `s.a` at the throw, and the guard sets `s.b`: the abort path ends `s` initialised whole, after the guard ran (R-Init clause 4, R-Edge clause 5), holding a value that must be destroyed and that nothing destroys (W-ExplicitDrop clause 2). Run unchecked, the box leaks (decision 837).
//~ ERROR W-ExplicitDrop @11
//~ UNCHECKED violation explicit-drop
struct P: forget { x: Int }
struct S: destruct { a: Box[heap] P, b: Int }
fn main[al: Alloc, f: Free, t: Throw]() -> Int {
    let s: S = uninit;
    s.a = new[al] P { x: 1 };
    if coin() {
        t.throw("m") on_abort {
            s.b = 7;
        }
    } else { () };
    s.b = 2;
    destroy s;
    0
}
