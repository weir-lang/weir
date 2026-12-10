// corpus.md §5.D.1 R-effect-op-ambient-instance ❌ R-Home
// An op signature's `_` is the region of the instance, fixed at its `with` (here `main`'s `heap`), which the capability carries as an `Alloc` carries the region it serves: `go[frame.free, e]()` fixes `go`'s `_` to `frame` while `e` is in `heap` (R-Home). Accepted before decision 377, `go` read `e.mk()` as a box in its own `_` and freed the heap box with `frame`'s `Free` (ambient monitor).
//~ ERROR R-Home @17
//~ UNCHECKED violation ambient
struct R: destruct { n: Int }
effect Mk { tail op mk() -> Box[_] R; }
handler H[al: Alloc] for Mk { tail mk() { new[al] R { n: 3 } } }
fn go[fr: Free, e: Mk]() -> Int {
    let b = e.mk();
    let n = b.n;
    destroy b;
    n
}
fn main[al: Alloc]() -> Int {
    with e = H[al] {
        let frame = arena[al]();
        let v = with frame { go[frame.free, e]() };
        destroy frame;
        v
    }
}
