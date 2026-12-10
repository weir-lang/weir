// corpus.md §5.D.1 A-effect-op-ambient-instance ✅ R-Home
// R-effect-op-ambient-instance with the instance's region named: `e: Mk[heap]` and `fr: Free[heap]` agree with the `with` in `main`, so `e.mk()` is a `Box[heap] R` that `fr` frees, inside `with frame` too (decision 377; value 3).
//~ OUTCOME value 3
struct R: destruct { n: Int }
effect Mk { tail op mk() -> Box[_] R; }
handler H[al: Alloc] for Mk { tail mk() { new[al] R { n: 3 } } }
fn go[fr: Free[heap], e: Mk[heap]]() -> Int {
    let b = e.mk();
    let n = b.n;
    destroy b;
    n
}
fn main[al: Alloc, fr: Free]() -> Int {
    with e = H[al] {
        let frame = arena[al]();
        let v = with frame { go[fr, e]() };
        destroy frame;
        v
    }
}
