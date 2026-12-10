// corpus.md §5.K.6 A-home-dyn-call-result-cap-interposer ✅ R-home-dyn-call-result-cap-region called through `Fwd`, an interposing `Alloc` serving `a2`'s region (`region up`)
// Decision 12706. `Fwd[a2.alloc]` serves the region its `up` serves, so it may stand for `x: Alloc[a2]`, and the box it allocates lies in `a2`.
//~ OUTCOME value 5
struct P: forget { x: Int }
handler Fwd[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn mk[g: Alloc]() -> Box[_] dyn fn[x: Alloc]() -> Box[_] P { dyn[g] fn[x: Alloc] || -> Box[_] P { new[x] P { x: 5 } } }
fn main[al: Alloc]() -> Int {
    let a2 = arena[al]();
    let a3 = arena[al]();
    let d = with a2 { mk[a2.alloc]() };
    let b2 = with a2 { with s = Fwd[a2.alloc] { d[s]() } };
    destroy a3;
    let n2 = b2.x;
    forget b2;
    forget d;
    destroy a2;
    n2
}
