// corpus.md §5.D.1 A-effect-op-heap-region ✅ W-Name
// R-effect-op-region-unbound's neighbour: an op signature may name `heap`, which no owner releases; the handler allocates with an `Alloc[heap]` capability (value 3).
//~ OUTCOME value 3
struct P: forget { x: Int }
effect Mk { tail op mk() -> Box[heap] P; }
handler H[al: Alloc[heap]] for Mk { tail mk() { new[al] P { x: 3 } } }
fn main[al: Alloc]() -> Int {
    let b = with m = H[al] { m.mk() };
    let v = b.x;
    forget b;
    v
}
