// corpus.md §5.S.2 R-escape-self-loan-destroy-nested ❌ R-Escape: R-escape-self-loan-destroy one level down, `o.s.x.peer = &o.s.a` then `destroy o` (decision 12631)
// Unchecked, object-liveness reports the read.
//~ ERROR R-Escape @15
//~ UNCHECKED violation object-liveness
struct Leaf: destruct { d: u8 } drop { event("leaf") }
struct Node: destruct { peer: &Leaf } drop {
    if self.peer.d == 1u8 { event("one") } else { event("other") }
}
struct S: destruct { a: Leaf, x: Node }
struct O: destruct { s: S }
fn main() -> Unit {
    let z = Leaf { d: 7u8 };
    let o = O { s: S { a: Leaf { d: 1u8 }, x: Node { peer: &z } } };
    o.s.x.peer = &o.s.a;
    destroy o;
    destroy z
}
