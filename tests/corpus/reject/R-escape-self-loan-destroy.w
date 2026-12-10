// corpus.md §5.S.2 R-escape-self-loan-destroy ❌ R-Escape: `s.x.peer = &s.a` then `destroy s`: the glue of `s.x` reads `s.a` where `s` was, moved into its destruction (decision 12631)
// R-Escape clause 4: a value holding a loan of its own storage depends on itself, and `destroy` moves it into its glue, as a move does. Decision 10790 refused a move and a Core W scope end; at the base `destroy` was open, and with it every surface exit that ends such a value (`}`, `break`, `return`, an assignment over it, an abort), which lowers to `destroy`. Unchecked, object-liveness reports the read of the moved-out `s.a`.
//~ ERROR R-Escape @14
//~ UNCHECKED violation object-liveness
struct Leaf: destruct { d: u8 } drop { event("leaf") }
struct Node: destruct { peer: &Leaf } drop {
    if self.peer.d == 1u8 { event("one") } else { event("other") }
}
struct S: destruct { a: Leaf, x: Node }
fn main() -> Unit {
    let z = Leaf { d: 7u8 };
    let s = S { a: Leaf { d: 1u8 }, x: Node { peer: &z } };
    s.x.peer = &s.a;
    destroy s;
    destroy z
}
