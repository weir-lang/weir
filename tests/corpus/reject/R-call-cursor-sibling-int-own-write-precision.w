// corpus.md §5.T R-call-cursor-sibling-int-own-write-precision ❌ R-Escape: a known over-refusal (decisions 9860, 10058): a cursor holding an `&mut Node` out of the list's enum payload and an `&mut Int` beside it, written through its node, is still tied to the list's shapes
// `l`'s type `List` holds a variant (`Top`) and carries no borrow, and `Node` lies in a payload of `Top`, so `ncursor`'s result keeps the tie to `l`'s shape (R-ShapeStable clauses 7 and 10). The write of `c.n.s` changes `Slot`'s variant, in whose payload an `Int` lies, so the cursor's `&mut Int` may point into it and the write retires a node `c` depends on (clause 11). `c.k` points at `l.k`, outside every shape, so the run is quiet and no monitor fires; Rust accepts it. Pinned so a change that keeps the tie only for a pointee holding both a variant and a borrow shows as a verdict change (decision 10058).
//~ ERROR R-Escape @15
struct Leaf: forget copy { v: Int }
enum Slot: forget copy { Full(Leaf), Empty }
struct Node: forget copy { v: Int, s: Slot }
enum Top: forget copy { Has(Node), Not }
struct List: forget copy { head: Top, k: Int }
struct NCursor: forget { n: &mut Node, k: &mut Int }
fn ncursor(l: &mut List) -> NCursor { match &mut l.head { Has(n) => NCursor { n: n, k: &mut l.k }, Not => loop { () } } }
fn main() -> Int {
    let l = List { head: Has(Node { v: 4, s: Full(Leaf { v: 1 }) }), k: 3 };
    let c = ncursor(&mut l);
    c.n.s = Empty;
    *c.k
}
