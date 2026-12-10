// corpus.md §5.T A-call-cursor-payload-own-write ✅ R-ShapeStable clause 11: a cursor holding an `&mut Node` out of the list's enum payload writes a variant inside its node and stays usable
// `Node` lies in a payload of `List`'s `Top`, so `ncursor`'s result keeps the tie to `l`'s shape (R-ShapeStable clauses 7 and 10). The write of `c.n.s` changes a variant inside `*c.n` and no shape enclosing it, and an `&mut Node` cannot borrow into a `Slot` (no `Node` lies in one), so the assignment retires no node `c` depends on (clause 11, decision 9980). The case was R-Escape, pinned as a known over-refusal by decision 9863, until that rule met it on the merge (decision 9802); Rust accepts it.
//~ OUTCOME value 4
struct Leaf: forget copy { v: Int }
enum Slot: forget copy { Full(Leaf), Empty }
struct Node: forget copy { v: Int, s: Slot }
enum Top: forget copy { Has(Node), Not }
struct List: forget copy { head: Top }
struct NCursor: forget { n: &mut Node }
fn ncursor(l: &mut List) -> NCursor { match &mut l.head { Has(n) => NCursor { n: n }, Not => loop { () } } }
fn main() -> Int {
    let l = List { head: Has(Node { v: 4, s: Full(Leaf { v: 1 }) }) };
    let c = ncursor(&mut l);
    c.n.s = Empty;
    c.n.v
}
