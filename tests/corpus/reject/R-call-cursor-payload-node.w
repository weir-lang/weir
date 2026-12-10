// corpus.md §5.T R-call-cursor-payload-node ❌ R-Loan: a cursor holding an `&mut Node` out of the list's enum payload stays tied to that payload, so a variant change through the list while the cursor is live ends it
// `Node` lies in a payload of `List`'s `Slot`, so the call ties the cursor to the list's shape (R-ShapeStable clauses 7 and 10, decision 9860); writing `l.head` while `c` is live ends the loan `c` holds, and the later read through `c` would read a payload that is gone.
//~ ERROR R-Loan @14
//~ UNCHECKED violation shape
struct Node: forget copy { v: Int }
enum Slot: forget copy { Full(Node), Empty }
struct List: forget copy { head: Slot }
struct NCursor: forget { n: &mut Node }
fn ncursor(l: &mut List) -> NCursor { match &mut l.head { Full(n) => NCursor { n: n }, Empty => loop { () } } }
fn main() -> Int {
    let l = List { head: Full(Node { v: 4 }) };
    let c = ncursor(&mut l);
    l.head = Empty;
    c.n.v
}
