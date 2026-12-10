// corpus.md §5.L.4 A-closure-capture-copy-no-borrow ✅ R-closure-capture-later-borrow's neighbour: the capture copied into another holds no borrow by its type (decision 346)
// Default path: value 9.
//~ OUTCOME value 9
struct V: forget copy { v: Int }
fn bump(q: &mut V) -> Unit { q.v = 9 }
fn main() -> Int {
    let z = V { v: 0 };
    {
        let e = V { v: 7 };
        let f = || -> Unit { z = e; };
        bump(&mut e);
        f();
        ()
    };
    z.v
}
