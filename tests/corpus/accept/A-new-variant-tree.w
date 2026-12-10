// corpus.md §5.T A-new-variant-tree ✅ `new[c] V(…)` boxes an enum variant and `&*b` borrows a box's contents, so a recursive enum needs no wrapper struct (`value 42`)

// `new[alloc] Node(…)` allocates the variant in `alloc`'s region, its `home` (R-Home clause 9); `new[alloc] Empty` boxes a nullary variant. `match &*t` borrows the box's contents, which depend on `t` as a field through it does, and `destroy t` runs the active variant's glue down the tree, freeing each box (decision 451).
//~ OUTCOME value 42
enum Tree: destruct { Leaf(Int), Node(Box[home] Tree, Box[home] Tree), Empty }
fn sum(t: &Tree) -> Int {
    match &*t {
        Leaf(n) => *n,
        Node(l, r) => sum(&**l) +% sum(&**r),
        Empty => 0,
    }
}
fn main[alloc: Alloc, fr: Free]() -> Int {
    let t = new[alloc] Node(new[alloc] Leaf(3), new[alloc] Node(new[alloc] Empty, new[alloc] Leaf(39)));
    let s = sum(&*t);
    destroy t;
    s
}
//| enum Tree { Leaf(Int), Node(Box<Tree> in home, Box<Tree> in home), Empty }
//| fn sum(t: &Tree) -> Int { match &*t { Leaf(n) => *n, Node(l, r) => sum(&**l) + sum(&**r), Empty => 0 } }
//| let t = new Node(new Leaf(3), new Node(new Empty, new Leaf(39)));
