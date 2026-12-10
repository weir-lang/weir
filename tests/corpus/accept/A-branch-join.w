// corpus.md §5.K.1 A-branch-join ✅ W-ExplicitDrop If both branches agree that a value is still owned, it stays owned after the join, and a `forget` value may be moved on one branch only


//~ OUTCOME value 1
struct Ast: forget { n: Int }
struct Cnt: forget { n: Int }
fn eat(c: Cnt) -> Unit { () }
fn main[alloc: Alloc, fr: Free]() -> Int {
    let b = new[alloc] Ast { n: 1 };
    let c = Cnt { n: 0 };
    if b.n == 1 { eat(c) } else { () };
    let n = b.n;
    destroy b;
    n
}
//| if b.n == 1 { eat(c) } else { () };
//| let n = b.n; destroy b;
