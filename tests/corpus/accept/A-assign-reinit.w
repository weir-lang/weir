// corpus.md §5.K.1 A-assign-reinit ✅ W-ExplicitDrop Assigning to a moved local reinitialises it, and assigning over a plain value drops nothing


//~ OUTCOME value 4
struct Ast: forget { n: Int }
fn main[alloc: Alloc, fr: Free]() -> Int {
    let k = 1;
    k = 2;
    let b = new[alloc] Ast { n: 1 };
    destroy b;
    b = new[alloc] Ast { n: k };
    let n = b.n;
    destroy b;
    n +% k
}
//| let k = 1; k = 2;
//| let b = new[alloc] Ast { n: 1 }; destroy b;
//| b = new[alloc] Ast { n: k }; … destroy b
