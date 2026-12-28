// corpus.md §5.K R-escape-result-borrows-through-a-handle-parameter ❌ R-Escape: the region of `y` is one that its caller may end, and the result is a borrow of what `y` leads to, which names none
//~ ERROR R-Escape @6
//~ ERROR R-Escape @7
//~ UNCHECKED violation region-liveness
struct Node: forget { v: Int }
fn go(y: Ref[_] Node) -> &Node { &*y }
fn main[al: Alloc]() -> Int { let a = arena[al](); let r = go(alloc_ref(a, Node { v: 1 })); destroy a; r.v }
