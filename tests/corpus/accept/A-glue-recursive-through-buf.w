// corpus.md §5.G A-glue-recursive-through-buf ✅ R-NoAmbient clause 2: destroying a `Tree` whose children are a `Buf<Tree>` performs no `diverge`, as destroying a recursive enum through `Box` never did (decision 871)
// The neighbour of R-glue-recursive-field-diverges that decision 871 leaves accepted: the recursion runs through `Buf`'s glue, which has no body on a cycle (it names no struct of its own), and through `Tree`, which has no glue body; destroying finite, acyclically owned data ends. Before decision 871 every `Buf`'s glue was its own successor, so this was R-Residual while `enum List { Nil, Cons(Int, Box[home] List) }` was accepted. Value 7.
//~ OUTCOME value 7
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity};
limit nodiv = names only {Free} ground {};
struct Tree: destruct { v: Int, kids: Buf<Tree[home]>[home] }
fn drop_tree<r: region>[f: Free[r]](t: Tree[r]) -> Unit within nodiv { destroy[f] t }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a {
        let t = Tree { v: 1, kids: buf_with_capacity<Tree[a]>[a.alloc](1usize) };
        drop_tree[a.free](t);
    };
    7
}
