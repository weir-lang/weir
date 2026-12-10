// corpus.md §5.T A-destroy-caps-recursive-glue ✅ accepted since `Alloc : Free` (decision 637): the nested glue's lexical `Free` is `main`'s `al`. Was R-DropRow
enum Opt: destruct { Full(Box[home] Node), Empty }
struct Node: destruct { next: Opt } drop[f: Free] { () }
fn main[al: Alloc]() -> Int {
    let s = arena[al]();
    let leaf = with s { new[s.alloc] Node { next: Empty } };
    let root = Node { next: Full(leaf) };
    destroy[s.free] root;
    0
}
