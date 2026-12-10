// corpus.md §5.K.70 R-handle-mut-spawn-repointed-ref-replace-whole ❌ W-Type: R-spawn-repointed-ref-shared's former neighbour: `o = &mut c.slot` re-points an `&mut` into the storage of the `Ref` `c`, which no `&mut` may point into (K2)
// Formerly A-spawn-repointed-ref-replace-whole (value 0, 2 or a halt), R-ShapeStable's precision for an `&mut` re-pointed through a `Ref`: the child matched `*o` with a wildcard payload and replaced it whole. Under decision 82 (decision 7711) no `&mut` is made into storage an `Rc` or `Ref` reaches (K2), so the re-pointing itself is rejected, with or without the child that read `*o` before (dropped as incidental); that storage is written by assignment (`c.slot = Empty`) or a built-in.
//~ ERROR W-Type @13
enum Opt: forget copy { Full(Int), Empty }
struct Cell: forget copy { slot: Opt }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let c = alloc_ref(a, Cell { slot: Full(4) });
    let l = Full(1);
    with io = LocalExecutor {
        {
            let o = &mut l;
            o = &mut c.slot;
            io.readable();
            o = &mut l;
            ()
        };
        match c.slot { Full(x) => x, Empty => 0 }
    }
}
