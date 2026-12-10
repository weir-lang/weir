// corpus.md §5.K.70 R-handle-mut-type-walk-backedge-shape-replace ❌ W-Type: R-type-walk-backedge-shape-ref's former neighbour: `o = &mut (*x0).e` re-points an `&mut` into the storage of the `Ref` `x0`, which no `&mut` may point into (K2)
// Formerly A-type-walk-backedge-shape-replace (value 0 or a halt), R-ShapeStable's precision (decision 7290): the child matched `*o` with a wildcard payload and replaced it whole after `wr` overwrote the far enum. Under decision 82 (decision 7711) no `&mut` is made into storage an `Rc` or `Ref` reaches (K2), so the re-pointing itself is rejected, with or without the child that matched `*o` before (dropped as incidental); that storage is written by assignment, as `wr` writes `(*q).e`.
//~ ERROR W-Type @18
enum Opt: forget copy { Full(Int), Empty }
struct D0: forget { back: Option<Ref[home] D0>, e: Opt, v: Int }
fn wr(h: &D0) -> Int {
    match &(*h).back { Some(q) => { (*q).e = Empty; 0 }, None => { 0 } }
}
fn main[a: Alloc]() -> Int {
    let lv = Full(1);
    let ar = arena[a]();
    let x0 = alloc_ref(ar, D0 { back: None<Ref[ar] D0>, e: Full(4), v: 0 });
    let x1 = D0 { back: Some<Ref[ar] D0>(x0), e: Full(5), v: 0 };
    let v = with io = LocalExecutor {
        {
            let o = &mut lv;
            let u = wr(&x1);
            o = &mut (*x0).e;
            io.readable();
            o = &mut lv;
            0
        }
    };
    v
}
