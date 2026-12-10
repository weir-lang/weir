// corpus.md §5.K.14 R-rc-realtime ❌ R-BoundSupply: `rc` allocates through an `Alloc`, and the caller supplies the root `Alloc`, whose clause row `{heap, block, halt}` `realtime` excludes (decision 386's witness, now at the supply: `realtime`'s names are open); the destroy frees through `al` (decision 637)
//~ ERROR R-BoundSupply @10
//~ UNCHECKED violation effect-row
struct P: forget { x: Int }
fn f[al: Alloc]() -> Int within realtime {
    let c = rc[al](P { x: 1 });
    destroy[] c;
    1
}
fn main[al: Alloc]() -> Int { f[al]() }
