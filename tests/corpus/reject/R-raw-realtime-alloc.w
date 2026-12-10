// corpus.md §5.W.2 R-raw-realtime-alloc ❌ R-BoundSupply

// `alloc_raw` performs `alloc` on `al`: `realtime`'s names admit the op, so `f` is not rejected on its own, but the root `Alloc` `main` supplies for `al` has clause row `{heap, block, halt}`, outside `realtime`'s ground (R-BoundSupply).
//~ ERROR R-BoundSupply @10
//~ UNCHECKED violation effect-row
fn f[al: Alloc]() -> Int within realtime {
    let p = alloc_raw<Int>[al](1usize);
    0
}
fn main[al: Alloc]() -> Int { f[al]() }
