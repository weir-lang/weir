// corpus.md §5.J R-bound-root-main-index-panic ❌ R-BoundSupply: `main` within `realtime` indexes out of bounds on the root `Panic`
// The surface's implicit `Panic` of an index (`v[i]`) elaborates to `array_get[Panic]`, so it is `main`'s capability parameter, which the root supplies with its row `{heap, block, io, halt}`. Unchecked, `effect-row` fires at the out-of-bounds panic (BoundHunt m05).
//~ ERROR R-BoundSupply @5
//~ UNCHECKED violation effect-row
fn main[p: Panic]() -> Int within realtime { let v = [1, 2, 3]; let i: usize = 5usize; array_get[p](&v, i) }
//| fn main() -> Int within realtime with Panic { let v = [1, 2, 3]; let i = 5; v[i] }
