// corpus.md §5.J R-bound-generic-destroy-within ❌ R-BoundSupply: a generic `g<T>` destroys its `T` inside a `within names only {} ground {heap, block}` block, and `main` calls `g<D>`, `D`'s glue looping (decision 6841)
// The block runs `T`'s glue, charged where `g` is instantiated, out of view in `g`: as for a capability its own parameter brought, the block is admitted only where `g` is limited within its limit, whose callers then hold the glue (R-BoundSupply clause 4). Unchecked, the run loops inside the block (fuel).
//~ ERROR R-BoundSupply @8
//~ UNCHECKED inconclusive fuel
struct D: destruct { n: Int } drop { loop { } }
limit tight = names only {} ground {heap, block};
fn g<T>(x: T) -> Int {
    within tight { destroy x };
    1
}
fn main() -> Int { g<D>(D { n: 1 }) }
