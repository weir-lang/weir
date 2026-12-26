// corpus.md §5.K.207 R-bound-limit-glue-by-a-supplied-drop ❌ R-BoundSupply: `helper` runs within a limit without `diverge` and hands its `T` to a function that destroys it by `Free`; the caller's `T` has a destructor that loops
// A `drops` bound says what the glue is given, not that it does no more.
//~ ERROR R-BoundSupply @7
struct Spin: destruct { n: Int } drop[] { let i = 0; loop { if i < self.n { i = i +% 1 } else { break } } }
fn mid<T: drops {Free}>[Free: Free](v: T) -> Unit { destroy[Free] v }
fn helper<T: drops {Free}>[Free: Free](v: T) -> Unit within names only {Free} ground {heap, block, halt} { mid<T>[Free](v) }
fn main[Free: Free]() -> Int { helper<Spin>[Free](Spin { n: 3 }); 0 }
