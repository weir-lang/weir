// corpus.md §5.P.1 R-bound-free-region ❌ R-Home

// `fn d[f: Free](b: Box[_] P) -> Unit { destroy b }` is checked once, with `f` serving its ambient region `_`. `main` calls `d[f](b)` with the root `Free`, which ties that region to `main`'s ambient region, while `b` is in arena `a`. R-Home at the call: argument 1 is in region `a`, but `f` sets the call's ambient region to `_` (§8.1).
//~ ERROR R-Home @10
struct P: forget { x: Int }
fn d[f: Free](b: Box[_] P) -> Unit { destroy b }
fn main[f: Free, al: Alloc]() -> Unit {
    let a = arena[al]();
    let b = with a { new[a.alloc] P { x: 1 } };
    d[f](b)
}
//~ UNCHECKED violation region-identity
