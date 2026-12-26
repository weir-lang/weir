// corpus.md §5.K.207 R-const-named-where-a-type-argument-is-ended ❌ R-TypeBound: `t` names the `const` `N`, whose own code has no fault: that `own` ends a `Box` it cannot free is told of `t`, and keeps `N` from no value
// Found in a surface program, beside the self-hosted check: a fault told once every body was judged was laid on every item, so `N` had no value and all that named it went unjudged.
//~ ERROR R-TypeBound @7
//~ UNCHECKED violation ambient
fn own<U>(a: U, b: U) -> U { destroy a; b }
fn t[Alloc: Alloc]() -> Int {
    let n = own<Box[_] Int>(new[Alloc](1), new[Alloc](2));
    destroy n;
    let x = array_ref(&N, 0usize);
    *x
}
fn main[al: Alloc]() -> Int { t[al]() }
const N: Array[1] Int = [1];
