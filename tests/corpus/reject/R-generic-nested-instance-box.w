// corpus.md §5.V R-generic-nested-instance-box ❌ W-ExplicitDrop
//~ ERROR W-ExplicitDrop @8
// `W<W<Box[_] W<Int>>>` owns a `Box` through the inner `W<Box[_] W<Int>>`, another instance of `W` (W-ExplicitDrop clause 1).
//~ UNCHECKED violation explicit-drop
struct W<T: forget>: forget { v: T }
fn main[a: Alloc]() -> Int {
    let b = new[a] W<Int> { v: 1 };
    let w = W<W<Box[_] W<Int>>> { v: W<Box[_] W<Int>> { v: b } };
    0
}
