// corpus.md §5.V R-generic-discard-abstract ❌ R-Forget
// An abstract `T: forget` is not linear, so `discard x` is rejected (R-Forget; explicit-drop monitor when `x: T` is `Box[a] P` whose storage is never destroyed).
//~ ERROR R-Forget @6
//~ UNCHECKED violation explicit-drop
struct P: forget { x: Int }
fn drop_it<T: forget>(x: T) -> Unit { discard x }
fn main[al: Alloc]() -> Unit {
    let a = arena[al]();
    let b = with a { new[a.alloc] P { x: 1 } };
    drop_it<Box[a] P>(b)
}
