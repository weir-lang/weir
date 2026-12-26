// corpus.md §5.K.208 A-escape-a-mut-given-to-a-boxed-closure-keeps-nothing ✅ R-Escape: `apply` gives its `T`, an `&mut Int`, to a closure that a struct holds in a box, whose type says that it keeps nothing: `o` is free once `h` is gone
// Found by breaking the self-hosted check: with a mutant of `keeps_in` (gain.weir) it told otherwise, and no other case showed it.
//~ OUTCOME value 0
struct H<T>: destruct { g: Box[heap] dyn fn(T) -> Int }
fn apply<T>(x: T, h: &H<T>) -> Int { let g = &h.g; g(x) }
fn main[al: Alloc]() -> Int {
    let o = 5;
    let h = H<&mut Int> { g: dyn[al] |p: &mut Int| -> Int { 0 } };
    let n = apply<&mut Int>(&mut o, &h);
    destroy h;
    let t = &o;
    n
}
