// corpus.md §5.K.208 A-escape-a-borrow-given-to-the-boxed-closure-of-a-generic-struct ✅ `apply` hands `x` to the closure in `h`, whose type keeps nothing of its argument, so `o` is free once `h` is destroyed
// Found by breaking the self-hosted check: with a mutant of `keeps_in` (gain.weir) it told otherwise, and no other case showed it.
//~ OUTCOME value 10
struct H<T>: destruct { g: Box[heap] dyn fn(T) -> Int }
fn apply<T>(x: T, h: &H<T>) -> Int { let g = &h.g; g(x) }
fn main[al: Alloc]() -> Int {
    let h = H<&mut Int> { g: dyn[al] |p: &mut Int| -> Int { *p } };
    let o = 5;
    let n = apply<&mut Int>(&mut o, &h);
    destroy h;
    let t = &o;
    n +% *t
}
