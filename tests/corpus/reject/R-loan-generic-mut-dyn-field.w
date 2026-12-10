// corpus.md §5.S.2 R-loan-generic-mut-dyn-field ❌ R-Loan: an `&mut` handed at a type parameter to a callee holding a `dyn` box that takes it, in a struct field (hole 6584)
// `apply<T>` reaches `h.g`, a `Box[heap] dyn fn(T) -> Int`, through `&H<T>`: a parameter holding code that names `T` (`holds_code`), so the call of `apply<&mut Int>` writes everything through `&mut o` (decision 6584) and `*t` is R-Loan; unchecked, frozen-referent observes the box's write.
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct H<T>: destruct { g: Box[heap] dyn fn(T) -> Int }
fn apply<T>(x: T, h: &H<T>) -> Int { let g = &h.g; g(x) }
fn main[al: Alloc, fr: Free]() -> Int {
    let o = 5;
    let h = H<&mut Int> { g: dyn[al] |p: &mut Int| -> Int { *p = 6; 0 } };
    let t = &o;
    let n = apply<&mut Int>(&mut o, &h);
    let m = *t;
    destroy[fr] h;
    n +% m
}
