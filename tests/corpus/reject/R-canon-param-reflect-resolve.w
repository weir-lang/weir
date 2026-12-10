// corpus.md §5.K.168 R-canon-param-reflect-resolve ❌ R-Canon: `canon<U: reflect(Eq)> Eq<P<U>> = Show<U>` does not resolve `Eq<P<Int>>`: `Int` is no struct or enum, so it does not satisfy `U: reflect(Eq)`
// Decision 2621. Resolution holds a declaration parameter's `reflect` bound as it holds its kinds; before, only its `canon` bounds were read. `Show`'s clause reflects nothing, so unchecked the run ends in an outcome.
//~ ERROR R-Canon @15
effect Eq<Self_> { tail op eq(a: &Self_, b: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(a: &Int, b: &Int) { *a == *b } }
canon Eq<Int> = EqInt;
struct P<U>: forget copy { u: Int }
handler Show<T: reflect(Eq)> for Eq<P<T>> { tail eq(a: &P<T>, b: &P<T>) { true } }
canon<U: reflect(Eq)> Eq<P<U>> = Show<U>;
fn f<T: canon(Eq)>(t: T) -> Int {
    let b = with h = canon Eq<T> { h.eq(&t, &t) };
    destroy t;
    if b { 1 } else { 0 }
}
fn main() -> Int { f<P<Int>>(P<Int> { u: 1 }) }
