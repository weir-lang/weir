// corpus.md §5.K.196 A-mut-gate-canon-scope-param-bound ✅ R-Canon clause 5: A-mut-gate-generic-clause-borrowed-local's `Map` installed inside `total<I: canon(Iter<Int>), F: canon(Fn1<Int, Int>)>`: resolving `canon Iter<Map<I, F>, Int>` binds the declaration's `A` through `I`'s bound in scope, `Int`, so `I: canon(Iter<A>)` holds
// (kills `src/check/reflect.rs:849:9: replace Checker<'p>::scope_args -> Option<Vec<Ty>> with None` and `with Some(vec![])`, and `src/check/reflect.rs:850:57: replace == with != in Checker<'p>::scope_args`, as of 84896eb4, under which `I`'s bound gave no arguments, `A` stayed unbound and the installation was R-Canon, "no canonical handler of `Iter<I, A>` serves `I: canon(Iter<A>)`") Value 1 + 4 + 9 + 16.
//~ OUTCOME value 30
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
effect Fn1<Self_, A, R> { tail op call(__self: &mut Self_, a: A) -> R; }
struct Count: destruct { n: Int, max: Int }
handler Iter__Count for Iter<Count, Int> {
    tail next(__self: &mut Count) {
        if __self.n < __self.max { __self.n = __self.n +% 1; Some<Int>(__self.n) } else { None<Int>() }
    }
}
canon Iter<Count, Int> = Iter__Count;
fn sum<I>[it: Iter<I, Int> row {diverge}](x: &mut I) -> Int {
    let s = 0;
    loop { match it.next(x) { Some(v) => { s = s +% v }, None => { return s } } }
}
fn both<I, F>(o: &Option<&mut I>, f: &mut F) -> Unit { () }
struct Map<I, F>: destruct { inner: I, f: F }
handler Iter__Map<I: owned, F: owned, A, B>[it: Iter<I, A> row {diverge}, f: Fn1<F, A, B> row {diverge}] for Iter<Map<I, F>, B> {
    tail next(__self: &mut Map<I, F>) {
        let o = Some<&mut I>(&mut __self.inner);
        both<I, F>(&o, &mut __self.f);
        match it.next(&mut __self.inner) { Some(x) => Some<B>(f.call(&mut __self.f, x)), None => None<B>() }
    }
}
canon<I: owned canon(Iter<A>), F: owned canon(Fn1<A, B>), A, B> Iter<Map<I, F>, B> = Iter__Map<I, F, A, B>;
struct Sq: destruct {}
handler Fn1__Sq for Fn1<Sq, Int, Int> { tail call(__self: &mut Sq, a: Int) { a *% a } }
canon Fn1<Sq, Int, Int> = Fn1__Sq;
fn total<I: owned canon(Iter<Int>), F: owned canon(Fn1<Int, Int>)>(m: &mut Map<I, F>) -> Int {
    with h = canon Iter<Map<I, F>, Int> { sum<Map<I, F>>[h](m) }
}
fn main() -> Int {
    let m = Map<Count, Sq> { inner: Count { n: 0, max: 4 }, f: Sq {} };
    total<Count, Sq>(&mut m)
}
