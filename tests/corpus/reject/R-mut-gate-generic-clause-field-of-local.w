// corpus.md §5.K.196 R-mut-gate-generic-clause-field-of-local ❌ R-Loan: A-mut-gate-generic-clause-borrowed-local handing `&t.a`, a field of a local `t` holding a type-parameter value that lends `__self.inner`, beside `&mut __self.f`: compared by node, `t` reaching `*__self`, since only a borrow of a whole local holding such a value lends what that value lends (`content_place`; R-Loan clause 20, decisions 4062, 5071, 5072; a precision limit this case pins)
// (kills `src/check/loans.rs:865:13: replace || with && in Checker<'_>::content_place`, as of a07f4012, under which a borrow of a field path of a variable lent that variable's value's place, and the program was accepted; decision 5072 moved it into a clause, where `content_place` applies)
//~ ERROR R-Loan @23
struct Two<A>: forget { a: A, n: Int }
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
        let t = Two<Option<&mut I>> { a: Some<&mut I>(&mut __self.inner), n: 0 };
        both<I, F>(&t.a, &mut __self.f);
        match it.next(&mut __self.inner) { Some(x) => Some<B>(f.call(&mut __self.f, x)), None => None<B>() }
    }
}
canon<I: owned canon(Iter<A>), F: owned canon(Fn1<A, B>), A, B> Iter<Map<I, F>, B> = Iter__Map<I, F, A, B>;
struct Sq: destruct {}
handler Fn1__Sq for Fn1<Sq, Int, Int> { tail call(__self: &mut Sq, a: Int) { a *% a } }
canon Fn1<Sq, Int, Int> = Fn1__Sq;
fn main() -> Int {
    let m = Map<Count, Sq> { inner: Count { n: 0, max: 4 }, f: Sq {} };
    with h = canon Iter<Map<Count, Sq>, Int> { sum<Map<Count, Sq>>[h](&mut m) }
}
