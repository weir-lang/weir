// corpus.md §5.K.196 A-mut-gate-generic-clause-field-regions ✅ R-Spawn, R-Loan: A-iter-map-generic-items whose clause first hands `peek` a `Some<&mut I>(&mut __self.inner)` beside `&mut __self.f`, with a callback writing both: in a generic handler's clause the option lends the field `inner`, whose type `I` is all the region storage it reaches of `*__self` (R-Spawn clause 15, R-Loan clause 20; decision 4062)
// (kills `src/check/expr.rs:2841:9: replace Checker<'p>::ty_at_path -> Option<Ty> with None`, `2845:17: delete match arm (super::places::Step::Field(f), Ty::Named(n, home, args))` in `ty_at_path` and `2830:21: delete match arm (LocalKind::Referent, Ty::Borrow(_, t, _))` in `Checker<'p>::reached_regions`, as of c44e5395, under which the option reached all of `Map<I, F>`'s regions: R-Spawn, `peek` writes `type F` and `type I`)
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
fn peek<I, F>(g: fn(Option<&mut I>, &mut F) -> Unit, o: Option<&mut I>, f: &mut F) -> Unit { g(o, f) }
struct Map<I, F>: destruct { inner: I, f: F }
handler Iter__Map<I: owned, F: owned, A, B>[it: Iter<I, A> row {diverge}, f: Fn1<F, A, B> row {diverge}] for Iter<Map<I, F>, B> {
    tail next(__self: &mut Map<I, F>) {
        peek<I, F>(|o: Option<&mut I>, q: &mut F| -> Unit { () }, Some<&mut I>(&mut __self.inner), &mut __self.f);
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
