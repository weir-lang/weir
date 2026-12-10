// corpus.md §5.K.196 A-mut-gate-generic-clause-unknown-path ✅ R-Spawn: A-mut-gate-generic-clause-field-regions with the callback taking `&mut Pair<I>` from `pass(&mut __self.p)`, whose result lends `__self.p` at a further step no loan knows: the storage below the known steps, a `Pair<I>`, bounds the regions it reaches (decision 4062)
// (kills `src/check/expr.rs:2844:17: delete match arm (super::places::Step::Any, _) in Checker<'p>::ty_at_path`, as of c44e5395, under which the unknown step lost the place's type: R-Spawn, `peek` writes `type F` and `type I`)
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
fn pass<T>(x: &mut T) -> &mut T { x }
fn peek<I, F>(g: fn(&mut Pair<I>, &mut F) -> Unit, o: &mut Pair<I>, f: &mut F) -> Unit { g(o, f) }
struct Pair<I>: destruct { a: I, b: I }
struct Map<I, F>: destruct { inner: I, f: F, p: Pair<I> }
handler Iter__Map<I: owned, F: owned, A, B>[it: Iter<I, A> row {diverge}, f: Fn1<F, A, B> row {diverge}] for Iter<Map<I, F>, B> {
    tail next(__self: &mut Map<I, F>) {
        peek<I, F>(|o: &mut Pair<I>, q: &mut F| -> Unit { () }, pass<Pair<I>>(&mut __self.p), &mut __self.f);
        match it.next(&mut __self.inner) { Some(x) => Some<B>(f.call(&mut __self.f, x)), None => None<B>() }
    }
}
canon<I: owned canon(Iter<A>), F: owned canon(Fn1<A, B>), A, B> Iter<Map<I, F>, B> = Iter__Map<I, F, A, B>;
struct Sq: destruct {}
handler Fn1__Sq for Fn1<Sq, Int, Int> { tail call(__self: &mut Sq, a: Int) { a *% a } }
canon Fn1<Sq, Int, Int> = Fn1__Sq;
fn main() -> Int {
    let m = Map<Count, Sq> { inner: Count { n: 0, max: 4 }, f: Sq {}, p: Pair<Count> { a: Count { n: 0, max: 0 }, b: Count { n: 0, max: 0 } } };
    with h = canon Iter<Map<Count, Sq>, Int> { sum<Map<Count, Sq>>[h](&mut m) }
}
