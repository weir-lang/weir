// corpus.md §5.W.17 A-lend-bytes-clause-item ✅ R-Spawn, R-Loan: a generic adapter's clause hands its closure `&mut __self.f` beside `x`, a byte view its inner cursor lent (`Option<&{__self} Slice u8>` of `&mut __self.inner`): a byte view holds no borrow and no code, so in a generic handler's clause it lends its one loan's place, the field `inner`, as a type-parameter value does, and of `*__self` reaches only `type I`, not the closure's `type F` (R-Loan clause 20, R-Spawn clause 15; decision 5360). Before, compared by node, it reached all of `Map<I, F>`'s regions: R-Spawn, `call` writes `type F`
// `Halves` lends its bytes, then all but the first, so the lengths 8 … 1 pass `Len`, which counts its calls: 100 for each length of 4 or more, the call count (6, 7, 8) for the rest.
//~ OUTCOME value 521
effect Lend<Self_> { tail op next(__self: &mut Self_) -> Option<&{__self} Slice u8>; }
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
effect Fn1<Self_, A, R> { tail op call(__self: &mut Self_, a: A) -> R; }
struct Halves: forget { rest: &Slice u8 }
handler Lend__Halves for Lend<Halves> {
    tail next(__self: &mut Halves) {
        let b = __self.rest;
        let n = bytes_len(b);
        if n < 1usize { return None<&{__self} Slice u8>() } else { () };
        __self.rest = slice(b, 1usize, n);
        Some<&{__self} Slice u8>(slice(b, 0usize, n))
    }
}
canon Lend<Halves> = Lend__Halves;
fn sum<I>[it: Iter<I, Int> row {diverge}](x: &mut I) -> Int {
    let s = 0;
    loop { match it.next(x) { Some(v) => { s = s +% v }, None => { return s } } }
}
struct Map<I, F>: destruct { inner: I, f: F }
handler Iter__Map<I, F: owned, B>[it: Lend<I> row {diverge}, f: Fn1<F, &Slice u8, B> row {diverge}] for Iter<Map<I, F>, B> {
    tail next(__self: &mut Map<I, F>) {
        match it.next(&mut __self.inner) { Some(x) => Some<B>(f.call(&mut __self.f, x)), None => None<B>() }
    }
}
canon<I: canon(Lend), F: owned canon(Fn1<&Slice u8, B>), B> Iter<Map<I, F>, B> = Iter__Map<I, F, B>;
struct Len: destruct { calls: Int }
handler Fn1__Len for Fn1<Len, &Slice u8, Int> {
    tail call(__self: &mut Len, a: &Slice u8) { __self.calls = __self.calls +% 1; if bytes_len(a) < 4usize { __self.calls } else { 100 } }
}
canon Fn1<Len, &Slice u8, Int> = Fn1__Len;
fn main() -> Int {
    let m = Map<Halves, Len> { inner: Halves { rest: b"abcdefgh" }, f: Len { calls: 0 } };
    with h = canon Iter<Map<Halves, Len>, Int> { sum<Map<Halves, Len>>[h](&mut m) }
}
