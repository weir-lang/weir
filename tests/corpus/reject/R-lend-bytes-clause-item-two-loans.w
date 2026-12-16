// corpus.md §5.W.17 R-lend-bytes-clause-item-two-loans ❌ R-Loan, R-Spawn: A-lend-bytes-clause-item with the item pulled from `__self.inner` or `__self.spare` by turns, so the view holds two loans, neither taken through the other: it lends no one place, is compared by node, and reaches all of `*__self`, `type F` included (R-Loan clauses 17, 20, R-Spawn clause 15; decision 5360; a precision limit this case pins)
// Static only: the two cursors and the closure are distinct fields, so the run, `--unchecked`, is value 233 with no violation.
//~ ERROR R-Loan @28
//~ ERROR R-Spawn @28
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
struct Map<I, F>: destruct { inner: I, spare: I, f: F, odd: Bool }
handler Iter__Map<I, F: owned, B>[it: Lend<I> row {diverge}, f: Fn1<F, &Slice u8, B> row {diverge}] for Iter<Map<I, F>, B> {
    tail next(__self: &mut Map<I, F>) {
        __self.odd = if __self.odd { false } else { true };
        let o = if __self.odd { it.next(&mut __self.inner) } else { it.next(&mut __self.spare) };
        match o { Some(x) => Some<B>(f.call(&mut __self.f, x)), None => None<B>() }
    }
}
canon<I: canon(Lend), F: owned canon(Fn1<&Slice u8, B>), B> Iter<Map<I, F>, B> = Iter__Map<I, F, B>;
struct Len: destruct { calls: Int }
handler Fn1__Len for Fn1<Len, &Slice u8, Int> {
    tail call(__self: &mut Len, a: &Slice u8) { __self.calls = __self.calls +% 1; if bytes_len(a) < 4usize { __self.calls } else { 100 } }
}
canon Fn1<Len, &Slice u8, Int> = Fn1__Len;
fn main() -> Int {
    let m = Map<Halves, Len> { odd: false, inner: Halves { rest: b"abcd" }, spare: Halves { rest: b"efgh" }, f: Len { calls: 0 } };
    with h = canon Iter<Map<Halves, Len>, Int> { sum<Map<Halves, Len>>[h](&mut m) }
}
