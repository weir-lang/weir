// corpus.md §5.W.17 A-canon-adapter-nested-quiet ✅ R-Canon: an adapter over a nested trait capability is within the trait bound: the nested capability lends what its own bound's ops lend, here nothing (decision 3861; formerly R-Canon)
// `Iter__Doubled`'s `next` writes back through `&mut Doubled<I>` what `Iter.next` may store through `&mut I`. Read at any handler of `Iter<I>`, that may be a Δ_inst state; R-Canon clause 3 compares at the Δ_inst that adds nothing, where the nested capability is `Iter`'s trait bound, whose ops lend nothing, so the result is the bound's. Four steps of `Count` doubled: value 20.
//~ OUTCOME value 20
effect Iter<Self_> { tail op next(__self: &mut Self_) -> Option<Int>; }
struct Count: destruct { n: Int, max: Int }
handler Iter__Count for Iter<Count> {
    tail next(__self: &mut Count) {
        if __self.n < __self.max { __self.n = __self.n +% 1; Some<Int>(__self.n) } else { None<Int>() }
    }
}
canon Iter<Count> = Iter__Count;
struct Doubled<I>: destruct { inner: I }
handler Iter__Doubled<I>[it: Iter<I>] for Iter<Doubled<I>> {
    tail next(__self: &mut Doubled<I>) {
        match it.next(&mut __self.inner) { Some(x) => Some<Int>(x +% x), None => None<Int>() }
    }
}
canon<I: canon(Iter)> Iter<Doubled<I>> = Iter__Doubled<I>;
fn main() -> Int {
    let d = Doubled<Count> { inner: Count { n: 0, max: 4 } };
    let s = 0;
    for k in 0..8 {
        match with h = canon Iter<Doubled<Count>> { h.next(&mut d) } {
            Some(x) => { s = s +% x },
            None => (),
        }
    };
    s
}
//| trait Iter { fn next(&mut self) -> Option<Int>; }
//| struct Doubled<I> { inner: I }
//| impl<I: Iter> Iter for Doubled<I> {
//|     fn next(&mut self) -> Option<Int> {
//|         match self.inner.next() { Some(x) => Some(x +% x), None => None }
//|     }
//| }
