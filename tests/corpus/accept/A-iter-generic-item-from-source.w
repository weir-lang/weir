// corpus.md §5.W.17 A-iter-generic-item-from-source ✅ R-HandOut clause 7, R-Escape: a generic iterator over a borrowed source hands out copies of the borrows that source holds; a generic consumer keeps the last one past its iterator's end, and the item borrows what the source borrows (decision 4094)
// `PairIter<T>` holds `&Pair<T>` and its clause reads `__self.p.a`, a `T` read out of storage, so it hands out what the pair holds (parametricity, R-HandOut clause 7). `last` destroys its iterator and returns the item: the item borrows what `j` held (the `&p` loan and through it `k`, `m`), not `j`. `*r` reads `m` while `p` lives: 4 + 3, value 7.
//~ OUTCOME value 7
// --- shared setup ---
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
struct Pair<T: copy>: forget { a: T, b: T }
struct PairIter<T: copy>: forget { p: &Pair<T>, i: Int }
handler Iter__PairIter<T: copy> for Iter<PairIter<T>, T> {
    tail next(__self: &mut PairIter<T>) {
        if __self.i == 0 { __self.i = 1; Some<T>(__self.p.a) }
        else if __self.i == 1 { __self.i = 2; Some<T>(__self.p.b) }
        else { None<T>() }
    }
}
canon<T: copy> Iter<PairIter<T>, T> = Iter__PairIter<T>;
fn last<I, T: copy>[it: Iter<I, T> row {diverge}](i: I, d: T) -> T {
    let j = i;
    let r = d;
    loop { match it.next(&mut j) { Some(x) => { r = x }, None => { destroy j; return r } } }
}
fn main() -> Int {
    let k = 3;
    let m = 4;
    let z = 0;
    let p = Pair<&Int> { a: &k, b: &m };
    let r = with it = canon Iter<PairIter<&Int>, &Int> { last<PairIter<&Int>, &Int>[it](PairIter<&Int> { p: &p, i: 0 }, &z) };
    *r +% k
}
