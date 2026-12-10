// corpus.md §5.W.17 A-iter-filter-drops-item ✅ R-Canon, R-DropRow: a `Filter` whose item type may need glue destroys a rejected item; the `canon` declaration's own `A` is held where it resolves, here at `Res`, whose glue needs no capability (decision 5210; R-DropRow at the declaration from decision 4064)
// The clause destroys `x` when the predicate rejects it, with the trait row as its pool (R-Canon clause 11). `A` is a parameter of the declaration: each resolution holds its instance's glue to that pool, here `Iter`'s empty row, which `Res`'s event-only glue needs no more of. Items 1, 2, 3: `Filter` drops 1, `count` sums and drops 2 and 3.
// --- shared setup ---
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
effect Fn1<Self_, A, R> { tail op call(__self: &mut Self_, a: A) -> R; }
struct Filter<I, P>: destruct { inner: I, p: P }
handler Iter__Filter<I, P, A>[it: Iter<I, A> row {diverge}, p: Fn1<P, &A, Bool> row {diverge}] for Iter<Filter<I, P>, A> {
    tail next(__self: &mut Filter<I, P>) {
        loop {
            match it.next(&mut __self.inner) {
                Some(x) => { if p.call(&mut __self.p, &x) { return Some<A>(x) } else { () }; destroy x },
                None => { return None<A>() },
            }
        }
    }
}
canon<I: canon(Iter<A>), P: canon(Fn1<&A, Bool>), A> Iter<Filter<I, P>, A> = Iter__Filter<I, P, A>;
struct Upto: destruct { n: Int, max: Int }
struct Big: forget {}
struct Res: destruct { n: Int } drop { event("drop") }
handler Iter__Gen for Iter<Upto, Res> {
    tail next(__self: &mut Upto) {
        if __self.n < __self.max { __self.n = __self.n +% 1; Some<Res>(Res { n: __self.n }) } else { None<Res>() }
    }
}
canon Iter<Upto, Res> = Iter__Gen;
handler Fn1__Big for Fn1<Big, &Res, Bool> { tail call(__self: &mut Big, a: &Res) { a.n > 1 } }
canon Fn1<Big, &Res, Bool> = Fn1__Big;
fn count<I>[it: Iter<I, Res> row {diverge}](x: &mut I) -> Int {
    let s = 0;
    loop { match it.next(x) { Some(v) => { s = s +% v.n; destroy v }, None => { return s } } }
}
// --- case ---
//~ OUTCOME value 5
//~ TRACE drop, drop, drop
fn main() -> Int {
    let f = Filter<Upto, Big> { inner: Upto { n: 0, max: 3 }, p: Big {} };
    let r = with it = canon Iter<Filter<Upto, Big>, Res> { count<Filter<Upto, Big>>[it](&mut f) };
    destroy f;
    r
}
