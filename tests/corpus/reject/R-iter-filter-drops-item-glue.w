// corpus.md §5.W.17 R-iter-filter-drops-item-glue ❌ R-DropRow: A-iter-filter-drops-item at an item whose glue needs `Fs`, which `Iter`'s empty row cannot supply to the clause dropping a rejected item
// Decision 5210: the declaration's own `A` is held where it resolves (R-Canon clause 11): the installation in `main` instantiates `canon Iter<Filter<I, P>, A>` at `A = Res`, and `Res`'s glue needs `Fs`. `count` destroys the items it keeps with its own `fs`; unchecked, the clause destroys item 1 with no `Fs` (ambient monitor).
//~ ERROR R-DropRow @41
//~ UNCHECKED violation ambient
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
effect Fs { tail op close(x: Int) -> Unit; }
handler FsLog for Fs { tail close(x: Int) { event("close") } }
struct Res: destruct { n: Int } drop[fs: Fs] { fs.close(self.n) }
handler Iter__Gen for Iter<Upto, Res> {
    tail next(__self: &mut Upto) {
        if __self.n < __self.max { __self.n = __self.n +% 1; Some<Res>(Res { n: __self.n }) } else { None<Res>() }
    }
}
canon Iter<Upto, Res> = Iter__Gen;
handler Fn1__Big for Fn1<Big, &Res, Bool> { tail call(__self: &mut Big, a: &Res) { a.n > 1 } }
canon Fn1<Big, &Res, Bool> = Fn1__Big;
fn count<I>[it: Iter<I, Res> row {diverge}, fs: Fs](x: &mut I) -> Int {
    let s = 0;
    loop { match it.next(x) { Some(v) => { s = s +% v.n; destroy v }, None => { return s } } }
}
// --- case ---
fn main() -> Int {
    with fs = FsLog {
        let f = Filter<Upto, Big> { inner: Upto { n: 0, max: 3 }, p: Big {} };
        let r = with it = canon Iter<Filter<Upto, Big>, Res> { count<Filter<Upto, Big>>[it, fs](&mut f) };
        destroy f;
        r
    }
}
