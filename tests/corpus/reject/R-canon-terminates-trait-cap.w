// corpus.md §5.W.17 R-canon-terminates-trait-cap ❌ R-Canon: a canonical handler of a `terminates` trait performs its type parameter's impl of a trait not declared `terminates` (decision 655)
// The installation nests `canon Key<A>`, whose trait bound diverges, and the trait bound of `Less` would carry none of it: only a nested trait whose every op is `terminates`, or a row capability, may make a `terminates` clause diverge (R-Canon clause 3). No monitor watches divergence: the unchecked run spins in `Key__K` until its fuel ends.
//~ UNCHECKED inconclusive fuel
effect Key<Self_> {
    tail op key(__self: &Self_) -> Int;
}

effect Less<Self_> {
    tail op less(__self: &Self_, other: &Self_) -> Bool terminates;
}

struct K: forget copy {
    k: Int,
}

struct Pair<A>: destruct {
    a: A,
    b: A,
}

handler Key__K for Key<K> {
    tail key(__self: &K) { loop {} }
}

canon Key<K> = Key__K;

handler Less__Pair<A>[Key: Key<A>] for Less<Pair<A>> {
    tail less(__self: &Pair<A>, other: &Pair<A>) { Key.key(&__self.a) < Key.key(&other.a) }
}

//~ ERROR R-Canon @32
canon<A: canon(Key)> Less<Pair<A>> = Less__Pair<A>;

fn smaller<T>[Less: Less<T>](a: &T, b: &T) -> Bool within realtime { Less.less(a, b) }

fn main() -> Int {
    let x = Pair<K> { a: K { k: 1 }, b: K { k: 5 } };
    let y = Pair<K> { a: K { k: 1 }, b: K { k: 7 } };
    if with __h1 = canon Less<Pair<K>> { smaller<Pair<K>>[__h1](&x, &y) } { 1 } else { 0 }
}
//| impl<A: Key> Less for Pair<A> {
//|     fn less(&self, other: &Pair<A>) -> Bool { self.a.key() < other.a.key() }
//| }
