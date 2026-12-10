// corpus.md §5.W.17 A-canon-terminates-pair-realtime ✅ a generic canonical impl of a `terminates` trait performing its type parameter's impl of the same trait, under `realtime` (decision 655)
// The nested trait capability `Less: Less<A>` is an installation of a trait whose every op is `terminates`, so divergence through it is the trait bound's, not the clause's own (R-Canon clause 3). Value 1.
//~ OUTCOME value 1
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

handler Less__K for Less<K> {
    tail less(__self: &K, other: &K) { __self.k < other.k }
}

canon Less<K> = Less__K;

handler Less__Pair<A>[Less: Less<A>] for Less<Pair<A>> {
    tail less(__self: &Pair<A>, other: &Pair<A>) {
        if Less.less(&__self.a, &other.a) { true } else { Less.less(&__self.b, &other.b) }
    }
}

canon<A: canon(Less)> Less<Pair<A>> = Less__Pair<A>;

fn smaller<T>[Less: Less<T>](a: &T, b: &T) -> Bool within realtime { Less.less(a, b) }

fn main() -> Int {
    let x = Pair<K> { a: K { k: 1 }, b: K { k: 5 } };
    let y = Pair<K> { a: K { k: 1 }, b: K { k: 7 } };
    if with __h1 = canon Less<Pair<K>> { smaller<Pair<K>>[__h1](&x, &y) } { 1 } else { 0 }
}
//| impl<A: Less> Less for Pair<A> {
//|     fn less(&self, other: &Pair<A>) -> Bool {
//|         if self.a.less(&other.a) { true } else { self.b.less(&other.b) }
//|     }
//| }
