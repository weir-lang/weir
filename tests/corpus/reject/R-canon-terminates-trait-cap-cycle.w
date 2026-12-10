// corpus.md §5.W.17 R-canon-terminates-trait-cap-cycle ❌ R-Canon: two `terminates` traits whose canonical handlers install each other at a growing type, one through a written `canon` installation and one through a trait capability (decision 2063)
// `Less__Pair<A>` takes `Key: Key<A>`, which an installation supplies by resolution (R-Canon clause 5); at `A = K` that is `Key__K`, whose clause installs `canon Less<Pair<K>>` again. The trait-capability edge runs at `A`, strictly inside `Pair<A>` (structural), but the written installation runs at `Pair<K>`, not inside `K`, and hands `less` `&p`, a fresh local rather than a part of `*__self` (not descending), so the cycle descends neither a type nor a value and both handlers serve no trait with a `terminates` op (R-Canon clauses 6 and 9, reported through clause 3 at each `canon`; decision 3815). No monitor watches divergence: the unchecked run recurses until the interpreter's depth limit.
//~ UNCHECKED inconclusive depth
effect Key<Self_> {
    tail op key(__self: &Self_) -> Int terminates;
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
    tail key(__self: &K) {
        let p = Pair<K> { a: *__self, b: *__self };
        let r = if with h = canon Less<Pair<K>> { h.less(&p, &p) } { 1 } else { 0 };
        destroy p;
        r
    }
}

//~ ERROR R-Canon @32
//~ ERROR R-Canon @38
canon Key<K> = Key__K;

handler Less__Pair<A>[Key: Key<A>] for Less<Pair<A>> {
    tail less(__self: &Pair<A>, other: &Pair<A>) { Key.key(&__self.a) < Key.key(&other.a) }
}

canon<A: canon(Key)> Less<Pair<A>> = Less__Pair<A>;

fn smaller<T>[Less: Less<T>](a: &T, b: &T) -> Bool within realtime { Less.less(a, b) }

fn main() -> Int {
    let x = Pair<K> { a: K { k: 1 }, b: K { k: 5 } };
    let r = if with __h1 = canon Less<Pair<K>> { smaller<Pair<K>>[__h1](&x, &x) } { 1 } else { 0 };
    destroy x;
    r
}
//| trait Key {
//|     fn key(&self) -> Int terminates;
//| }
//|
//| trait Less {
//|     fn less(&self, other: &Self) -> Bool terminates;
//| }
//|
//| struct K: copy { k: Int }
//|
//| struct Pair<A> { a: A, b: A }
//|
//| impl Key for K {
//|     fn key(&self) -> Int {
//|         let p = Pair { a: *self, b: *self };
//|         if p.less(&p) { 1 } else { 0 }
//|     }
//| }
//|
//| impl<A: Key> Less for Pair<A> {
//|     fn less(&self, other: &Pair<A>) -> Bool { self.a.key() < other.a.key() }
//| }
//|
//| fn smaller<T: Less>(a: &T, b: &T) -> Bool within realtime {
//|     a.less(b)
//| }
//|
//| fn main() -> Int {
//|     let x = Pair { a: K { k: 1 }, b: K { k: 5 } };
//|     if smaller(&x, &x) { 1 } else { 0 }
//| }
