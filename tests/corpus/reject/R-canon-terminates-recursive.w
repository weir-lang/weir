// corpus.md §5.W.17 R-canon-terminates-recursive ❌ R-Canon: a canonical handler of a trait with a `terminates` op installs itself again in that op's clause (decision 655)
// The installation inside the clause is checked as the trait bound, which does not diverge, so no flow sees the recursion: the handler lies on a cycle of the divergence call graph, which R-Canon clause 3 rejects for a trait declaring a `terminates` op. No monitor watches divergence: the unchecked run recurses until its fuel ends.
//~ UNCHECKED inconclusive fuel
effect Less<Self_> {
    tail op less(__self: &Self_, other: &Self_) -> Bool terminates;
}

struct K: forget copy {
    k: Int,
}

handler Less__K for Less<K> {
    tail less(__self: &K, other: &K) {
        if __self.k < other.k { with __h1 = canon Less<K> { __h1.less(__self, other) } } else { false }
    }
}

//~ ERROR R-Canon @19
canon Less<K> = Less__K;

fn smaller<T>[Less: Less<T>](a: &T, b: &T) -> Bool within realtime { Less.less(a, b) }

fn main() -> Int {
    let x = K { k: 1 };
    let y = K { k: 2 };
    if with __h1 = canon Less<K> { smaller<K>[__h1](&x, &y) } { 1 } else { 0 }
}
//| impl Less for K {
//|     fn less(&self, other: &K) -> Bool {
//|         if self.k < other.k { self.less(other) } else { false }
//|     }
//| }
