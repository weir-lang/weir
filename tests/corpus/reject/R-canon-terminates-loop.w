// corpus.md §5.W.17 R-canon-terminates-loop ❌ R-Canon: a canonical handler of a trait whose op is declared `terminates` loops in that op's clause (decision 655)
// The trait bound's clause for `less` does not diverge, so an installation's capability may be supplied under `realtime` (A-generic-sort-canon-realtime); each canonical handler is held to the declaration (R-Canon clause 3). No monitor watches divergence: the unchecked run spins until its fuel ends.
//~ UNCHECKED inconclusive fuel
effect Less<Self_> {
    tail op less(__self: &Self_, other: &Self_) -> Bool terminates;
}

struct K: forget copy {
    k: Int,
}

handler Less__K for Less<K> {
    tail less(__self: &K, other: &K) { loop {} }
}

//~ ERROR R-Canon @17
canon Less<K> = Less__K;

fn smaller<T>[Less: Less<T>](a: &T, b: &T) -> Bool within realtime { Less.less(a, b) }

fn main() -> Int {
    let x = K { k: 1 };
    let y = K { k: 2 };
    if with __h1 = canon Less<K> { smaller<K>[__h1](&x, &y) } { 1 } else { 0 }
}
//| trait Less {
//|     fn less(&self, other: &Self) -> Bool terminates;
//| }
//|
//| impl Less for K {
//|     fn less(&self, other: &K) -> Bool { loop { } }
//| }
