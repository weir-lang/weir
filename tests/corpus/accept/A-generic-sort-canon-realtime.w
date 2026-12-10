// corpus.md §5.W.17 A-generic-sort-canon-realtime ✅ a trait-bounded function under `realtime` given the canonical impl of a trait whose op is declared `terminates` (decision 655; formerly R-BoundSupply, decision 652)
// The trait bound's clause for a `terminates` op does not diverge, so the canonical capability's clause row is the trait row alone, within `realtime` (R-BoundSupply); `Less__K` is held to the declaration by R-Canon clause 3 (R-canon-terminates-loop). Value 1.
//~ OUTCOME value 1
effect Less<Self_> {
    tail op less(__self: &Self_, other: &Self_) -> Bool terminates;
}

struct K: forget copy {
    k: Int,
}

handler Less__K for Less<K> {
    tail less(__self: &K, other: &K) { __self.k < other.k }
}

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
//| fn smaller<T: Less>(a: &T, b: &T) -> Bool within realtime {
//|     a.less(b)
//| }
