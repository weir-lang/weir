// corpus.md §5.W.17 A-canon-terminates-mixed ✅ a trait declaring one op `terminates` and one not: the canonical handler loops only in the clause of the op not declared `terminates` (decision 655)
// R-Canon clause 3 holds a clause to `terminates` per op; the trait bound still diverges through `wait`, so the capability's clause row has `diverge` and no `realtime` function may be given it. Value 3.
//~ OUTCOME value 3
effect Show<Self_> {
    tail op width(__self: &Self_) -> Int terminates;
    tail op wait(__self: &Self_) -> Int;
}

struct K: forget copy {
    k: Int,
}

handler Show__K for Show<K> {
    tail width(__self: &K) { __self.k }
    tail wait(__self: &K) { loop {} }
}

canon Show<K> = Show__K;

fn width_of<T>[Show: Show<T>](a: &T) -> Int { Show.width(a) }

fn main() -> Int {
    let x = K { k: 3 };
    with __h1 = canon Show<K> { width_of<K>[__h1](&x) }
}
//| trait Show {
//|     fn width(&self) -> Int terminates;
//|     fn wait(&self) -> Int;
//| }
//|
//| struct K: copy { k: Int }
//|
//| impl Show for K {
//|     fn width(&self) -> Int { self.k }
//|     fn wait(&self) -> Int { loop { } }
//| }
