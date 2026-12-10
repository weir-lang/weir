// corpus.md §5.W.17 R-canon-terminates-handed-on ❌ R-Canon: a canonical clause installs its own trait and hands the capability to a function, which performs on it (decision 3815)
// R-canon-terminates-recursive with the perform in `via`: the clause names `h` only as `via`'s capability argument, so clause 9 cannot tell which op runs and gives the installation an edge to every clause of every canonical handler of `Less`, none descending (R-Canon clauses 6 and 9, through clause 3). `via` performs on a capability parameter, which is no edge of the divergence call graph, so without that edge no cycle would be seen. No monitor watches divergence: the unchecked run recurses until its fuel ends.
//~ UNCHECKED inconclusive fuel
//~ ERROR R-Canon @15
effect Less<Self_> {
    tail op less(__self: &Self_, other: &Self_) -> Bool terminates;
}
struct K: forget copy { k: Int }
fn via<T>[L: Less<T>](a: &T, b: &T) -> Bool { L.less(a, b) }
handler Less__K for Less<K> {
    tail less(__self: &K, other: &K) {
        if __self.k < other.k { with h = canon Less<K> { via<K>[h](__self, other) } } else { false }
    }
}
canon Less<K> = Less__K;
fn main() -> Int {
    let x = K { k: 1 };
    let y = K { k: 2 };
    if with h = canon Less<K> { h.less(&x, &y) } { 1 } else { 0 }
}
