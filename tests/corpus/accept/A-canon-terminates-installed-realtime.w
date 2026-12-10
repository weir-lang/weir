// corpus.md §5.K.47 A-canon-terminates-installed-realtime ✅ R-Canon: a `realtime` function installs the canonical impl of a trait whose op is `terminates`: the installation's `with` effect has no `diverge` (decision 655)
// (kills `src/check/eff.rs:1257:9: replace Eff::diverge_through_caps_only with ()`) As A-generic-sort-canon-realtime with the `with` inside `pick`. Value 1.
//~ OUTCOME value 1
effect Less<Self_> {
    tail op less(__self: &Self_, other: &Self_) -> Bool terminates;
}
struct K: forget copy { k: Int }
handler Less__K for Less<K> {
    tail less(__self: &K, other: &K) { __self.k < other.k }
}
canon Less<K> = Less__K;
fn smaller<T>[Less: Less<T>](a: &T, b: &T) -> Bool within realtime { Less.less(a, b) }
fn pick(x: &K, y: &K) -> Bool within realtime { with h = canon Less<K> { smaller<K>[h](x, y) } }
fn main() -> Int {
    let x = K { k: 1 };
    let y = K { k: 2 };
    if pick(&x, &y) { 1 } else { 0 }
}
