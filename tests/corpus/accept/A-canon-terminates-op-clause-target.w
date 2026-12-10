// corpus.md §5.W.17 A-canon-terminates-op-clause-target ✅ R-Canon: an installation's edge for an op past a handler's first clause goes to that op's clause alone, not to the nodes numbered before it (decision 3850)
// `HA`'s `f` installs `B` and performs `b1`, its second op: clause 9's edge goes to `HB`'s `b1` node only. `HA` is the unit just before `HB`, so a target range reaching back from `b1`'s node (`- i` for `+ i`) would take in `HA`'s own `f` node: a cycle that is neither structural nor descending through a `terminates` clause (R-Canon clauses 6 and 9). Value 1. (kills `src/check/index.rs:2657:33: replace + with - in recursive_units`)
//~ OUTCOME value 1
effect A<Self_> { tail op f(__self: &Self_) -> Int terminates; }
effect B<Self_> {
    tail op b0(__self: &Self_) -> Int terminates;
    tail op b1(__self: &Self_) -> Int terminates;
}
struct K: forget copy { k: Int }
handler HA for A<K> {
    tail f(__self: &K) { with h = canon B<K> { h.b1(__self) } }
}
handler HB for B<K> {
    tail b0(__self: &K) { 0 }
    tail b1(__self: &K) { 1 }
}
canon A<K> = HA;
canon B<K> = HB;
fn main() -> Int { let x = K { k: 1 }; with h = canon A<K> { h.f(&x) } }
