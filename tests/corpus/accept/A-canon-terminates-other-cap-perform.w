// corpus.md §5.W.17 A-canon-terminates-other-cap-perform ✅ R-Canon: a canonical installation's edges go to the clauses of the ops performed on its own capability; a perform on another capability inside its body adds none (decision 3850)
// `HA`'s `f` installs `B` as `h` and performs `b0`, and inside that body installs `C` as `g` and performs `c0`: clause 9 gives `f` edges to `HB`'s `b0` and, through `g`'s own installation, `HC`'s `c0`, not to `b1`, which installs `A` and performs `f` on a fresh local. Counting `g.c0` as an op performed on `h` would run every clause of `HB` (`c0` names none of them), closing the cycle `f`–`b1`, neither structural nor descending, through `terminates` clauses (R-Canon clauses 6 and 9). Value 4. (kills `src/check/index.rs:2831:51: replace match guard c == cap with true in performs`)
//~ OUTCOME value 4
effect A<Self_> { tail op f(__self: &Self_) -> Int terminates; }
effect B<Self_> {
    tail op b0(__self: &Self_) -> Int terminates;
    tail op b1(__self: &Self_) -> Int terminates;
}
effect C<Self_> { tail op c0(__self: &Self_) -> Int terminates; }
struct K: forget copy { k: Int }
handler HA for A<K> {
    tail f(__self: &K) {
        with h = canon B<K> {
            let a = h.b0(__self);
            with g = canon C<K> { g.c0(__self) } +% a
        }
    }
}
handler HB for B<K> {
    tail b0(__self: &K) { 0 }
    tail b1(__self: &K) {
        let y = K { k: 0 };
        with h = canon A<K> { h.f(&y) }
    }
}
handler HC for C<K> { tail c0(__self: &K) { 2 } }
canon A<K> = HA;
canon B<K> = HB;
canon C<K> = HC;
fn main() -> Int {
    let x = K { k: 1 };
    let a = with h = canon A<K> { h.f(&x) };
    let b = with h = canon B<K> { h.b1(&x) };
    a +% b
}
