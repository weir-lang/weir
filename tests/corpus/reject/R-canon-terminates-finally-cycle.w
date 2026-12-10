// corpus.md §5.W.17 R-canon-terminates-finally-cycle ❌ R-Canon: a canonical clause installs a handler whose `finally` installs the canonical handler again (decision 3815)
// `PingK`'s clause installs `T` (a written `with`, which may run any of `T`'s clauses and its `finally`), and `T`'s `finally` performs `ping` through `canon Ping<K>` on a fresh local: clause 9's graph gives every clause of `T` what its `finally` installs, so `PingK` lies on a cycle that is neither structural nor descending (R-Canon clauses 6 and 9, through clause 3), and `T`, on it, has `diverge` (R-NoAmbient clause 1), which the `with` charges to `ping` (the note). No monitor watches divergence: the unchecked run recurses until the interpreter's depth limit.
//~ UNCHECKED inconclusive depth
//~ ERROR R-Canon @19
effect Ping<Self_> { tail op ping(__self: &Self_) -> Int terminates; }
effect Tick { tail op tick() -> Unit; }
struct K: forget copy { k: Int }
handler T for Tick {
    tail tick() { () }
    finally {
        let k = K { k: 1 };
        let r = with h = canon Ping<K> { h.ping(&k) };
        ()
    }
}
handler PingK for Ping<K> {
    tail ping(__self: &K) { with t = T { __self.k } }
}
canon Ping<K> = PingK;
fn main() -> Int {
    let x = K { k: 1 };
    with h = canon Ping<K> { h.ping(&x) }
}
