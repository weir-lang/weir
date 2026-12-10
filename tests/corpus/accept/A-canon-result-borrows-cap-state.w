// corpus.md §5.K.45 A-canon-result-borrows-cap-state ✅ A canonical handler whose op may hand out a borrow of its Δ_inst capability's state: the trait bound's `get` declares as much
// `GetInt.get` returns what `c.peek()` returns, which may borrow `I`'s state; the trait bound's `get` performs `In` too, so its declared result may borrow a capability's state (`cap_lends`), and an installation's result depends on `c` (R-canon-result-borrows-cap-state-outlives). Within the bound (decision 748). Value 5.
//~ OUTCOME value 5
effect In { tail op peek() -> &Int; }
handler I(n: Int) for In { tail peek() { &self.n } }
effect Get<Self_> { tail op get(__self: &Self_) -> &Int row {In}; }
handler GetInt[c: In] for Get<Int> { tail get(__self: &Int) { c.peek() } }
canon Get<Int> = GetInt;
fn main() -> Int {
    let z = 0;
    with c = I(5) {
        with g = canon Get<Int>[c] { let r = g.get(&z); *r }
    }
}
