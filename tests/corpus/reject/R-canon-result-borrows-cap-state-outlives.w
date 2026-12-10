// corpus.md §5.K.45 R-canon-result-borrows-cap-state-outlives ❌ R-Escape: an installation's result that may borrow its row capability's state does not outlive it
//~ ERROR R-Escape @15
//~ ERROR R-Escape @17
// A-canon-result-borrows-cap-state with the result kept past `c`'s `with`: the trait bound's `get` may hand out a borrow of `In`'s state, so `p` depends on `c` (decision 748). Unchecked, `*p` reads `c`'s ended state (object-liveness monitor).
//~ UNCHECKED violation object-liveness
effect In { tail op peek() -> &Int; }
handler I(n: Int) for In { tail peek() { &self.n } }
effect Get<Self_> { tail op get(__self: &Self_) -> &Int row {In}; }
handler GetInt[c: In] for Get<Int> { tail get(__self: &Int) { c.peek() } }
canon Get<Int> = GetInt;
fn main() -> Int {
    let z = 0;
    let p = &z;
    with c = I(5) {
        with g = canon Get<Int>[c] { p = g.get(&z); };
    };
    *p
}
