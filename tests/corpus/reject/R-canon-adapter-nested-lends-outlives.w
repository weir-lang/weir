// corpus.md §5.W.17 R-canon-adapter-nested-lends-outlives ❌ R-Escape: A-canon-adapter-nested-quiet's boundary: a nested trait whose bound lends its row capability's state (row `{In}`) makes the adapter's installation result depend on that capability
// `GetWrap`'s `get` returns what `g.get` returns; `Get`'s trait bound performs `In` (its row), so its result may borrow a capability's state, and so may the adapter's at the Δ_inst that adds nothing. `p` kept past `c`'s `with` is R-Escape, as at a plain canonical handler (R-canon-result-borrows-cap-state-outlives, decision 3861). Unchecked, `*p` reads `c`'s ended state (object-liveness monitor).
//~ ERROR R-Escape @18
//~ ERROR R-Escape @20
//~ UNCHECKED violation object-liveness
effect In { tail op peek() -> &Int; }
handler I(n: Int) for In { tail peek() { &self.n } }
effect Get<Self_> { tail op get(__self: &Self_) -> &Int row {In}; }
handler GetInt[c: In] for Get<Int> { tail get(__self: &Int) { c.peek() } }
canon Get<Int> = GetInt;
struct Wrap<T>: destruct { inner: T }
handler GetWrap<T>[g: Get<T>] for Get<Wrap<T>> { tail get(__self: &Wrap<T>) { g.get(&__self.inner) } }
canon<T: canon(Get)> Get<Wrap<T>> = GetWrap<T>;
fn main() -> Int {
    let z = Wrap<Int> { inner: 0 };
    let p = &z.inner;
    with c = I(5) {
        with g = canon Get<Wrap<Int>>[c] { p = g.get(&z); };
    };
    *p
}
