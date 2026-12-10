// corpus.md §5.D.1 R-handler-generic-cap-param-wrong-targ ❌ W-Cap
// `Keep<Bool>[u]` with `u: Use<Int>`: `u` must handle `Use<Bool>`, the instance its parameter names (decision 265).
//~ ERROR W-Cap @16
//~ UNCHECKED ill-formed
effect Use<T: forget copy> { tail op use_it(v: T) -> Unit; }
handler Show for Use<Int> {
    tail use_it(v: Int) { if v == 7 { event("seven") } else { event("other") } }
}
effect Rd { tail op read() -> Int; }
handler Keep<T: forget copy>[u: Use<T>](v: T) for Rd {
    tail read() { 0 }
    finally { u.use_it(self.v) }
}
fn main() -> Int {
    with u = Show {
        with h = Keep<Bool>[u](true) {
            0
        }
    }
}
