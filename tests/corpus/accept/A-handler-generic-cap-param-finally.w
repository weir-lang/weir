// corpus.md §5.D.1 A-handler-generic-cap-param-finally ✅ W-Type
// `Keep<T>[u: Use<T>](v: T)` instantiated at `Int`: in `Keep`'s body instance, whose facts the `with` instantiates, its `finally` sees `u` at `Use<T>`, the instance its parameter names, as it sees `self.v: T`. Before decision 265 `u` kept the supplied `Use<Int>` while `self.v` stayed `T` (`expected Int, found T`, a wrong rejection).
//~ OUTCOME value 0
//~ TRACE seven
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
        with h = Keep<Int>[u](7) {
            0
        }
    }
}
