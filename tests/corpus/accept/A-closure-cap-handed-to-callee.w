// corpus.md §5.K.116 A-closure-cap-handed-to-callee ✅ W-FnValue: a closure with a capability parameter handed to a function that supplies the capability, and on to another
// `twice` calls its parameter in a `with` body and hands it to `inner`, which does the same; each literal's function exists only per direct call (decision 410), so native lowering builds `twice` and `inner` per literal handed to them (decision 1000; before it, outside the slice). Value 1511, trace `lit, lit`.
//~ OUTCOME value 1511
//~ TRACE lit, lit
effect Use { tail op use_it(v: Int) -> Int; }
handler Add(n: Int) for Use { tail use_it(v: Int) { v +% self.n } }
fn inner(f: fn[u: Use]() -> Int) -> Int { with u = Add(10) { f[u]() } }
fn twice(f: fn[u: Use]() -> Int) -> Int {
    let a = with u = Add(1) { f[u]() };
    a +% inner(f)
}
fn main() -> Int {
    let g = fn[u: Use] || -> Int { u.use_it(2) };
    let x = twice(g);
    x *% 100 +% twice(fn[u: Use] || -> Int { event("lit"); u.use_it(0) })
}
