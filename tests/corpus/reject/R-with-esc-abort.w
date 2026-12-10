// corpus.md §5.K.4 R-with-esc-abort ❌ R-Conform The inner handler's clause throws through `t`; ω_esc propagates past its `with` into the tail clause (R-With, R-Conform); Core W reports R-Bound

// Core W reports R-Bound (decision 125): the clauses are checked once, inference narrows the bound that would remove the error, and R-Bound is at the `with` whose capability or body does not satisfy the handler's bounds.
//~ ERROR R-Bound @10
handler Catch for Throw { raise throw(m: Str) { "default" } }
effect Config { fallible op get(key: Str) -> Str; }
handler FileConfig[t: Throw] for Config { fallible get(key: Str) { t.throw("missing") } }
effect Lookup { tail op find(key: Str) -> Str; }
handler Cached[t: Throw] for Lookup { tail find(key: Str) { with c = FileConfig[t] { c.get(key) } } }
fn main() -> Str { with x = Catch { with l = Cached[x] { l.find("k") } } }
//| handler Catch for Throw { raise throw(m: Str) { "default" } }
//| effect Config { fallible op get(key: Str) -> Str; }
//| handler FileConfig[t: Throw] for Config { fallible get(key: Str) { t.throw("missing") } }
//| effect Lookup { tail op find(key: Str) -> Str; }
//| handler Cached[t: Throw] for Lookup { tail find(key: Str) { with c = FileConfig[t] { c.get(key) } } }
//| fn main() -> Str { with x = Catch { with l = Cached[x] { l.find("k") } } }
