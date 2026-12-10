// corpus.md §5.H.6 R-conform-tail-throw ❌ R-Conform Core W reports R-Bound (decision 125)
// the clauses are checked once, inference narrows the bound that would remove the error, and R-Bound is at the `with` whose capability or body does not satisfy the handler's bounds.
// --- shared setup ---
effect Config { tail op get(key: Str) -> Str; }
fn read_file[t: Throw](key: Str) -> Str { t.throw("missing") }
// --- case ---
//~ ERROR R-Bound @9
handler FileConfig[t: Throw] for Config { tail get(key: Str) { read_file[t](key) } }
fn main[t: Throw]() -> Str { with c = FileConfig[t] { c.get("x") } }
//| effect Config { fn get(key: &str) -> String; }             // tail
//| handler FileConfig for Config { fn get(&self, key: &str) -> String { read_file(key)? } }  // outer throw escapes
