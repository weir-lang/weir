// corpus.md §5.K.203 R-unused-cap-closure-cap-shadows ❌ R-UnusedCap × a closure's capability parameter: a capability parameter shadowed by a closure literal's capability parameter of the same name, whose body performs only on that one, is unused
// `g`'s `c: Log` is never performed on: the literal `fn[c: Log] || …`'s `c.log(1)` names the literal's own capability parameter, which scopes over its body only (`named_in` binds it there), so `g`'s is R-UnusedCap.
//~ ERROR R-UnusedCap @7
effect Log { tail op log(x: Int) -> Unit; }
handler L for Log { tail log(x: Int) { () } }
fn run(f: fn[c: Log]() -> Int) -> Int { with q = L { f[q]() } }
fn g[c: Log]() -> Int { run(fn[c: Log] || -> Int { c.log(1); 1 }) }
fn main() -> Int { with c = L { g[c]() } }
