// corpus.md §5.K.203 R-unused-cap-with-shadows ❌ R-UnusedCap × a `with` binder: a capability parameter shadowed by a `with` of the same name, whose body performs only on the `with`'s capability, is unused
// `f`'s `c: Log` is never performed on: the body's `c.log(1)` names the capability `with c = L` binds, which scopes over the body only (`named_in` binds it there), so the parameter is R-UnusedCap.
//~ ERROR R-UnusedCap @6
effect Log { tail op log(x: Int) -> Unit; }
handler L for Log { tail log(x: Int) { () } }
fn f[c: Log]() -> Int { with c = L { c.log(1) }; 3 }
fn main() -> Int { with c = L { f[c]() } }
