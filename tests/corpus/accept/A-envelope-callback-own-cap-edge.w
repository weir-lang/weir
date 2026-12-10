// corpus.md §5.J A-envelope-callback-own-cap-edge ✅ R-Envelope: a callback whose envelope admits no edge aborts through its own capability parameter, supplied by the callee
// A closure binds its capability parameters as a `with` binds its capability, one level outside its body: its edges through them are taken where each call supplies them (R-Call clause 3), here `run`'s `with`, not the callback's (R-Envelope clause 1). The `effect-row` monitor charges no edge toward an instance a callback's call supplies to the callback (decision 7111). Value 0, trace `caught`.
//~ OUTCOME value 0
//~ TRACE caught
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn run(f: fn[c: Throw]() -> Unit within edges {}) -> Unit { with t = Catch { f[t]() } }
fn main() -> Int { run(fn[c: Throw] || -> Unit { c.throw("x") }); 0 }
