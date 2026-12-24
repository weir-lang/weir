// corpus.md §5.J R-envelope-inner-own-params ❌ R-Envelope: a closure handing an op of its capability parameter a callback that suspends on a captured `b` is handed on (decision 16150)
// Its holder supplies the parameter, here from around `b`'s `with`, and does not see the record, so such a closure is only called by name (clause 14).
//~ ERROR R-Envelope @12
//~ UNCHECKED violation ambient
// --- shared setup ---
effect O { once op o(f: fn() -> Int) -> Int; }
effect I { once op i() -> Int; }
handler HO for O shared { once o(f: fn() -> Int) cont k { let x = f() on_abort { cancel k }; resume k(x) } }
handler HI for I shared { once i() cont k { resume k(3) } }
fn f[c: O shared](g: fn[c: O shared any]() -> Int) -> Int { g[c]() }
fn main() -> Int { with a = HO { with b = HI { f[a](
    fn[c: O shared any] || -> Int { c.o(|| -> Int { b.i() }) }
) } } }
