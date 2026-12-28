// corpus.md §5.V R-envelope-closure-hands-its-own-capability-such-a-callback ❌ R-Envelope: a closure performs on its own capability `c` with a callback that suspends on `b`, and is called with an `a` whose `with` is around that of `b`
//~ ERROR R-Envelope @15
//~ UNCHECKED violation ambient
effect O { once op o(f: fn() -> Int) -> Int; }
effect I { once op i() -> Int; }
handler HO for O shared { once o(f: fn() -> Int) cont k { let x = f() on_abort { cancel k }; resume k(x) } }
handler HI for I shared { once i() cont k { resume k(3) } }
handler HJ(v: Int) for I shared { once i() cont k { resume k(self.v) } }
effect F { fallible op x() -> Int; }
handler HF for F { fallible x() { abort(7) } }
effect G { tail op g() -> Int; }
effect X { fallible op y() -> Int; }
handler TG for G shared { tail g() { 1 } }
fn f[c: O shared](g: fn[c: O shared any]() -> Int) -> Int { g[c]() }
fn main() -> Int { with a = HO { with b = HI { let g = fn[c: O shared any] || -> Int { c.o(|| -> Int { b.i() }) }; f[a](fn[c: O shared any] || -> Int { g[c]() }) } } }
