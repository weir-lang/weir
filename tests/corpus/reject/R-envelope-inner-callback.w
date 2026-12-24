// corpus.md §5.J R-envelope-inner-callback ❌ R-Envelope: a callback passed on to a `once` op of `c`, through a closure and a second function, suspends on a handler inside `c`'s `with` (decision 16150)
// `g` records its callback parameter with `c.o`, `h` the same for its own, and `h`'s caller supplies the closure (clause 14).
//~ ERROR R-Envelope @13
//~ UNCHECKED violation ambient
// --- shared setup ---
effect O { once op o(f: fn() -> Int) -> Int; }
effect I { once op i() -> Int; }
handler HO for O shared { once o(f: fn() -> Int) cont k { let x = f() on_abort { cancel k }; resume k(x) } }
handler HI for I shared { once i() cont k { resume k(3) } }
fn g[c: O shared](f: fn() -> Int) -> Int { c.o(|| -> Int { f() }) }
fn h[c: O shared](f: fn() -> Int) -> Int { g[c](f) }
fn main() -> Int { with a = HO { with b = HI {
    h[a](|| -> Int { b.i() })
} } }
