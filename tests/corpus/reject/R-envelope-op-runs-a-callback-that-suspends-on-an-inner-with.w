// corpus.md §5.V R-envelope-op-runs-a-callback-that-suspends-on-an-inner-with ❌ R-Envelope: the clause of `a.o` runs its callback inside the `with` of `a`, and the callback suspends on `b`, which is inside that `with`
//~ ERROR R-Envelope @14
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
fn h[a: O shared]() -> Int { with b = HI { a.o(|| -> Int { b.i() }) } }
fn main() -> Int { with a = HO { h[a]() } }
