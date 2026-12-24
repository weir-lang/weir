// corpus.md §5.J R-envelope-inner-with ❌ R-Envelope: a clause of `T` hands an op of its `a` a callback suspending on its `b`, and the `with` of `T` supplies `b` from inside `a`'s `with` (decision 16150)
// The handler's interface records `a.o` with `b`, and its `with` is their supplier (clause 14).
//~ ERROR R-Envelope @13
//~ UNCHECKED violation ambient
// --- shared setup ---
effect O { once op o(f: fn() -> Int) -> Int; }
effect I { once op i() -> Int; }
handler HO for O shared { once o(f: fn() -> Int) cont k { let x = f() on_abort { cancel k }; resume k(x) } }
handler HI for I shared { once i() cont k { resume k(3) } }
effect G { once op g() -> Int; }
handler T[a: O shared, b: I] for G shared { once g() cont k { let x = a.o(|| -> Int { b.i() }) on_abort { cancel k }; resume k(x) } }
fn main() -> Int { with a = HO { with b = HI {
    with t = T[a, b] { t.g() }
} } }
