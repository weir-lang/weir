// corpus.md §5.J R-envelope-inner-param ❌ R-Envelope: a function hands an op of `c` a callback suspending on `d`, and its caller supplies `d` from inside `c`'s `with` (decision 16150)
// Only the caller sees which `with` encloses which: `g`'s interface records `c.o` with `d`, and the call is judged by what it supplies (clause 14).
//~ ERROR R-Envelope @12
//~ UNCHECKED violation ambient
// --- shared setup ---
effect O { once op o(f: fn() -> Int) -> Int; }
effect I { once op i() -> Int; }
handler HO for O shared { once o(f: fn() -> Int) cont k { let x = f() on_abort { cancel k }; resume k(x) } }
handler HI for I shared { once i() cont k { resume k(3) } }
fn g[c: O shared, d: I]() -> Int { c.o(|| -> Int { d.i() }) }
fn main() -> Int { with a = HO { with b = HI {
    g[a, b]()
} } }
