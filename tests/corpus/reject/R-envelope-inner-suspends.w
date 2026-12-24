// corpus.md §5.J R-envelope-inner-suspends ❌ R-Envelope: a callback handed to a `once` op of `a` suspends on `b`, whose `with` is inside `a`'s (decision 16150)
// The clause of a `once` op runs at the `with` of its capability, and `b`'s `with` is in the continuation it holds, so `b` has no active handler there.
//~ ERROR R-Envelope @11
//~ UNCHECKED violation ambient
// --- shared setup ---
effect O { once op o(f: fn() -> Int) -> Int; }
effect I { once op i() -> Int; }
handler HO for O shared { once o(f: fn() -> Int) cont k { let x = f() on_abort { cancel k }; resume k(x) } }
handler HI for I shared { once i() cont k { resume k(3) } }
fn main() -> Int { with a = HO { with b = HI {
    a.o(|| -> Int { b.i() })
} } }
