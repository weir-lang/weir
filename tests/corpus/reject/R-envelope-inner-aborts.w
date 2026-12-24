// corpus.md §5.J R-envelope-inner-aborts ❌ R-Envelope: a callback handed to a `once` op of `a` aborts to `b`, whose `with` is inside `a`'s (decision 16150)
// The clause of a `once` op runs at the `with` of its capability, and `b`'s `with` is in the continuation it holds, so `b` has no active handler there.
//~ ERROR R-Envelope @11
//~ UNCHECKED violation ambient
// --- shared setup ---
effect O { once op o(f: fn() -> Int) -> Int; }
handler HO for O shared { once o(f: fn() -> Int) cont k { let x = f() on_abort { cancel k }; resume k(x) } }
effect F { fallible op x() -> Int; }
handler HF for F { fallible x() { abort(7) } }
fn main() -> Int { with a = HO { with b = HF {
    a.o(|| -> Int { b.x() })
} } }
