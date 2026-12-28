// corpus.md §5.J A-envelope-inner-op-not-performed ✅ R-Envelope: R-envelope-inner-aborts's neighbour: the callback handed to `a`'s `once` op calls a function given `b`, installed inside `a`, that performs its `tail` op alone, so it takes no edge to `b`
// A call takes the A edges of the ops its callee may abort through (R-Call), none of `h`'s, though `F` has a `fallible` op (clause 13).
//~ OUTCOME value 4
effect O { once op o(f: fn() -> Int) -> Int; }
handler HO for O shared { once o(f: fn() -> Int) cont k { let x = f() on_abort { cancel k }; resume k(x) } }
effect F { tail op t() -> Int; fallible op x() -> Int; }
handler HF for F { tail t() { 4 } fallible x() { abort(7) } }
fn h[f: F]() -> Int { f.t() }
fn main() -> Int { with a = HO { with b = HF {
    a.o(|| -> Int { h[b]() })
} } }
