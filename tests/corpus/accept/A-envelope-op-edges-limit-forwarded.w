// corpus.md §5.J A-envelope-op-edges-limit-forwarded ✅ R-Envelope: a clause passes its callback parameter on to a function parameter declared `within edges {}`, its own op declaring the same limit; the perform site's closure calls a `tail` op of an outer handler (decision 13746)
// The clause's callback takes the envelope of the function it is handed to (R-Envelope clause 4), which its own op's declared limit admits (clause 11), so the clause is accepted; the perform site checks the closure against `fwd`'s limit. Value 3.
//~ OUTCOME value 3
// --- shared setup ---
fn go(f: fn() -> Int within edges {}) -> Int { f() }
effect F { tail op fwd(g: fn() -> Int within edges {}) -> Int; }
handler HF for F shared { tail fwd(g: fn() -> Int) { go(g) +% 1 } }
effect Y { tail op y() -> Int; }
handler HY for Y shared { tail y() { 2 } }
fn main() -> Int {
    with z = HY { with hf = HF { hf.fwd(|| -> Int { z.y() }) } }
}
