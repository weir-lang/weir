// corpus.md §5.J R-envelope-op-forwarded-unlimited ❌ R-Envelope: A-envelope-op-edges-limit-forwarded with `fwd` declaring no limit (decision 13746)
// The clause hands its callback to `go`, whose envelope is {}, so it admits less than the perform site may let the closure take (R-Envelope clause 11): refused, though the program ends in value 3 unchecked, a precision cost the declared limit removes.
//~ ERROR R-Envelope @7
// --- shared setup ---
fn go(f: fn() -> Int within edges {}) -> Int { f() }
effect F { tail op fwd(g: fn() -> Int) -> Int; }
handler HF for F shared { tail fwd(g: fn() -> Int) { go(g) +% 1 } }
effect Y { tail op y() -> Int; }
handler HY for Y shared { tail y() { 2 } }
fn main() -> Int {
    with z = HY { with hf = HF { hf.fwd(|| -> Int { z.y() }) } }
}
