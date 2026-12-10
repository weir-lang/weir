// corpus.md §5.J R-envelope-op-once-calls-unlimited ❌ R-Envelope: A-envelope-op-edges-limit-once-calls with the op declaring no limit on its callback (decision 13746)
// The perform site may let the closure take {A, S}, so a `once` clause calling it before its `resume` admits less than that (R-Envelope clause 11): refused, though this closure takes no edge and the program ends in value 4 unchecked, a precision cost the declared limit removes.
//~ ERROR R-Envelope @6
// --- shared setup ---
effect E { once op go(f: fn() -> Int) -> Int; }
handler H for E shared { once go(f: fn() -> Int) cont k { let v = f(); resume k(v +% 1) } }
fn main() -> Int {
    let y = 3;
    with h = H { h.go(|| -> Int { y }) }
}
