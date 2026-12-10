// corpus.md §5.J R-envelope-op-edges-limit ❌ R-Envelope: a closure supplied for an op parameter declared `within edges {}` takes an S edge to a handler outside the op's (decision 13745)
// The op's declaration is the type the closure meets at the perform (R-Envelope clause 12), and its edges are the parameter's envelope there, as a callee's `ε_f` is at a call (clause 1): the perform site is held to the limit the clause may rely on. Before, only the edges the op's kind admits were checked there. Unchecked, `effect-row` fires where the clause calls the closure and `y` suspends to `HY`.
//~ ERROR R-Envelope @11
//~ UNCHECKED violation effect-row
// --- shared setup ---
effect E { tail op go(f: fn() -> Int within edges {}) -> Unit; }
handler H for E shared { tail go(f: fn() -> Int) { let v = f(); () } }
effect Y { once op y() -> Int; }
handler HY for Y { once y() cont k { resume k(1) } }
fn main() -> Int {
    with z = HY { with h = H { h.go(|| -> Int { z.y() }) } };
    1
}
