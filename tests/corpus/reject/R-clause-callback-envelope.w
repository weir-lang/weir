// corpus.md §5.M.3 R-clause-callback-envelope ❌ R-Envelope

// A clause calls its op argument `f` while linear `t` is live: R-Edge admits no A there, but the performer's callback may abort (linear monitor).
//~ ERROR R-Envelope @8
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
effect Run { tail op run(f: fn() -> Unit) -> Unit; }
handler H for Run { tail run(f: fn() -> Unit) { let t = Tok { n: 1 }; f(); discard t } }
fn main[th: Throw]() -> Unit { with r = H { r.run(|| -> Unit { th.throw("x") }) } }
