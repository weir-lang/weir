// corpus.md §5.L.3 R-abort-closure-envelope ❌ R-Envelope

// `run` calls its callback while a linear value is live, so its envelope has no A; the closure's `abort` is one (linear monitor). `run` calls its callback while linear `t` is live, so its envelope has no A; the closure's `abort` is an A edge.
//~ ERROR R-Envelope @9
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
effect E { fallible op op() -> Int; }
fn run(f: fn() -> Int) -> Int { let t = Tok { n: 1 }; let x = f(); discard t; x }
handler F for E { fallible op() { let f = || -> Int { abort(5) }; run(f) } }
fn main() -> Int { with e = F { e.op() } }
//| fn run(f: fn() -> Int) -> Int { let t = Tok { n: 1 }; let x = f(); discard t; x }
//| fallible op() { let f = || -> Int { abort(5) }; run(f) }
