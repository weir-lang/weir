// corpus.md §5.J A-bound-edge-inside ✅ a function within `edges {}` suspends and raises only to handlers it installs
// Each edge stops at a `with` inside the limited call: the suspension captures frames above it and the raise unwinds to it, so the extent takes neither edge (R-Residual) and `effect-row` stays quiet (core.md §8.22).
//~ OUTCOME value 3
effect Y { linear op y() -> Int; }
effect E { raise op stop() -> !; }
handler H for Y { linear y() cont k { resume k(2) } }
handler S for E { raise stop() { 1 } }
fn f() -> Int within edges {} { let a = with h = H { h.y() }; let b = with e = S { e.stop() }; a +% b }
fn main() -> Int { f() }
