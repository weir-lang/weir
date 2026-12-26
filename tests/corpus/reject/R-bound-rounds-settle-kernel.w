// corpus.md §5.K.68 R-bound-rounds-settle-kernel ❌ R-Bound: a handler installs itself with its two capabilities swapped, and needs each `terminal`, for one in one round and for the other in the next: supplying it one that unwinds is refused, for both
// `H0`'s failure is blamed on its first fact its bounds can remove. The first round, which reads no summary of `H0` yet, blames another fact than the later ones, and that need passes from `c0` to `c1` and back with each round (R-Bound clause 20, decision 16532; reported as "no fixpoint" before).
//~ ERROR R-Bound @9
effect E0 { raise op o0() -> !; }
struct Ds: destruct { x: Int } drop { () }
fn f0[c0: E0, c1: E0](d: Int) -> Unit { if d == 0 { () } else { if d == 7 { c1.o0() } else { () }; let q = Ds { x: 1 }; f0[c0, c1](d -% 1); destroy q } }
handler H0[c0: E0, c1: E0] for E0 { raise o0() { with w0 = H0[c1, c0] { f0[c1, c1](2); c0.o0() } } }
handler R for E0 { raise o0() { () } }
fn main() -> Int { with a = R { with w = H0[a, a] { w.o0() } }; 0 }
