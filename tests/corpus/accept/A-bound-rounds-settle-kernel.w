// corpus.md §5.K.68 A-bound-rounds-settle-kernel ✅ R-Bound: a handler installs itself with its two capabilities swapped, and needs each `terminal`, for one in one round and for the other in the next: the rounds settle on both
// The twin of R-bound-rounds-settle-kernel (R-Bound clause 20, decision 16532): correct, and refused as "no fixpoint" before.
//~ OUTCOME value 0
effect E0 { raise op o0() -> !; }
struct Ds: destruct { x: Int } drop { () }
fn f0[c0: E0, c1: E0](d: Int) -> Unit { if d == 0 { () } else { if d == 7 { c1.o0() } else { () }; let q = Ds { x: 1 }; f0[c0, c1](d -% 1); destroy q } }
handler H0[c0: E0, c1: E0] for E0 { raise o0() { with w0 = H0[c1, c0] { f0[c1, c1](2); c0.o0() } } }
fn main() -> Int { 0 }
