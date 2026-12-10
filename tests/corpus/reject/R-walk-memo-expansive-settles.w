// corpus.md §5.K.43 R-walk-memo-expansive-settles ❌ W-Type, R-Linear: in a program with an expansive cycle the consumed glue fields need not settle: past one round per field none is consumed
// (decision 7328, found by `spikes/r7100-index-walks/triage/glue_search.py --params owner`, seed 1, program 1494, reduced: `weir check` ran past 120 s, 7 ms on the pre-round base) `S3<Tracked[T]>` makes the cycle expansive, so type walks key instances by declaration (W-Type clause 13) and which instance of one a walk enters first decides what the others add: consuming `S3.f0` made five fields linear, consuming those made none, and `decide_consumed`'s bounds swapped for ever. Now none is consumed, which every glue check and instance reads alike. `S0`'s field `f1` is linear only through `T`, which R-Kinds reads at `forget` at the declaration (decision 13090).
//~ ERROR W-Type @9
//~ ERROR R-Linear @9
struct L: linear { v: Int }
struct S0<T: linear>: destruct { f0: S3<Tracked[T]>[home], f1: Box[home] S1<T>[home] }
struct S1<T: linear>: destruct { f0: Box[home] S2<Tracked[T]>[home], f1: T }
struct S2<T: linear>: destruct { f0: Box[home] S0<L>[home], f1: Box[home] S0<Int>[home] } drop {}
struct S3<T: linear>: destruct { f0: S4<Int>[home], f1: Box[home] S2<T>[home], f2: Box[home] S3<Tracked[T]>[home] } drop {}
struct S4<T: linear>: destruct { f0: Box[home] S3<Int>[home], f1: Box[home] S1<Tracked[T]>[home] } drop {}
fn main() -> Int { 1 }
