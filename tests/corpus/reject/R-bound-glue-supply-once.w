// corpus.md §5.P.2 R-bound-glue-supply-once ❌ R-Bound

// Glue `drop[c: Park] { c.park(); … }` infers `park: linear` (a `once` clause's A edge is R-DropRow in glue); `destroy[c] w` under a `once` handler that cancels does not satisfy it. Unchecked, the cancel unwinds out of the glue (cleanup-escape monitor).
//~ ERROR R-Bound @9
//~ UNCHECKED violation cleanup-escape
effect Park { once op park() -> Unit; }
handler Cancel for Park { once park() cont k { cancel k } }
struct W: destruct {} drop[c: Park] { c.park(); event("parked") }
fn main() -> Unit { with c = Cancel { let w = W {}; destroy[c] w } }
