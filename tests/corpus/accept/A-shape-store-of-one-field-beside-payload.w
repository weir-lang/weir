// corpus.md §5.V A-shape-store-of-one-field-beside-payload ✅ R-Store clause 1, R-ShapeStable clause 3: a callee handed a struct of a `&Bool` and a borrow of an enum's payload may store the first alone into a holder of a `&Bool`, which so depends on no shape of the enum and may leave the function
// No `Bool` lies in an `E`, so the holder gains neither the loan of `e` nor its variant node.
//~ OUTCOME value 1
enum E: forget { Full(Int), Empty }
struct H: forget copy { r: &Bool }
struct Two: forget copy { b: &Bool, n: &Int }
fn set(h: &mut H, t: Two) -> Unit { if *t.n > 0 { h.r = t.b } else { () } }
fn mk(b: &Bool) -> H { let e = Full(1); let h = H { r: b }; match &e { Full(n) => set(&mut h, Two { b: b, n: n }), Empty => () }; h }
fn main() -> Int { let b = true; let h = mk(&b); if *h.r { 1 } else { 0 } }
