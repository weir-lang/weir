// corpus.md §5.S.2 A-loan-inst-reborrow-field-other ✅ value 0: R-loan-inst-reborrow-result's neighbour through a field, the result borrowing the field the exit does not write
// `q = &mut (*p).x` is the state's field; the result `&(*p).y` lends a disjoint place, so the `finally` writing `(*p).x` ends no loan of it (decision 6580).
//~ OUTCOME value 0
effect Bump { tail op bump() -> Unit; }
handler B(mut m: &mut Int) for Bump { tail bump() { () } finally { *self.m = 9 } }
struct P: forget { x: Int, y: Int }
fn f(p: &mut P) -> &Int { let q = &mut (*p).x; with h = B(&mut *q) { h.bump(); &(*p).y } }
fn main() -> Int { let s = P { x: 0, y: 0 }; let w = f(&mut s); *w }
