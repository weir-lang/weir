// corpus.md §5.S.2 A-loan-inst-finally-return-other ✅ value 0: R-loan-inst-finally-return's neighbour, the result borrowing the field the exit does not write
// The `finally` writes `(*p).a` through `self.m`, which ends the loans of that place only: `&(*p).b` crosses the exit and leaves `f` live (decision 6580).
//~ OUTCOME value 0
struct P: forget { a: Int, b: Int }
effect Bump { tail op bump() -> Unit; }
handler B(mut m: &mut Int) for Bump { tail bump() { () } finally { *self.m = 9 } }
fn f(p: &mut P) -> &Int {
    with h = B(&mut (*p).a) { h.bump(); return &(*p).b }
}
fn main() -> Int { let s = P { a: 0, b: 0 }; let w = f(&mut s); *w }
