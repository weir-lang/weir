// corpus.md §5.T R-shape-glue-callee-write ❌ R-Loan
// In drop glue, a callee handed `&mut self.e` may change its variant.
//~ ERROR R-Loan @9
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Str), Empty }
fn clear(q: &mut Opt) -> Unit { *q = Empty }
struct S: destruct { e: Opt } drop {
    match &mut self.e {
        Full(p) => { clear(&mut self.e); event(*p) },
        Empty => (),
    }
}
fn main() -> Int {
    let s = S { e: Full("x") };
    destroy s;
    0
}
