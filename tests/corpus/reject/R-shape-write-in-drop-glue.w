// corpus.md §5.T R-shape-write-in-drop-glue ❌ R-Loan
// In drop glue, `self.e = Empty` ends a payload borrow of `self.e`.
//~ ERROR R-Loan @8
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Str), Empty }
struct S: destruct { e: Opt } drop {
    match &mut self.e {
        Full(p) => { self.e = Empty; event(*p) },
        Empty => (),
    }
}
fn main() -> Int {
    let s = S { e: Full("x") };
    destroy s;
    0
}
