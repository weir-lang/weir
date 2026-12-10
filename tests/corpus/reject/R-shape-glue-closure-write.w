// corpus.md §5.T R-shape-glue-closure-write ❌ R-Loan

// As R-shape-write-in-drop-glue with the write in a closure called in the arm: calling it writes `self`'s storage (decision 278).
//~ ERROR R-Loan @9
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Str), Empty }
struct S: destruct { e: Opt } drop {
    match &mut self.e {
        Full(p) => { let f = || -> Unit { self.e = Empty }; f(); event(*p) },
        Empty => (),
    }
}
fn main() -> Int {
    let s = S { e: Full("x") };
    destroy s;
    0
}
