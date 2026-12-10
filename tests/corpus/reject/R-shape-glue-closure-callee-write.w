// corpus.md §5.T R-shape-glue-closure-callee-write ❌ R-Loan

// As R-shape-glue-closure-write, the closure handing `&mut self.e` to a callee that writes it (decision 278).
//~ ERROR R-Loan @10
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Str), Empty }
fn clear(o: &mut Opt) -> Unit { *o = Empty }
struct S: destruct { e: Opt } drop {
    match &mut self.e {
        Full(p) => { let f = || -> Unit { clear(&mut self.e) }; f(); event(*p) },
        Empty => (),
    }
}
fn main() -> Int {
    let s = S { e: Full("x") };
    destroy s;
    0
}
