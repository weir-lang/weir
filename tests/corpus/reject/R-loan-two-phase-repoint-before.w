// corpus.md §5.S.2 R-loan-two-phase-repoint-before ❌ R-Loan: `let w = &*m; f(m, { m = &mut c; 0 }); *w` with `m = &mut b`: the reserved operand `m` is activated where its reservation points, `b`, though the later operand re-pointed `m` at `c`, so the call ends `w`'s loan of `b` and the read after it uses it (R-Loan clause 16; decision 8080)
// Base re-resolved the operand's source `m` at the call (`operand_target`), ended loans of `c` only and accepted this (rust-lang/rust#164163's shape). Inside Kernel W: the model's reject case. Unchecked, `f` writes `b` through the operand while `w` still reads it: frozen-referent.
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
fn f(m: &mut Int, n: Int) -> Int { *m = 5; n }
fn main() -> Int {
    let b = 1;
    let c = 2;
    let m = &mut b;
    let w = &*m;
    let r = f(m, { m = &mut c; 0 });
    r +% *w
}
