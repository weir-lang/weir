// corpus.md §5.S.2 R-loan-two-phase-repoint-builtin ❌ R-Loan: `replace(m, { w = &*m; m = &mut c; 5 })`: the built-in writes through its reserved first operand where the reservation points, `b`, and ends `w`'s loan (R-Loan clause 16; decision 8080)
// `write_through_operand` asks `operand_target` after the operands ran; before the fix it answered `c`. Unchecked, `replace` writes `b` while `w` reads it: frozen-referent.
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
fn main() -> Int {
    let b = 1;
    let c = 2;
    let d = 3;
    let m = &mut b;
    let w = &d;
    let r = replace(m, { w = &*m; m = &mut c; 5 });
    r +% *w
}
