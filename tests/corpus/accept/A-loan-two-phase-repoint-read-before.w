// corpus.md §5.S.2 A-loan-two-phase-repoint-read-before ✅ value 1: `let w = &*m; f(m, { let x = *w; m = &mut c; x })`: the borrow of `b` is read inside the later operand, before the re-point, and never after the call that writes `b` (decision 8080)
// R-loan-two-phase-repoint-before's neighbour without the read after the call.
//~ OUTCOME value 1
fn f(m: &mut Int, n: Int) -> Int { *m = 5; n }
fn main() -> Int {
    let b = 1;
    let c = 2;
    let m = &mut b;
    let w = &*m;
    let r = f(m, { let x = *w; m = &mut c; x });
    r
}
