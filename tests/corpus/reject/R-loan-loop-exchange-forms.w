// corpus.md §5.L.4 R-loan-loop-exchange-forms ❌ R-Loan: R-loan-loop-exchange over a field and one iteration, over three cursors in a `loop`, and with the first cursor written and the second read (decision 16263)
//~ ERROR R-Loan @11
//~ ERROR R-Loan @13
//~ ERROR R-Loan @22
//~ ERROR R-Loan @29
//~ UNCHECKED violation frozen-referent
struct M: forget { m: &mut Int, k: Int }
fn field() -> Int {
    let a = 1; let c = 3;
    let r = M { m: &mut a, k: 0 }; let k = M { m: &mut c, k: 0 };
    for i in 0..1 { k.m = &mut *r.m; r.m = &mut *k.m; };
    let e = &*k.m;
    *r.m = 7;
    *e
}
fn three() -> Int {
    let a = 1; let c = 3; let d = 4; let n = 0;
    let r = &mut a; let k = &mut c; let j = &mut d;
    loop { if n == 2 { break; } else { () }; n = n +% 1; k = &mut *r; j = &mut *k; r = &mut *j; };
    let e = &*j;
    *r = 7;
    *e
}
fn written() -> Int {
    let a = 1; let c = 3;
    let r = &mut a; let k = &mut c;
    for i in 0..2 { k = &mut *r; r = &mut *k; };
    *k = 5;
    *r
}
fn main() -> Int { field() +% three() +% written() }
