// corpus.md §5.L.4 R-loan-guard-closure-report ❌ R-Loan: a guard no abort runs, holding a closure whose code uses an ended loan and then another, of other storage, that the same call ends, reports both
// The guard's reports are made again after the guarded expression's, where the closure's loans are gone: the check panicked.
//~ ERROR R-Loan @20
//~ ERROR R-Loan @21
struct S: forget copy { v: Int }
struct M: forget copy { m: &mut &mut Int }
enum E: forget { A(&mut Int), B(&mut S) }
fn both(a: &mut E, b: &mut E, c: &mut Int) -> Unit { c = c; () }
fn main() -> Int {
    let n = 4;
    let r = &mut n;
    let s = S { v: 0 };
    let ps = &mut s;
    let t = M { m: &mut r };
    let e = A(&mut **t.m);
    let pt = &mut t;
    () on_abort {
        let f = || -> Int {
            let g = || -> Int {
                both(&mut e, &mut e, &mut s.v);
                (*ps).v = 8;
                **t.m +% **(*pt).m
            };
            1
        };
    };
    1
}
