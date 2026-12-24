// corpus.md §5.L.4 R-loan-retaken-in-loop ❌ R-Loan clause 28: a loop's next pass takes `z` `&mut` again, which ends the last pass's borrow: a holder it was moved to is read or written after, as where the pass is written twice
//~ ERROR R-Loan @14
//~ ERROR R-Loan @26
struct M: forget { m: &mut Int, k: Int }
fn wr(p: &mut Int) -> Unit { *p = 9; }

fn writes() -> Int {
    let c = 1;
    let z = 3;
    let prev = M { m: &mut c, k: 0 };
    for i in 0..3 {
        let q = M { m: &mut z, k: 0 };
        *q.m = 5;
        wr(&mut *prev.m);
        prev = q;
    };
    0
}
fn copies(zz: &mut Int) -> Int {
    let c = 1;
    let o = 0;
    let prev = M { m: &mut c, k: 0 };
    for i in 0..3 {
        let q = M { m: zz, k: 0 };
        *q.m = 5;
        o = *prev.m;
        prev = q;
    };
    o
}

fn main() -> Int { let z = 1; writes() +% copies(&mut z) }
