// corpus.md §5.L.4 R-loan-retaken-store-moved-on ❌ R-Loan clause 28: a loop's next pass stores `&mut z` in a field again, which ends the last pass's borrow where another holder has it by now, not only the field stored to: read through that holder, or borrowed through it and written beside
//~ ERROR R-Loan @13
//~ ERROR R-Loan @24
//~ UNCHECKED violation frozen-referent
struct M: forget { m: &mut Int, k: Int }

fn reads() -> Int {
    let c = 1; let d = 2; let z = 3; let o = 0;
    let prev = M { m: &mut c, k: 0 };
    for i in 0..3 {
        let t = M { m: &mut d, k: 0 };
        t.m = &mut z;
        o = *prev.m;
        prev = t;
    };
    o
}
fn borrows() -> Int {
    let c = 1; let d = 2; let z = 3; let o = 0;
    let prev = M { m: &mut c, k: 0 };
    for i in 0..3 {
        let t = M { m: &mut d, k: 0 };
        t.m = &mut z;
        let s = &*prev.m;
        *t.m = 4;
        o = *s;
        prev = t;
    };
    o
}

fn main() -> Int { reads() +% borrows() }
