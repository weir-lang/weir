// corpus.md §5.L.4 R-loan-store-beside-ended ❌ R-Loan clause 28: A-loan-store-over-ended's neighbours use the ended borrow: a write through it, a store into a part of what holds it, and a store over one of two borrows a holder has
//~ ERROR R-Loan @14
//~ ERROR R-Loan @21
//~ ERROR R-Loan @29
//~ ERROR R-Loan @37
//~ UNCHECKED violation noalias
struct M: forget { m: &mut Int, k: Int }
struct T: forget { p: &mut Int, q: &mut Int }

fn through() -> Int {
    let z = 3;
    let t = M { m: &mut z, k: 0 };
    let r = &mut z;
    *t.m = 5; *r
}

fn part() -> Int {
    let z = 3;
    let t = M { m: &mut z, k: 0 };
    let r = &mut z;
    t.k = 5; *r
}

fn beside() -> Int {
    let z = 3;
    let y = 4;
    let t = T { p: &mut z, q: &mut y };
    let r = &mut z;
    t.q = &mut y; *r
}

fn both(x: &mut Int, y: &mut Int) -> Unit { *x = 1; *y = 2; }
fn main() -> Int {
    let z = 3;
    let t = M { m: &mut z, k: 0 };
    let r = &mut z;
    both(&mut *t.m, &mut *r);
    through() +% part() +% beside()
}
