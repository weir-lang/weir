// corpus.md §5.L.4 R-loan-store-through-landing ❌ R-Loan clause 28: a loop's store through an `&mut` replaces its last pass's borrow only where it lands in one holder. Here `pr` points to one of two. `q` points at `t` alone, so the loop is accepted and only the write to what `u.m` lent is refused
//~ ERROR R-Loan @14
//~ ERROR R-Loan @19
//~ UNCHECKED violation frozen-referent
struct M: forget { m: &mut Int, k: Int }
fn field() -> Int {
    let a = 1; let b = 2;
    let u = M { m: &mut a, k: 0 };
    let t = M { m: &mut b, k: 0 };
    let q = &mut t;
    for i in 0..2 {
        (*q).m = &mut *u.m;
    };
    let e = &*(*q).m; *u.m = 7; *e
}
fn either(c: Bool) -> Int {
    let z = 0; let x = 1; let y = 2; let r1 = &mut x; let r2 = &mut y; let go = c;
    for i in 0..2 {
        let pr = if go { &mut r1 } else { &mut r2 }; go = false;
        *pr = &mut z;
    };
    *r1 = 5; *r2 = 6; z
}
fn main() -> Int { field() +% either(true) }
