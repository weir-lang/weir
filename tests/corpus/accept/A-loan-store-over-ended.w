// corpus.md §5.L.4 A-loan-store-over-ended ✅ R-Loan clause 28: `t.m = &mut z` over a borrow of `z` its own take ended, in a loop and written twice, and over one a write ended: a store that replaces a borrow at exactly its place does not use it. Nor does a loop's own store through an `&mut` that points to one holder
//~ OUTCOME value 28
struct M: forget { m: &mut Int, k: Int }
struct O: forget { i: M, n: Int }

fn deref() -> Int {
    let y = 1;
    let z = 3;
    let r = &mut y;
    let pr = &mut r;
    for i in 0..2 { *pr = &mut z; };
    **pr = 5;
    z
}
fn kept(t: &mut M, z: &mut Int) -> Unit {
    for i in 0..2 { (*t).m = &mut *z; };
    *(*t).m = 5;
}
fn part() -> Int {
    let y = 1;
    let z = 3;
    let t = M { m: &mut y, k: 0 };
    let q = &mut t;
    for i in 0..2 { (*q).m = &mut z; };
    *t.m = 4;
    let x = 1;
    kept(&mut t, &mut x);
    z +% x
}

fn main() -> Int {
    let a = 1;
    let z = 3;
    let t = M { m: &mut a, k: 0 };
    for i in 0..2 { t.m = &mut z; };
    let y = 4;
    t.m = &mut y;
    t.m = &mut y;
    *t.m = 5;
    y = 6;
    t.m = &mut z;
    *t.m = *t.m +% 1;
    let o = O { i: t, n: 0 };
    let b = 7;
    o.i.m = &mut b;
    o.i.m = &mut b;
    *o.i.m = 8;
    *o.i.m +% y +% deref() +% part()
}
