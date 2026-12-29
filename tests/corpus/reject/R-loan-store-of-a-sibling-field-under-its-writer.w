// corpus.md §5.K.17 R-loan-store-of-a-sibling-field-under-its-writer ❌ R-Loan: a struct's `&mut` is pointed at its own field, and the struct is lent `&mut` (decision 16993)
//~ ERROR R-Loan @26
//~ UNCHECKED violation noalias
struct P: forget copy { a: Int, b: Int }
struct M: forget { m: &mut Int, k: Int }
fn f0(x1: &mut M, x2: fn(Int) -> Int) -> Int {
    (*(*x1).m) = 3;
    let x10 = (*x1).k;
    x10
}
fn main[al: Alloc]() -> Int {
    let x11 = 8;
    let x12 = M {m: &mut x11,k: x11};
    let x13 = f0(&mut x12, |x14: Int| -> Int {
        let x15 = || -> Int {
            let x16 = new[al] P {a: 8,b: 1};
            let x18 = 0;
            destroy x16;
            x18
        };
        let x19 = wrap<i16, Int>(wrap<Int, i16>(x14));
        let x20 = x19;
        x20
    });
    x12.m = &mut x12.k;
    let x21 = f0(&mut x12, |x22: Int| -> Int {
        let x23 = 7;
        let x24 = x23;
        x24
    });
    let x29 = x11;
    x29
}
