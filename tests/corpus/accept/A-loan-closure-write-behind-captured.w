// corpus.md §5.S.4 A-loan-closure-write-behind-captured ✅ as R-loan-param-stored-behind-write, the write in a handed-on closure through a captured `&mut &mut`: the captures may borrow each other, so `r`'s storage reaches the loan of `r`, which `c` holds itself (R-Loan clause 15)
struct G: forget { v: &mut &mut Int, k: Int }
fn set(m: &mut &mut Int) -> Unit { **m = 5; }
fn ap(f: fn() -> Int) -> Int { f() }
fn main() -> Int {
    let a = 1;
    let r = &mut a;
    let c = G { v: &mut r, k: 0 };
    ap(|| -> Int { set(&mut *c.v); 0 })
}
