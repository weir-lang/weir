// corpus.md §5.K.184 A-store-shared-holder-call ✅ value 5: a callee handed `&mut s`, `s` a shared borrow of `c.n`, stores nothing past `s`, so `c` holds no borrow of itself and `&mut c` meets no live loan (decision 12625)
// `tm`'s write-back lands in `s` (the storage `&mut s` points to) and past it only where a write through `s` would (`store_reach`, R-Store clauses 1 and 4): `s` is a shared borrow, whose referent is frozen (W-Type clause 15), so `c`, which `s` reaches, gains nothing. Before decision 12625 the write-back went on to all `s` reaches: `c`, whose `&Int` field may hold a borrow of an `Int`, gained the loan `&c.n` of itself, and `&mut c` ended it with `c` still live (R-Loan), the shape of `collect()` called on an iterator over a lending loop's item (A-collect-lending-loop).
//~ OUTCOME value 5
struct C: forget { p: &Int, n: Int }
fn tm(x: &mut &Int) -> Int { **x }
fn main() -> Int {
    let a = 1;
    let c = C { p: &a, n: 2 };
    let s = &c.n;
    let k = tm(&mut s);
    let q = &mut c;
    q.n = 3;
    k +% c.n
}
