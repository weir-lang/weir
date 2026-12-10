// corpus.md §5.S.2 A-frozen-region-cell-written ✅ value 12: a shared borrow into an `alloc_ref` cell, and one of the local holding its handle, both read after the cell is written through the handle; region storage past a handle is no frozen referent
// Every copy of a `Ref` may write its cell (R-Loan clause 17), so a borrow of the cell's contents freezes nothing there (core.md §8.23 *[GAP]s*): `w` was made past a handle (`Past::Handle`), and `v`'s walk enters the cell, region storage (`handle_root`), where it checks no write stamp. Both read the 6 written (decision 6582).
//~ OUTCOME value 12
struct S: forget { a: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let q = alloc_ref(a, S { a: 5 });
    let w = &q.a;
    let v = &q;
    q.a = 6;
    *w +% (*v).a
}
