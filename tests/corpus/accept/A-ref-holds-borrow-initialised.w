// corpus.md §5.L.4 A-ref-holds-borrow-initialised ✅ R-Escape: a `Ref` target initialised with a borrow is read through a copy of the handle
// Only a store into region storage is outside local storage: `alloc_ref`'s value carries its origins in every copy of the handle (decision 658).
//~ OUTCOME value 1
struct S: forget copy { b: &Int }
fn get(r: &Ref[_] S) -> Int { *r.b }
fn main[al: Alloc]() -> Int {
    let a = 1; let p = arena[al](); let r = alloc_ref(p, S { b: &a });
    let r2 = r;
    let v = get(&r2);
    destroy p;
    v
}
