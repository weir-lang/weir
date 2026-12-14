// corpus.md §5.L.4 R-ref-store-through-borrow ❌ R-Store, R-Spawn: a callee stores a borrow parameter into a `Ref` target it is handed behind `&`
// `r.b = x` lands in region storage, which every copy of the handle reaches: a borrow stored outside local storage, whatever the place's root (decision 658).
//~ ERROR R-Store @7
//~ ERROR R-Spawn @10
//~ UNCHECKED violation borrow-liveness
struct S: forget copy { b: &Int }
fn put(r: &Ref[_] S, x: &Int) -> Unit { r.b = x }
fn main[al: Alloc]() -> Int {
    let a = 1; let p = arena[al](); let r = alloc_ref(p, S { b: &a });
    { let y = 2; put(&r, &y) };
    let v = *r.b;
    destroy p;
    v
}
