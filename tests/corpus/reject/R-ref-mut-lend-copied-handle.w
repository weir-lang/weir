// corpus.md §5.L.4 R-ref-mut-lend-copied-handle ❌ R-Store, W-Type: an `&mut` of a `Ref` target that can hold a borrow, through which a callee stores a block-local borrow
// `&mut r2.b` lends region storage: what `set` stores through it is outside local storage, read later through `r` (decision 658).
//~ ERROR R-Store @10
//~ ERROR W-Type @10
//~ UNCHECKED violation borrow-liveness
struct S: forget copy { b: &Int }
fn set(p: &mut &Int, x: &Int) -> Unit { *p = x }
fn main[al: Alloc]() -> Int {
    let a = 1; let p = arena[al](); let r = alloc_ref(p, S { b: &a });
    { let y = 2; let r2 = r; set(&mut r2.b, &y) };
    let v = *r.b;
    destroy p;
    v
}
