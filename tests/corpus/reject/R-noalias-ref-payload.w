// corpus.md §5.S.6 R-noalias-ref-payload ❌ R-Loan, R-Spawn, W-Type: an `&mut` of a `Ref` payload handed beside a closure writing a field of it through the handle (decision 7973)
// `&mut *x` reaches the payload whole (`Slot::Whole`), whose fields are the footprint's. Unchecked, `g` writes `v` through `a`, `f()` writes it through `x`, and `g` reads it through `a`: `noalias`.
//~ ERROR R-Loan @9
//~ ERROR R-Spawn @9
//~ ERROR W-Type @9
//~ UNCHECKED violation noalias
struct P: forget { v: Int, w: Int }
fn g(a: &mut P, f: fn() -> Unit) -> Int { (*a).v = 1; f(); (*a).v }
fn main[al: Alloc]() -> Int { let ar = arena[al](); let x = alloc_ref(ar, P { v: 0, w: 0 }); let r = g(&mut *x, || -> Unit { (*x).v = 2 }); destroy ar; r }
