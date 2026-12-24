// corpus.md §5.K.7 R-out-abort-holds-owner ❌ R-Bound: an abort after an `&out` parameter's arena field is set: the caller takes the storage as unset, and would release it unasked
// Decision 15985. As a field that must be destroyed, which was refused before. Static only. R-Init is blamed on the abort's edge (decision 16323), so `init` needs a `boom` that halts and the handler it is given does not.
//~ ERROR R-Bound @10
struct Q: forget copy { x: Int }
struct Op: forget { a: Arena, n: Int }
effect Ex { raise op boom() -> !; }
handler Catch for Ex { raise boom() { 7 } }
fn mk[b: Alloc]() -> Arena { let a = arena[b](); let r = alloc_ref(a, Q { x: 1 }); a }
fn init[b: Alloc, c: Ex](x: &out Op) -> Unit { x.a = mk[b](); if coin() { c.boom() } else { () }; x.n = 1 }
fn main[al: Alloc]() -> Int { let n = with c = Catch { let u: Op = uninit; init[al, c](&mut u); u.n }; n }
