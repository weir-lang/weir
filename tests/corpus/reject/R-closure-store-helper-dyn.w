// corpus.md §5.K.7 R-closure-store-helper-dyn ❌ R-Dyn: a `dyn mut` box stores through the `&mut W` it is handed into what `w.m` points to
// A boxed closure stores no borrow (R-Dyn clause 4), so its call runs no write-back: unchecked, `g(&mut w, &inner)` makes `s`, reached through `w.m`, hold `inner` (borrow-liveness monitor). Until decision 1021 the call was also R-Escape.
//~ ERROR R-Dyn @9
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
struct W: forget { m: &mut S }
fn main[al: Alloc, fr: Free]() -> Int {
    let outer = 0;
    let g = dyn[al] mut |w: &mut W, x: &Int| -> Unit { put(&mut w.m.r, x) };
    let s = S { r: &outer };
    {
        let inner = 1;
        let w = W { m: &mut s };
        g(&mut w, &inner);
        ()
    };
    destroy g;
    *s.r
}
fn put(h: &mut &Int, x: &Int) -> Unit { *h = x }
