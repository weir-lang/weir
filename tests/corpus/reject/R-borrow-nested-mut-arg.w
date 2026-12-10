// corpus.md §5.K.6 R-borrow-nested-mut-arg ❌ W-Type

// `&w` reaches `s` through the field `w.m: &mut S`, but `&w` freezes what it reaches: `set`'s store `w.m.r = src` is W-Type, so the caller's `set(&w, &inner)` hands no writer (formerly also R-Store at the call, decision 652); unchecked, the store breaks borrow liveness.
//~ ERROR W-Type @8
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
struct W: forget { m: &mut S }
fn set(w: &W, src: &Int) -> Unit { w.m.r = src; }
fn main() -> Int {
    let outer = 0;
    let s = S { r: &outer };
    let w = W { m: &mut s };
    { let inner = 1; set(&w, &inner); };
    *s.r
}
//| struct W: forget { m: &mut S }
//| fn set(w: &W, src: &Int) -> Unit { w.m.r = src; }
