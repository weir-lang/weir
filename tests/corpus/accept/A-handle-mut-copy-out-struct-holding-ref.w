// corpus.md §5.S.2 A-handle-mut-copy-out-struct-holding-ref ✅ value 6: a copy struct `C { h: Ref[home] S2 }` and its `Ref` copied out of an `Rc` payload, `(*b).c.h` and `(*b).c`, read through (HuntK PREC-1, P10)
// A copy-out is W-Type only of a value holding an exclusive `&mut` (fb60f3496): a `Ref` is a handle, whose payload's `&mut` the copy reaches only past another handle. Rejected before fb60f3496 (precision).
//~ OUTCOME value 6
struct S2: forget { r: &mut Int }
struct C: forget copy { h: Ref[home] S2 }
struct W: forget { c: C }
fn main[al: Alloc]() -> Int { let n = 3; let a = arena[al](); let h = alloc_ref(a, S2 { r: &mut n }); let v = with a { let b = rc[a.alloc](W { c: C { h: h } }); let r = (*b).c.h; let c = (*b).c; let v = *r.r +% *c.h.r; destroy b; v }; v }
