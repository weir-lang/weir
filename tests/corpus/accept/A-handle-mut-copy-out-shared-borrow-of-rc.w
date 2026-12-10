// corpus.md §5.S.2 A-handle-mut-copy-out-shared-borrow-of-rc ✅ value 3: an `&Rc[heap] S2` copied out of an `Rc` payload, `y = (*b).x`, and read through (HuntK PREC-1, P11)
// A shared borrow is no exclusive `&mut`: copying it out is a plain copy (fb60f3496). Rejected before fb60f3496 (precision).
//~ OUTCOME value 3
struct S2: forget { r: &mut Int }
struct H: forget { x: &Rc[heap] S2 }
fn main[al: Alloc]() -> Int { let n = 3; let b0 = rc[al](S2 { r: &mut n }); let h = H { x: &b0 }; let b = rc[al](h); let y = (*b).x; let v = *(**y).r; destroy b; destroy b0; v }
