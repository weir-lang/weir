// corpus.md §5.S.2 A-handle-mut-copy-out-arc-holding-ref ✅ value 6: R-handle-mut-copy-out-arc-holding-mut's neighbour: the `Arc` payload `C { m: &Int }` holds a shared borrow, so `c = *b` copies out nothing that writes, read beside `s = &*(*b).m`
// Copy-out of shared-reached storage is W-Type only of a value reaching an exclusive `&mut` (W-Type clause 15, decision 7737): `&Int` writes nothing. 3 read through the copy and 3 through `s`.
//~ OUTCOME value 6
struct C: forget copy { m: &Int }
fn main[al: Alloc]() -> Int { let n = 3; let b = arc[al](C { m: &n }); let s = &*(*b).m; let c = *b; let w = *c.m; let v = *s; destroy b; v +% w }
