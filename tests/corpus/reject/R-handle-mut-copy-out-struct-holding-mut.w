// corpus.md §5.S.2 R-handle-mut-copy-out-struct-holding-mut ❌ W-Type: a copy struct `C { m: &mut Int }` copied out of an `Rc` payload, `c = (*b).c`, written through `*c.m = 5` while `s = &*(*b).c.m` is live (HuntK PREC-1's reject neighbour)
// Copying out of storage reached past a handle is W-Type only of a value holding an exclusive `&mut` (fb60f3496): `C` holds one. Unchecked, frozen-referent reports the read. Neighbours: A-handle-mut-copy-out-struct-holding-ref, A-handle-mut-copy-out-shared-borrow-of-rc, A-handle-mut-copy-out-shared-mutex-borrow.
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
struct C: forget copy { m: &mut Int }
struct W: forget { c: C }
fn main[al: Alloc]() -> Int { let n = 3; let b = rc[al](W { c: C { m: &mut n } }); let s = &*(*b).c.m; let c = (*b).c; *c.m = 5; let v = *s; destroy b; v }
