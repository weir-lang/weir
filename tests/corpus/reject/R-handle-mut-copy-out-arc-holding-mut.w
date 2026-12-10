// corpus.md §5.S.2 R-handle-mut-copy-out-arc-holding-mut ❌ W-Type: a copy struct `C { m: &mut Int }` copied out of an `Arc` payload, `c = *b`, written through `*c.m = 5` while `s = &*(*b).m` is live (R-handle-mut-copy-out-struct-holding-mut through an `Arc`)
// An `Arc`'s payload is shared-reached and frozen, as behind an `&` (W-Type clause 15): copying out of it a value holding an exclusive `&mut` is W-Type, with the shared-borrow message (decision 7737, which pins it in tests/cli.rs), and is the one report: no R-Loan line follows the copy's write past the handle (decision 7770). Unchecked, frozen-referent reports the read. Neighbour: A-handle-mut-copy-out-arc-holding-ref.
//~ ERROR W-Type @6
//~ UNCHECKED violation frozen-referent
struct C: forget copy { m: &mut Int }
fn main[al: Alloc]() -> Int { let n = 3; let b = arc[al](C { m: &mut n }); let s = &*(*b).m; let c = *b; *c.m = 5; let v = *s; destroy b; v }
