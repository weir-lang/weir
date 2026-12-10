// corpus.md §5.S.2 R-handle-mut-array-get-copy-out ❌ W-Type, R-Loan: `array_get(&(*b).a, 0usize)` copies an `&mut` out of an array in an `Rc`'s payload, twice: `s` reborrows the first copy and the second writes beside it (hunt a01)
// `array_get` of a value reaching an `&mut` out of storage reached past a handle is a copy-out: W-Type at each (decision 82, K1; decision 7713). Unchecked, frozen-referent reports the read. Neighbour: A-handle-mut-array-int-payload.
//~ ERROR R-Loan @7
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
struct S3: forget { a: Array[2] &mut Int }
fn main[al: Alloc]() -> Int { let n = 0; let k = 0; let b = rc[al](S3 { a: [&mut n, &mut k] }); let q0 = array_get(&(*b).a, 0usize); let s = &*q0; let q = array_get(&(*b).a, 0usize); *q = 5; let v = *s; destroy b; v }
